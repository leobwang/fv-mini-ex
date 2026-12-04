/* Guide for M055 (Sorted-Vec map: lookup).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/04_structs_view_type_invariants/M055_sorted_map_lookup/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M055` runs every experiment and
    prints what it says. tools/check-file accepts only problem.rs, solution.rs and guide.rs (a
    scratch copy gives "not a problem file"): to try a SKELETON checkpoint in problem.rs, edit
    problem.rs in place, save, and undo afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a cloakroom, not a key/value map).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, Vec and
v@, spec fn, proof fn, Option with `is` / `matches`), and impl View with self@ (E088, M049).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A cloakroom. hooks lists the numbers of the hooks in use, strictly increasing (rising), and
// tickets[j] is the ticket number of the coat on hooks[j]. Its view maps each hook in use to its
// ticket. spot(s, h) is an index where h sits in s, chosen with `choose`.
pub open spec fn rising(s: Seq<u16>) -> bool {
    forall|a: int, b: int| 0 <= a < b < s.len() ==> s[a] < s[b]
}

pub open spec fn spot(s: Seq<u16>, h: u16) -> int {
    choose|j: int| 0 <= j < s.len() && s[j] == h
}

struct Cloakroom {
    hooks: Vec<u16>,
    tickets: Vec<u32>,
}

impl Cloakroom {
    spec fn tidy(&self) -> bool {
        &&& self.hooks.len() == self.tickets.len()  // ◀ W2
        &&& rising(self.hooks@)  // ◀ W2
    }
}

impl View for Cloakroom {
    type V = Map<u16, u32>;

    closed spec fn view(&self) -> Map<u16, u32> {
        Map::new(self.hooks@.to_set(), |h: u16| self.tickets@[spot(self.hooks@, h)])
    }
}

// ==== Part R ==================================================================================

// R1 · a scan `while i < v.len() && v[i] < x` stops at the first entry >= x. The condition is
// exec code, so `&&` evaluates left to right: the length test must come first, so that v[i] is
// read only when i < v.len(). It changes the GOAL LIST like any loop: the invariant must hold at
// the start and be kept, and after the loop only the invariant plus the negated condition are
// known: i >= v.len() or v[i] >= x. It is i == v.len() only with the invariant i <= v.len().
fn r1_scan(v: &Vec<u16>, x: u16) -> (p: usize)
    ensures
        p <= v.len(),
        forall|j: int| 0 <= j < p ==> v[j] < x,
        p < v.len() ==> v[p as int] >= x,
{
    // ? let early = v[0] < x && 0 < v.len();
    let mut i: usize = 0;
    while i < v.len() && v[i] < x
        invariant
            i <= v.len(),  // ◀ R1
            forall|j: int| 0 <= j < i ==> v[j] < x,  // ◀ R1
        decreases v.len() - i,
    {
        i = i + 1;
    }
    // ? assert(i == v.len() || v[i as int] >= x);
    i
}

// R2 · a view `Map::new(d, f)` changes the CONTEXT: m.contains_key(h) is d.contains(h), and for
// such h, m[h] is f(h). With d = s.to_set(), d.contains(h) is "some index of s holds h"; the index
// is the witness, and the verifier finds it when a term s[j] with s[j] == h is around, j in range.
proof fn r2_map_new(s: Seq<u16>, t: Seq<u32>, j: int)
    requires
        0 <= j < s.len(),  // ◀ R2
    ensures
        Map::new(s.to_set(), |h: u16| t[spot(s, h)]).contains_key(s[j]),
{
    let m = Map::new(s.to_set(), |h: u16| t[spot(s, h)]);
    // ? assert(m[s[j]] == t[spot(s, s[j])]);
    // ? assert(m[s[j]] == t[j]);
    // ? assert(m.contains_key(7));
}

// R3 · `choose|j| P(j)` changes the CONTEXT: once some index j with P(j) is known, P holds of the
// chosen value, and nothing else is known about it. Which index it is follows only from a
// uniqueness fact: in a strictly increasing s, s[a] == s[b] forces a == b.
proof fn r3_choose(s: Seq<u16>, i: int)
    requires
        0 <= i < s.len(),
        rising(s),  // ◀ R3
    ensures
        spot(s, s[i]) == i,
{
    // ? assert(s[spot(s, s[i])] == s[i]);
}

// R4 · absence by sortedness changes the GOAL `!s.to_set().contains(x)` into "no index holds x".
// For indices before the stop, the scan's fact s[j] < x says so. For indices after it, s[i] > x
// and strictness give s[j] > s[i] > x. The verifier combines the two by itself, given both.
proof fn r4_absent(s: Seq<u16>, x: u16, i: int)
    requires
        rising(s),  // ◀ R4
        0 <= i < s.len(),
        x < s[i],
        forall|j: int| 0 <= j < i ==> s[j] < x,  // ◀ R4
    ensures
        !s.to_set().contains(x),
{
    // ? assert(forall|j: int| i < j < s.len() ==> x < s[j]);
}

// R5 · `s.unique_seq_to_set();` (a vstd lemma, a method of Seq) changes the CONTEXT: it requires
// s.no_duplicates() and ensures s.to_set().len() == s.len(). The verifier never compares the size
// of a set with a length by itself. A strictly increasing s has no duplicates, and the verifier
// sees that without help. A Map::new(d, f) has d as its key set, so its len() is d.len().
proof fn r5_size(s: Seq<u16>)
    requires
        rising(s),  // ◀ R5
    ensures
        Map::new(s.to_set(), |h: u16| h as u32 + 1).len() == s.len(),
{
    // ? assert(s.no_duplicates());
    s.unique_seq_to_set();  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R4 + R2: a hook the scan stopped short of is not in use. Every hook before the stop i is
// below h, and the hook at the stop, if the scan did not run off the end, is above h. Then no
// index of hooks holds h (R4), so h is not in the view's key set (R2): the map has no entry h.
proof fn w1_not_hung(c: &Cloakroom, h: u16, i: int)
    requires
        c.tidy(),
        0 <= i <= c.hooks.len(),
        forall|j: int| 0 <= j < i ==> c.hooks[j] < h,  // ◀ W1
        i < c.hooks.len() ==> h < c.hooks[i],  // ◀ W1
    ensures
        !c@.contains_key(h),
{
    // ? assert(c@.dom() == c.hooks@.to_set());
}

// W2 · R2 + R3: the ticket on the j-th hook in use is its value in the view. hooks[j] is in the
// key set (R2); the chosen spot of hooks[j] is j by strictness (R3), so the value is tickets[j].
// Each conjunct of tidy (above) is a step here: the lengths make tickets[j] readable, rising
// makes the chosen spot j.
fn w2_ticket_at(c: &Cloakroom, j: usize) -> (t: u32)
    requires
        c.tidy(),
        j < c.hooks.len(),
    ensures
        c@.contains_key(c.hooks@[j as int]),
        c@[c.hooks@[j as int]] == t,
{
    c.tickets[j]
}

} // verus!
