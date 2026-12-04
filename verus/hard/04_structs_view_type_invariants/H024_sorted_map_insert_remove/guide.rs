/* Guide for H024 (Sorted-Vec map: insert and remove).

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
  - From a terminal: `tools/check-file verus/hard/04_structs_view_type_invariants/H024_sorted_map_insert_remove/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H024` runs every experiment and
    prints what it says. tools/check-file accepts only problem.rs, solution.rs and guide.rs (a
    scratch copy gives "not a problem file"): to try a SKELETON checkpoint in problem.rs, edit
    problem.rs in place, save, and undo afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on the same kind of sorted-Seq map but on other types (a row of
lockers: door numbers u16 mapped to codes u32), and only at the front of the row (index 0): the
exercise works at any position p.
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, Vec and
v@, spec fn, proof fn, Option), impl View with self@ (E088, M049), a well_formed passed in requires
(M050), and M055's Map view: Map::new over s.to_set(), choose, absence by sortedness.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A row of lockers. doors lists the numbers of the doors in use, rising (strictly increasing),
// and codes[j] is the padlock code on doors[j]. spot(s, d) is an index where d sits in s, picked
// with choose. lockers(ds, cs) maps each door in use to its code.
pub open spec fn rising(s: Seq<u16>) -> bool {
    forall|a: int, b: int| 0 <= a < b < s.len() ==> s[a] < s[b]
}

pub open spec fn spot(s: Seq<u16>, d: u16) -> int {
    choose|j: int| 0 <= j < s.len() && s[j] == d
}

pub open spec fn lockers(ds: Seq<u16>, cs: Seq<u32>) -> Map<u16, u32> {
    Map::new(ds.to_set(), |d: u16| cs[spot(ds, d)])
}

struct Row {
    doors: Vec<u16>,
    codes: Vec<u32>,
}

impl Row {
    spec fn tidy(&self) -> bool {
        &&& self.doors.len() == self.codes.len()
        &&& rising(self.doors@)
    }
}

impl View for Row {
    type V = Map<u16, u32>;

    closed spec fn view(&self) -> Map<u16, u32> {
        lockers(self.doors@, self.codes@)
    }
}

// ==== Part R ==================================================================================

// R1 · a scan that returns a pair `-> (res: (usize, bool))`: res.0 and res.1 name the parts in
// the ensures. After the scan `while i < v.len() && v[i] < x`, the entries before i are below x
// (the invariant) and v[i] >= x if i < v.len() (the stop). In a rising v every LATER entry is
// above v[i] too, so "everything from i on is >= x" follows; the verifier does that by itself,
// given rising.
fn r1_seek(v: &Vec<u16>, x: u16) -> (res: (usize, bool))
    requires
        rising(v@),  // ◀ R1
    ensures
        res.0 <= v.len(),
        forall|j: int| 0 <= j < res.0 ==> v[j] < x,
        forall|j: int| res.0 <= j < v.len() ==> x <= v[j],
        res.1 == (res.0 < v.len() && v[res.0 as int] == x),
{
    let mut i: usize = 0;
    while i < v.len() && v[i] < x
        invariant
            i <= v.len(),
            forall|j: int| 0 <= j < i ==> v[j] < x,  // ◀ R1
        decreases v.len() - i,
    {
        i = i + 1;
    }
    // ? assert(i < v.len() ==> x <= v[i as int]);
    (i, i < v.len() && v[i] == x)
}

// R2 · `s.insert(p, x)` and `s.remove(p)` in spec code: indexing into them is known by itself
// (s.insert(p, x)[p] == x, [j] == s[j] below p, [j + 1] == s[j] from p on). Inserting x keeps
// s rising exactly when x lies above the entries before p and below the entries from p on;
// removing keeps it rising always.
proof fn r2_seq_insert(s: Seq<u16>, p: int, x: u16)
    requires
        rising(s),
        0 <= p <= s.len(),
        forall|j: int| 0 <= j < p ==> s[j] < x,  // ◀ R2
        forall|j: int| p <= j < s.len() ==> x < s[j],
    ensures
        rising(s.insert(p, x)),
{
    // ? assert(s.insert(p, x)[p] == x);
    // ? assert(p < s.len() ==> s.insert(p, x)[p + 1] == s[p]);
    // ? assert(p < s.len() ==> rising(s.remove(p)));
}

// R3 · a witness assert. `t.to_set().contains(y)` is an "exists an index" GOAL, and the verifier
// does not search for the index: it finds it only if a term t[i] equal to y is already around.
// After a shift the index of s[j] in t is j + 1, a term nobody wrote: `assert(t[j + 1] == s[j]);`
// writes it, and the membership follows.
proof fn r3_witness(s: Seq<u16>, p: int, x: u16, j: int)
    requires
        0 <= p <= j < s.len(),
    ensures
        s.insert(p, x).to_set().contains(s[j]),
{
    // ? assert(s.insert(p, x).to_set().contains(s[j]));
    assert(s.insert(p, x)[j + 1] == s[j]);  // ◀ R3
}

// R4 · `assert forall|j: int| A(j) implies B(j) by { … }` changes the CONTEXT: inside the block j
// is arbitrary and A(j) is known, and you prove B(j) there (with a witness assert, R3). After it,
// forall j, A(j) ==> B(j) is known. Quantify over the INDEX j and mark s[j] as the trigger: a
// fact about some d in s.to_set() then fires at the index that holds d.
proof fn r4_all_kept(s: Seq<u16>, x: u16)
    ensures
        forall|d: u16| s.to_set().contains(d) ==> s.insert(0, x).to_set().contains(d),
{
    let t = s.insert(0, x);
    // ? assert forall|j: int| 0 <= j < s.len() implies t.to_set().contains(#[trigger] s[j]) by { }
    assert forall|j: int| 0 <= j < s.len() implies t.to_set().contains(#[trigger] s[j]) by { assert(t[j + 1] == s[j]); }  // ◀ R4
}

// R5 · `m.insert(d, c)` and `m.remove(d)` on a Map are known by themselves: insert makes d a key
// with value c and keeps every other key and value; remove drops d and keeps the rest. An `==`
// between two maps is proved key by key (extensionality) with no `=~=` needed: here m.remove(d)
// and m agree at every key because d was not one.
proof fn r5_map_ops(m: Map<u16, u32>, d: u16, c: u32)
    requires
        !m.contains_key(d),  // ◀ R5
    ensures
        m.remove(d) == m,
{
    // ? assert(m.insert(d, c)[d] == c);
    // ? assert(m.insert(d, c).remove(d) == m);
    // ? assert(m.remove(d).contains_key(d));
}

// R6 · `w.insert(i, x)` on a Vec changes the CONTEXT (after a GOAL): it requires i <= w.len(), and
// afterwards w@ is the old w@.insert(i, x): x sits at index i, the entries before i stay, and the
// entries from i on move up by one index.
fn r6_vec_insert() -> (w: Vec<u16>)
    ensures
        w@ == seq![5u16, 9u16, 7u16],
{
    let mut w: Vec<u16> = Vec::new();
    w.push(5);
    w.push(7);
    // ? w.insert(3, 1);
    w.insert(1, 9);  // ◀ R6
    // ? assert(w[2] == 7);
    w
}

// R7 · `w.remove(i)` on a Vec changes the CONTEXT (after a GOAL): it requires i < w.len(), returns
// the old w[i], and afterwards w@ is the old w@.remove(i): the entries after i move down by one.
fn r7_vec_remove(w: &mut Vec<u16>) -> (y: u16)
    requires
        old(w).len() == 3,
    ensures
        y == old(w)[1],
        final(w)@ == seq![old(w)[0], old(w)[2]],
{
    let mut y: u16 = 0;
    y = w.remove(1);  // ◀ R7
    // ? assert(w[1] == old(w)[2]);
    y
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4 + R5: a new door d below every door in use, added at the FRONT (index 0),
// adds d |-> c to the map. The two maps are compared key by key (R5). The key set: d is at t[0]
// (a witness, R3), and every old door ds[j] moved to t[j + 1] (R4). The values need nothing more:
// rising (R2) makes the chosen spot of ds[j] in t exactly j + 1, so its code is cs[j]. Each
// requires line is a step too: without rising the values fail, without the bound on d the new
// key could collide with an old one.
proof fn w1_front(ds: Seq<u16>, cs: Seq<u32>, d: u16, c: u32)
    requires
        ds.len() == cs.len(),
        rising(ds),  // ◀ W1
        forall|j: int| 0 <= j < ds.len() ==> d < ds[j],  // ◀ W1
    ensures
        lockers(ds.insert(0, d), cs.insert(0, c)) == lockers(ds, cs).insert(d, c),
{
    let t = ds.insert(0, d);
    assert(t[0] == d);  // ◀ W1
    assert forall|j: int| 0 <= j < ds.len() implies t.to_set().contains(#[trigger] ds[j]) by { assert(t[j + 1] == ds[j]); }  // ◀ W1
    // ? assert(t.to_set() =~= ds.to_set().insert(d));
}

// W2 · W1 + R6 in an exec method: call the lemma on the Vecs as they are BEFORE you change them,
// then insert into both. After the inserts, self.doors@ is the lemma's ds.insert(0, d), so its
// ensures is about the new view. The same call after the inserts would talk about the new Vecs.
impl Row {
    fn w2_add_front(&mut self, d: u16, c: u32)
        requires
            old(self).tidy(),
            forall|j: int| 0 <= j < old(self).doors.len() ==> d < old(self).doors[j],
        ensures
            final(self).tidy(),
            final(self)@ == old(self)@.insert(d, c),
    {
        proof { w1_front(self.doors@, self.codes@, d, c); }  // ◀ W2
        self.doors.insert(0, d);
        self.codes.insert(0, c);
        // ? proof { w1_front(self.doors@, self.codes@, d, c); }
    }
}

// W3 · R3 + R4 + R5: taking out the FRONT door removes it from the map. Every other door ds[j]
// (j >= 1) moved down to t[j - 1] (R4 with a witness, R3). The other direction (every door of
// t was a door of ds) and the values come by themselves.
proof fn w3_front_out(ds: Seq<u16>, cs: Seq<u32>)
    requires
        ds.len() == cs.len(),
        rising(ds),
        0 < ds.len(),
    ensures
        lockers(ds.remove(0), cs.remove(0)) == lockers(ds, cs).remove(ds[0]),
{
    let t = ds.remove(0);
    assert forall|j: int| 1 <= j < ds.len() implies t.to_set().contains(#[trigger] ds[j]) by { assert(t[j - 1] == ds[j]); }  // ◀ W3
    // ? assert(t.to_set() =~= ds.to_set().remove(ds[0]));
}

} // verus!
