/* Guide for M284 (Event queue: equal times pop in scheduling order).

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
  - From a terminal: `tools/check-file verus/medium/23_simulation_engine_kernels/M284_event_queue_fifo_ties/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M284` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (flags, a roll of numbered tags).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn, structs, `&mut` parameters with old(v) and final(v)).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// The height of a landing glider, one reading per second: it never goes up.
spec fn falling(s: Seq<u32>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] >= s[j]
}

// A numbered tag. before(a, b): an earlier day, or the same day and a smaller number.
struct Tag {
    day: u32,
    no: u32,
}

spec fn before(a: Tag, b: Tag) -> bool {
    a.day < b.day || (a.day == b.day && a.no < b.no)
}

// A taxi ride of d km costs 5 + 2 * d. affordable: it costs at most the budget b.
spec fn affordable(d: int, b: int) -> bool {
    5 + 2 * d <= b
}

// How many flags of s are on. It peels off the LAST flag.
spec fn ones(s: Seq<bool>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { ones(s.drop_last()) + if s.last() { 1nat } else { 0nat } }
}

// A meter with its current reading.
struct Meter {
    reading: u32,
}

// A roll of tags, and the number that the next new tag gets.
struct Roll {
    tags: Vec<Tag>,
    next_no: u32,
}

impl Roll {
    spec fn ok(&self) -> bool {
        forall|k: int| 0 <= k < self.tags.len() ==> (#[trigger] self.tags[k]).no < self.next_no
    }
}

// ==== Part R ==================================================================================

// R1 · an ORDER fact about all pairs, restated as an invariant, changes the CONTEXT of the loop
// body: one comparison then decides every entry on one side of it. The function's `requires` are not
// known inside a loop, so the order must be restated. Here each pass reads one entry of two: when
// v[i + 1] is above x, v[i] is too, because the readings fall.
fn r1_above(v: &Vec<u32>, x: u32) -> (r: usize)
    requires
        falling(v@),
    ensures
        r <= v.len(),
        forall|k: int| 0 <= k < r ==> v[k] > x,
{
    let mut i: usize = 0;
    while v.len() - i >= 2 && v[i + 1] > x
        invariant
            i <= v.len(),
            falling(v@),  // ◀ R1
            forall|k: int| 0 <= k < i ==> v[k] > x,
        decreases v.len() - i,
    {
        // ? assert(v[i as int] > x);
        // ? assert(v[i + 2] > x);
        i = i + 2;
    }
    i
}

// R2 · a FRESH NUMBER as a tie-break changes the GOAL: `before` compares the day first and the number
// only on equal days. A new tag whose number is above every number given so far comes after each old
// tag of the same day, with no case split in your proof.
proof fn r2_fresh(a: Tag, day: u32, fresh: u32)
    requires
        a.day <= day,
        a.no < fresh,  // ◀ R2
    ensures
        before(a, Tag { day, no: fresh }),
{
    // ? assert(a.day < day);
}

// R3 · a WINDOW lo..hi of candidates not decided yet changes the GOAL LIST: one invariant for the
// decided part on the left, one for the decided part on the right. When lo == hi the two parts meet,
// and lo is the split. The two predicates must be exact opposites, and they say on which side the
// boundary case (here: a ride that costs exactly b) belongs. The midpoint is lo + (hi - lo) / 2,
// because lo + hi may overflow. `decreases hi - lo` holds since each pass drops mid from the window.
fn r3_farthest(n: u32, b: u64) -> (r: u32)
    ensures
        r <= n,
        forall|d: int| 0 <= d < r ==> affordable(d, b as int),
        forall|d: int| r <= d < n ==> !affordable(d, b as int),
{
    let mut lo: u32 = 0;
    let mut hi: u32 = n;
    while lo < hi
        invariant
            lo <= hi <= n,  // ◀ R3
            forall|d: int| 0 <= d < lo ==> affordable(d, b as int),  // ◀ R3
            forall|d: int| hi <= d < n ==> !affordable(d, b as int),  // ◀ R3
        decreases hi - lo,  // ◀ R3
    {
        // ? let bad = (lo + hi) / 2;
        let mid = lo + (hi - lo) / 2;
        // ? assert(lo <= mid < hi);
        if 5 + 2 * (mid as u64) <= b {
            lo = mid + 1;
            // ? lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

// R4 · a RECURSIVE LEMMA CALL changes the CONTEXT: it is the induction hypothesis. `ones` unfolds one
// flag by itself, to ones(s.drop_last()) plus the last flag. What ones(s.drop_last()) is, only the
// lemma for the shorter sequence says. The call must satisfy the lemma's `requires`, and
// `decreases` must get smaller.
proof fn r4_all_on(s: Seq<bool>)
    requires
        forall|k: int| 0 <= k < s.len() ==> s[k],
    ensures
        ones(s) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        // ? assert(ones(s) == ones(s.drop_last()) + 1);
        // ? assert(ones(s.drop_last()) == s.len() - 1);
        r4_all_on(s.drop_last());  // ◀ R4
    }
}

// R5 · `v.insert(i, x);` adds a GOAL (i <= v.len()) and then changes the CONTEXT: v@ is the old v@
// with x at index i, and the entries from i on move up by one. In spec code the index is an int:
// `i as int`.
fn r5_insert(v: &mut Vec<u32>, i: usize)
    requires
        i <= old(v).len(),  // ◀ R5
    ensures
        final(v)@ == old(v)@.insert(i as int, 7),
{
    v.insert(i, 7);  // ◀ R5
    // ? assert(forall|k: int| 0 <= k < i ==> v[k] == old(v)[k]);
    // ? assert(forall|k: int| i <= k < old(v).len() ==> v[k] == old(v)[k]);
    // ? assert(forall|k: int| i <= k < old(v).len() ==> v[k + 1] == old(v)[k]);
}

// R6 · `v.pop()` changes the CONTEXT: on a non-empty v it returns Some of the LAST entry, and v@ is
// the old v@.drop_last(). On an empty v it returns None. So it has no precondition, but it returns
// an Option.
fn r6_pop(v: &mut Vec<u32>) -> (r: Option<u32>)
    requires
        old(v).len() > 0,  // ◀ R6
    ensures
        r == Some(old(v)@.last()),
        final(v)@ == old(v)@.drop_last(),
{
    v.pop()
}

// R7 · `match` on an Option, under an `ensures` that is itself a match, changes the GOAL LIST: each
// arm of the code proves only the arm of the ensures for the value it returns. A field of a `&mut`
// struct keeps its old value until a line assigns it.
fn r7_update(m: &mut Meter, o: Option<u32>) -> (r: Option<u32>)
    ensures
        match r {
            Some(y) => o is Some && y == o->0 / 2 && final(m).reading == o->0,
            None => o is None && final(m).reading == old(m).reading,
        },
{
    match o {
        Some(x) => {
            m.reading = x;  // ◀ R7
            Some(x / 2)
        },
        None => {
            // ? assert(m.reading == old(m).reading);
            None
        },
    }
}

// ==== Part W ==================================================================================

// W1 · R4 after a loop: the loop finds how many flags at the front are on, and the lemma turns "all
// these flags are on" into a value of `ones`. A lemma is called in a `proof { … }` block; its
// `requires` is what the invariant says at that point. v@.take(n) is the first n flags of v.
fn w1_front(v: &Vec<bool>) -> (r: usize)
    ensures
        r <= v.len(),
        ones(v@.take(r as int)) == r,
        r < v.len() ==> !v[r as int],
{
    let mut i: usize = 0;
    while i < v.len() && v[i]
        invariant
            i <= v.len(),
            forall|k: int| 0 <= k < i ==> v[k],  // ◀ W1
        decreases v.len() - i,
    {
        i = i + 1;
    }
    // ? assert(ones(v@.take(i as int)) == i);
    proof {
        r4_all_on(v@.take(i as int));  // ◀ W1
    }
    i
}

// W2 · R2 with a `&mut` struct: put a new tag at the end of the roll, with the next number. ok() says
// that next_no is above every number on the roll. Raising the counter keeps that true for the new
// tag too, so next_no is a fresh number (R2) at every call.
fn w2_stamp(roll: &mut Roll, day: u32)
    requires
        old(roll).ok(),  // ◀ W2
        old(roll).next_no < 1000,
    ensures
        final(roll).tags@ == old(roll).tags@.push(Tag { day, no: old(roll).next_no }),
        final(roll).ok(),
{
    roll.tags.push(Tag { day, no: roll.next_no });
    // ? assert(roll.ok());
    roll.next_no = roll.next_no + 1;  // ◀ W2
}

} // verus!
