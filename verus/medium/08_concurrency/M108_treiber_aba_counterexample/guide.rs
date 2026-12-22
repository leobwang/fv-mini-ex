/* Guide for M108 (ABA: a bad interleaving as a proof).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or assertion fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/08_concurrency/M108_treiber_aba_counterexample/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M108` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a cash register, no stack and no
addresses).
Assumed: Verus basics (requires/ensures, structs, enums, int and nat, spec fn, proof fn, &&& and |||
lists), recursive spec fns with decreases, Seq (s[i], len, update, drop_first), reading a forall and
an exists.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// total(s) = the sum of the entries of s. It peels off the FIRST element.
spec fn total(s: Seq<int>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { s[0] + total(s.drop_first()) }
}

// A small transition system: a shelf with numbered boxes, and two workers, 0 and 1. boxes maps the
// number of a box to its weight; hand[i] is what worker i holds. In one step a worker grabs
// something from outside, or stores what it holds as box 1.
enum Hand {
    Empty,
    Full { w: int },
}

struct Shelf {
    boxes: Map<nat, int>,
    hand: Seq<Hand>,
}

spec fn grab(s: Shelf, t: Shelf, i: int, w: int) -> bool {
    &&& s.hand[i] == Hand::Empty
    &&& w > 0
    &&& t == Shelf { hand: s.hand.update(i, Hand::Full { w }), ..s }
}

spec fn store(s: Shelf, t: Shelf, i: int) -> bool {
    s.hand[i] matches Hand::Full { w } && t == Shelf {
        boxes: s.boxes.insert(1, w),
        hand: s.hand.update(i, Hand::Empty),
    }
}

// worker i takes the shelf from s to t
spec fn work(s: Shelf, t: Shelf, i: int) -> bool {
    &&& i == 0 || i == 1
    &&& {
        ||| exists|w: int| grab(s, t, i, w)
        ||| store(s, t, i)
    }
}

// h is the shelf at each moment of a day, and by[n] is who worked between h[n] and h[n + 1]
spec fn day(h: Seq<Shelf>, by: Seq<int>) -> bool {
    &&& h.len() == by.len() + 1
    &&& h[0].hand == seq![Hand::Empty, Hand::Empty]
    &&& forall|n: int| 0 <= n < by.len() ==> #[trigger] work(h[n], h[n + 1], by[n])
}

// ==== Part R ==================================================================================

// R1 · a literal `map![k => v, ..]` puts into the CONTEXT which keys the map has and what it holds
// there. `m.insert(k, v)` changes the entry at k and keeps the others, so what it says about b
// depends on whether b is k. With addresses that are numbers the verifier sees that by itself.
proof fn r1_map(m: Map<nat, int>, a: nat, b: nat)
    requires
        m == map![1 => 10int, 2 => 20int],
        a == 1 && b == 2,  // ◀ R1
    ensures
        m.insert(a, 30)[b] == 20,
{
    // ? assert(m[1] == 10 && m.dom().contains(2));
    // ? assert(!m.dom().contains(3));
}

// R2 · the next state of a run. `grab(s, t, 0, 5)` asks for t == Shelf { hand: s.hand.update(..),
// ..s }. A t built in that same form needs no proof (first probe). Here t has a new literal in the
// field instead. Two sequences inside two structs are not compared entry by entry unless a line
// asks for it with `=~=`. That line changes the CONTEXT: the fields are now known to be equal.
proof fn r2_next_state(s: Shelf, t: Shelf)
    requires
        s.hand == seq![Hand::Empty, Hand::Empty],
        t == (Shelf { hand: seq![Hand::Full { w: 5 }, Hand::Empty], ..s }),
    ensures
        grab(s, t, 0, 5),
{
    // ? assert(grab(s, Shelf { hand: s.hand.update(0, Hand::Full { w: 5 }), ..s }, 0, 5));
    // ? assert(!store(s, t, 0));
    assert(t.hand =~= s.hand.update(0, Hand::Full { w: 5 }));  // ◀ R2
}

// R3 · `reveal_with_fuel(f, k);` changes the CONTEXT: from here on the recursive f unfolds k levels,
// not 1. A sequence of n entries needs n + 1 levels: one for each entry and one for the empty rest.
proof fn r3_fuel()
    ensures
        total(seq![5, 3]) == 8,
{
    // ? assert(total(seq![5, 3]) == 5 + total(seq![5, 3].drop_first()));
    // ? reveal_with_fuel(total, 2); assert(total(seq![5, 3]) == 8);
    reveal_with_fuel(total, 3);  // ◀ R3
}

// R4 · work(s, t, 1) contains `exists|w| grab(s, t, 1, w)`. For such a GOAL the verifier does not
// search for a w, even when t shows it plainly (first probe). `assert(grab(s, t, 1, 5));` names it.
proof fn r4_name_the_value(s: Shelf, t: Shelf)
    requires
        s.hand == seq![Hand::Empty, Hand::Empty],
        t == (Shelf { hand: s.hand.update(1, Hand::Full { w: 5 }), ..s }),
    ensures
        work(s, t, 1),
{
    // ? assert(t.hand[1] == Hand::Full { w: 5 });
    // ? assert(grab(s, t, 1, 6));
    assert(grab(s, t, 1, 5));  // ◀ R4
}

// R5 · "there is a run that ends like this" is an exists over two sequences, the states and who
// acts. The GOAL is met by naming both: `assert(day(seq![..], seq![..]));`. The verifier then checks
// the forall inside day step by step (it knows both lengths), and reads the end off the last state.
// A step whose own exists has no name yet (R4) is not found this way: it needs its assert first.
proof fn r5_a_whole_run(s0: Shelf)
    requires
        s0.hand == seq![Hand::Empty, Hand::Empty],
    ensures
        exists|h: Seq<Shelf>, by: Seq<int>| #[trigger] day(h, by) && h.last().boxes[1] == 5,
{
    let s1 = Shelf { hand: s0.hand.update(0, Hand::Full { w: 5 }), ..s0 };
    let s2 = Shelf { boxes: s1.boxes.insert(1, 5), hand: s1.hand.update(0, Hand::Empty) };
    assert(grab(s0, s1, 0, 5));  // ◀ R5
    // ? assert(day(seq![s0, s1], seq![0]));
    // ? assert(day(seq![s0, s1, s2], seq![0, 1]));
    assert(day(seq![s0, s1, s2], seq![0, 0]));  // ◀ R5
}

// R6 · one assert per action changes the GOAL LIST: many small goals instead of one large one. The
// run below has a mistake in s3: worker 0 holds 5, and 7 is stored. The first probe fails
// without saying where. The second names the step, but its tree follows only the last case of
// work's `|||` list. The third names the step and the action, and its tree shows the wrong field.
proof fn r6_find_the_step(s0: Shelf)
    requires
        s0.hand == seq![Hand::Empty, Hand::Empty],
{
    let s1 = Shelf { hand: s0.hand.update(0, Hand::Full { w: 5 }), ..s0 };
    assert(grab(s0, s1, 0, 5));
    let s2 = Shelf { hand: s1.hand.update(1, Hand::Full { w: 7 }), ..s1 };
    assert(grab(s1, s2, 1, 7));
    let s3 = Shelf { boxes: s2.boxes.insert(1, 7), hand: s2.hand.update(0, Hand::Empty) };
    // ? assert(day(seq![s0, s1, s2, s3], seq![0, 1, 0]));
    // ? assert(work(s2, s3, 0));
    // ? assert(store(s2, s3, 0));
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4 + R5: a bad interleaving as a proof. Two clerks, 0 and 1, share a cash register
// that shows one number. To enter a payment x, a clerk looks at the number (look) and later
// writes that number plus x (enter). paid is ghost: the payments made, newest first. The claim:
// some run ends with a number that is not the sum of the payments.
struct Till {
    shown: int,
    copy: Seq<Option<int>>,  // copy[i]: the number that clerk i has seen, if any
    paid: Seq<int>,
}

spec fn look(s: Till, t: Till, i: int) -> bool {
    &&& s.copy[i] is None
    &&& t == Till { copy: s.copy.update(i, Some(s.shown)), ..s }
}

spec fn enter(s: Till, t: Till, i: int, x: int) -> bool {
    s.copy[i] matches Some(c) && x > 0 && t == Till {
        shown: c + x,
        copy: s.copy.update(i, None),
        paid: seq![x] + s.paid,
    }
}

spec fn act(s: Till, t: Till, i: int) -> bool {
    &&& i == 0 || i == 1
    &&& look(s, t, i) || exists|x: int| enter(s, t, i, x)
}

spec fn shift(h: Seq<Till>, by: Seq<int>) -> bool {
    &&& h.len() == by.len() + 1
    &&& h[0] == Till { shown: 0, copy: seq![None, None], paid: seq![] }
    &&& forall|n: int| 0 <= n < by.len() ==> #[trigger] act(h[n], h[n + 1], by[n])
}

proof fn w1_lost_payment()
    ensures
        exists|h: Seq<Till>, by: Seq<int>| #[trigger] shift(h, by) && h.last().shown != total(h.last().paid),
{
    let s0 = Till { shown: 0, copy: seq![None, None], paid: seq![] };
    // both clerks look before either of them writes
    let s1 = Till { copy: s0.copy.update(0, Some(0)), ..s0 };
    let s2 = Till { copy: s1.copy.update(1, Some(0)), ..s1 };
    // clerk 0 writes 0 + 5, then clerk 1 writes 0 + 3 over it
    let s3 = Till { shown: 5, copy: s2.copy.update(0, None), paid: seq![5] + s2.paid };
    let s4 = Till { shown: 3, copy: s3.copy.update(1, None), paid: seq![3] + s3.paid };
    // ? assert(look(s1, s2, 1));
    assert(enter(s2, s3, 0, 5));  // ◀ W1
    assert(enter(s3, s4, 1, 3));  // ◀ W1
    // ? assert(s4.shown != total(s4.paid));
    reveal_with_fuel(total, 3);  // ◀ W1
    assert(shift(seq![s0, s1, s2, s3, s4], seq![0, 1, 0, 1]));  // ◀ W1
}

} // verus!
