/* Guide for H054 (SPSC ring buffer: no slot race, FIFO).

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
  - From a terminal: `tools/check-file verus/hard/08_concurrency/H054_spsc_ring_protocol_model/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H054` runs every experiment and prints what it says
    (it needs solution.rs in the folder).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no ring, no head, no tail).
Assumed: Verus basics (requires/ensures, structs with `..s`, spec fn, proof fn, &&& lists), Seq
(s[i], len, push, update, subrange, last), forall with #[trigger], `assert forall … by`, and a
proof fn that calls itself.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Gauge: total is a counter that one thread raises. A watcher copies it into note now and then,
// and raises the alarm when its note, perhaps an old one, says 100 or more.
struct Gauge {
    total: int,
    note: int,
    alarm: bool,
}

spec fn gauge_step(s: Gauge, t: Gauge) -> bool {
    ||| t == Gauge { total: s.total + 1, ..s }
    ||| t == Gauge { note: s.total, ..s }
    ||| s.note >= 100 && t == Gauge { alarm: true, ..s }
}

// Teller: a manager (by == 0) raises limit at any time. A teller (by == 1) takes a request, tests
// it against limit, and pays in a later step. pc: 0 free, 1 the test has passed.
struct Teller {
    limit: int,
    asked: int,
    paid: int,
    pc: int,
}

spec fn teller_step(s: Teller, t: Teller, by: int) -> bool {
    ||| by == 0 && t == Teller { limit: s.limit + 1, ..s }
    ||| by == 1 && s.pc == 0 && exists|x: int| t == #[trigger] teller_asks(s, x)
    ||| by == 1 && s.pc == 0 && s.asked <= s.limit && t == Teller { pc: 1, ..s }
    ||| by == 1 && s.pc == 1 && t == Teller { paid: s.asked, pc: 0, ..s }
}

spec fn teller_asks(s: Teller, x: int) -> Teller {
    Teller { asked: x, ..s }
}

// Item k of a list is kept at place sq(k) = k * k, so 0, 1, 4, 9, …
spec fn sq(k: int) -> int {
    k * k
}

proof fn sq_apart(a: int, b: int)
    requires
        0 <= a < b,
    ensures
        sq(a) != sq(b),
{
    assert(a * a < b * b) by (nonlinear_arith)
        requires
            0 <= a < b,
    ;
}

// ==== Part R ==================================================================================

// R1 · a fact about a STALE COPY changes the CONTEXT of the step proof. note is a copy of total made
// at some time in the past, so `note == total` is false in most states. What stays true while the
// other thread runs is an inequality: total only grows, so note <= total. With it, a test on the
// old copy says something about the counter now.
spec fn r1_good(s: Gauge) -> bool {
    &&& s.alarm ==> s.total >= 100
    &&& s.note <= s.total  // ◀ R1
}

proof fn r1_keeps(s: Gauge, t: Gauge)
    requires
        r1_good(s),
        gauge_step(s, t),
    ensures
        r1_good(t),
{
    // ? assert(s.note == s.total);
}

// R2 · a TEST IN ONE STEP, USED IN A LATER ONE. The step that pays no longer looks at limit: pc == 1
// is all that is left of the test. A fact `pc == 1 ==> (what the test found)` puts it back into the
// CONTEXT. It must survive the other thread's steps: raising limit does not break asked <= limit.
spec fn r2_good(s: Teller) -> bool {
    &&& s.paid <= s.limit
    &&& s.pc == 1 ==> s.asked <= s.limit  // ◀ R2
}

proof fn r2_keeps(s: Teller, t: Teller, by: int)
    requires
        r2_good(s),
        teller_step(s, t, by),
    ensures
        r2_good(t),
{
    // ? assert(by == 1 && s.pc == 0 ==> s.asked <= s.limit);
}

// R3 · `lemma_fundamental_div_mod(x, d)` changes the CONTEXT: x == d * (x / d) + x % d. For a
// literal d the verifier knows this by itself; for a variable d it knows only 0 <= x % d < d.
proof fn r3_split(x: int, d: int)
    requires
        0 < d,
    ensures
        d * (x / d) == x - x % d,
{
    // ? assert(0 <= x % d < d);
    lemma_fundamental_div_mod(x, d);  // ◀ R3
}

// R4 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL LIST. F, about a product of two
// variables, is proved from A alone; in exchange A must be known here. A positive whole number c
// is at least 1, so d * c is at least d. Ask for one inequality per assert: this solver may run out of
// resources on a bigger question, even a true one.
proof fn r4_product(d: int, c: int)
    requires
        0 < d,
        0 < c,
    ensures
        d <= d * c,
{
    // ? assert(d <= d * c);
    assert(d <= d * c) by (nonlinear_arith) requires 0 < d, 0 < c;  // ◀ R4
}

// R5 · after `p.update(j, v)`, p[i] is unchanged only if i != j is known. When the places are
// computed (here sq(k)), "every item is still in its place" therefore needs "no other item's place
// is sq(n)". `assert forall|k| … implies … by { lemma(k, n); }` proves that once for every k, which
// changes the CONTEXT for the whole forall in `ensures`.
proof fn r5_update(p: Seq<int>, q: Seq<int>, n: int, v: int)
    requires
        forall|k: int| 0 <= k < n ==> p[sq(k)] == #[trigger] q[k],
    ensures
        forall|k: int| 0 <= k < n ==> p.update(sq(n), v)[sq(k)] == #[trigger] q[k],
{
    assert forall|k: int| 0 <= k < n implies #[trigger] sq(k) != sq(n) by {
        // ? assert(sq(k) != sq(n));
        sq_apart(k, n);  // ◀ R5
    }
}

// R6 · an equation between sequences inside a spec fn: write it with `=~=`, which asks for the
// element-by-element comparison (extensionality) wherever the fact is a GOAL, and gives `==` where
// it is known. Written with `==`, the goal is not proved until an assert with `=~=` supplies it.
spec fn front(all: Seq<int>, done: Seq<int>) -> bool {
    done == all.subrange(0, done.len() as int)
}

spec fn front_ext(all: Seq<int>, done: Seq<int>) -> bool {
    done =~= all.subrange(0, done.len() as int)
}

proof fn r6_next(all: Seq<int>, done: Seq<int>)
    requires
        done.len() < all.len(),
        front_ext(all, done),
    ensures
        front(all, done.push(all[done.len() as int])),
{
    let more = done.push(all[done.len() as int]);
    // ? assert(front_ext(all, more));
    // ? assert(front(all, more));
    assert(more =~= all.subrange(0, more.len() as int));  // ◀ R6
}

// R7 · INDUCTION ALONG A RUN. A property of the last state follows from the steps one by one: the
// call at k - 1 puts "it holds one step earlier" into the CONTEXT. The run's forall is used only at
// terms that match its trigger, here add[..]: some line must mention add[k - 1].
proof fn r7_grows(c: Seq<int>, add: Seq<int>, k: int)
    requires
        c.len() == add.len() + 1,
        forall|j: int| 0 <= j < add.len() ==> #[trigger] add[j] >= 0 && c[j + 1] == c[j] + add[j],
        0 <= k < c.len(),
    ensures
        c[0] <= c[k],
    decreases k,
{
    if k > 0 {
        r7_grows(c, add, k - 1);  // ◀ R7
        assert(add[k - 1] >= 0);  // ◀ R7
    }
}

// ==== Part W ==================================================================================

// W1 · R3 + R4: a positive number with remainder 0 is at least d. R3 writes x as d * (x / d) + 0, so
// x / d is not 0; R4, called as a lemma, says that such a multiple of d is not smaller than d.
proof fn w1_multiple(x: int, d: int)
    requires
        0 < d,
        0 < x,
        x % d == 0,
    ensures
        d <= x,
{
    lemma_fundamental_div_mod(x, d);  // ◀ W1
    r4_product(d, x / d);  // ◀ W1
}

// W2 · R2 + R7: in every state of a run of the teller, no more than limit has been paid. The run's
// forall has the trigger by[k]; the call of r2_keeps mentions by[k - 1], so no extra assert is needed.
spec fn teller_run(st: Seq<Teller>, by: Seq<int>) -> bool {
    &&& st.len() == by.len() + 1
    &&& st[0].paid == 0 && st[0].limit == 0 && st[0].pc == 0
    &&& forall|k: int| 0 <= k < by.len() ==> teller_step(st[k], st[k + 1], #[trigger] by[k])
}

proof fn w2_everywhere(st: Seq<Teller>, by: Seq<int>, k: int)
    requires
        teller_run(st, by),
        0 <= k < st.len(),
    ensures
        r2_good(st[k]),
    decreases k,
{
    if k > 0 {
        w2_everywhere(st, by, k - 1);  // ◀ W2
        r2_keeps(st[k - 1], st[k], by[k - 1]);  // ◀ W2
    }
}

// W3 · R2 + R5: a list written in two steps. Step 1 puts an item at place sq(n), step 2 counts it
// (n + 1) and records it in q. Between the two, the item is in p but not yet in q, and the forall
// over the counted items does not speak of it: it needs its own fact, tied to pc.
struct Shelf {
    p: Seq<int>,
    n: int,
    pc: int,
    hand: int,
    q: Seq<int>,
}

spec fn w3_good(s: Shelf) -> bool {
    &&& s.q.len() == s.n
    &&& forall|k: int| 0 <= k < s.n ==> s.p[sq(k)] == #[trigger] s.q[k]
    &&& s.pc == 1 ==> s.p[sq(s.n)] == s.hand  // ◀ W3
}

proof fn w3_count(s: Shelf, t: Shelf)
    requires
        w3_good(s),
        s.pc == 1,
        t == (Shelf { n: s.n + 1, q: s.q.push(s.hand), pc: 0, ..s }),
    ensures
        w3_good(t),
{
    // ? assert(s.p[sq(s.n)] == s.hand);
}

} // verus!
