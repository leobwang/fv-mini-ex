/* Guide for H160 (Discrete-event loop: causality, FIFO ties, nothing lost).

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
  - From a terminal: `tools/check-file verus/hard/23_simulation_engine_kernels/H160_event_loop_causality/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H160` runs every experiment and prints what it says
    (it needs solution.rs in this folder).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no events, no
children, no clock).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn, proof blocks, structs, `&mut` parameters with old(v) and final(v), forall with
#[trigger], match on an Option).
*/
use vstd::prelude::*;
use vstd::multiset::Multiset;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Gauge keeps every value it has seen, and the largest of them.
struct Gauge {
    seen: Vec<u32>,
    max: u32,
}

impl Gauge {
    spec fn ok(&self) -> bool {
        forall|i: int| 0 <= i < self.seen.len() ==> #[trigger] self.seen[i] <= self.max
    }
}

// The sum of the scores in s.
spec fn total(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() }
}

// An account opens with b coins, and the payments of s come in from first to last. This spec fn
// peels off the FIRST payment and passes the new balance on, so b changes from call to call.
spec fn balance(s: Seq<int>, b: int) -> int
    decreases s.len(),
{
    if s.len() == 0 { b } else { balance(s.drop_first(), b + s.first()) }
}

// Two multisets poured into one.
spec fn pool(a: Multiset<u32>, b: Multiset<u32>) -> Multiset<u32> {
    a.add(b)
}

// A Shop has goods in stock and a list of goods sold.
struct Shop {
    stock: Vec<u32>,
    sold: Vec<u32>,
}

// ==== Part R ==================================================================================

// R1 · an invariant `ok()` that you choose for a struct changes the GOAL LIST and the CONTEXT of
// every method: old(g).ok() is known at the start, and final(g).ok() is a goal at the end. So ok()
// needs every fact that some method relies on, and no fact that some method breaks.
fn r1_record(g: &mut Gauge, x: u32)
    requires
        old(g).ok(),  // ◀ R1
        x >= old(g).max,
    ensures
        final(g).ok(),
{
    g.seen.push(x);
    // ? assert(g.ok());
    g.max = x;  // ◀ R1
}

// R2 · a `forall` over two sequences, with one #[trigger] in each, puts "every a below every b" in the
// CONTEXT. b.insert(k, y) moves the entries from k on up by one. The verifier finds the old entry
// behind each new index, but only when it knows that k is a possible index.
proof fn r2_insert_above(a: Seq<u32>, b: Seq<u32>, k: int, y: u32)
    requires
        forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() ==> #[trigger] a[i] < #[trigger] b[j],
        forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] < y,  // ◀ R2
        0 <= k <= b.len(),  // ◀ R2
    ensures
        forall|i: int, j: int| 0 <= i < a.len() && 0 <= j <= b.len() ==> #[trigger] a[i] < #[trigger] b.insert(k, y)[j],
{
}

// R3 · a bound on a recursive spec fn is not in the CONTEXT: the verifier unfolds one level and stops.
// A lemma that calls itself on the shorter sequence, the one that the definition uses, supplies it.
proof fn r3_bound(s: Seq<u8>)
    ensures
        total(s) <= 255 * s.len(),
    decreases s.len(),
{
    // ? assert(s.len() == 0 ==> total(s) == 0);
    if s.len() > 0 {
        r3_bound(s.drop_last());  // ◀ R3
    }
}

// R4 · what one more element at the END does to a spec fn that peels off the FIRST element. The
// induction runs on s.drop_first(), and two steps change the CONTEXT: "push and drop_first can be
// swapped", and the recursive call. That call takes the argument that the definition passes on.
proof fn r4_one_more(s: Seq<int>, x: int, b: int)
    ensures
        balance(s.push(x), b) == balance(s, b) + x,
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s.push(x).drop_first() =~= s);  // ◀ R4
        // ? assert(balance(s, b) == b);
        assert(balance(s, b + x) == b + x);  // ◀ R4
    } else {
        assert(s.push(x).drop_first() =~= s.drop_first().push(x));  // ◀ R4
        // ? assert(balance(s.drop_first().push(x), b + s.first()) == balance(s, b) + x);
        r4_one_more(s.drop_first(), x, b + s.first());  // ◀ R4
    }
}

// R5 · s.to_multiset() forgets the order of s and keeps how often each value occurs. The group of
// library lemmas puts into the CONTEXT what push and insert do to it: one more x, wherever x lands.
proof fn r5_bags(s: Seq<u32>, k: int, x: u32)
    requires
        0 <= k <= s.len(),  // ◀ R5
    ensures
        s.insert(k, x).to_multiset() == s.push(x).to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R5
    // ? assert(s.push(x).to_multiset() == s.to_multiset().insert(x));
}

// R6 · an equation between two totals, pool(a, b) == pool(c, d), is one fact about those two terms.
// The goal has two other terms, and even an `=~=` between those two fails. Say how a new total comes
// from an OLD one, "one more x": that `=~=` puts the old total and the new one into the CONTEXT
// together, and then the equation applies.
proof fn r6_rewrite(a: Multiset<u32>, b: Multiset<u32>, c: Multiset<u32>, d: Multiset<u32>, x: u32)
    requires
        pool(a, b) == pool(c, d),
    ensures
        pool(a, b.insert(x)) == pool(c, d.insert(x)),
{
    // ? assert(pool(a, b.insert(x)) =~= pool(c, d.insert(x)));
    assert(pool(a, b.insert(x)) =~= pool(a, b).insert(x));  // ◀ R6
}

// R7 · `let ghost p = v@;` keeps the old value under a name for later proof steps. After a pop, v@ is
// p.drop_last(). To use a lemma about push, say it the other way round: p is v@ with e pushed.
fn r7_pop(v: &mut Vec<u32>) -> (e: u32)
    requires
        old(v).len() > 0,
    ensures
        old(v)@.to_multiset() == final(v)@.to_multiset().insert(e),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let ghost p = v@;
    let e = v.pop().unwrap();
    // ? assert(v@ == p.drop_last());
    assert(p =~= v@.push(e));  // ◀ R7
    e
}

// R8 · a loop with a budget has two ways out, and each is its own GOAL. `return true` inside the body
// proves the ensures from the invariant and the branch. After the loop the guard is false, so n ==
// budget needs n <= budget from the invariant.
fn r8_first_zero(v: &Vec<u32>, budget: usize) -> (r: (bool, usize))
    requires
        budget <= v.len(),
    ensures
        r.0 ==> r.1 < v.len() && v[r.1 as int] == 0,
        !r.0 ==> r.1 == budget,
{
    let mut n: usize = 0;
    while n < budget
        invariant
            budget <= v.len(),
            n <= budget,  // ◀ R8
        decreases budget - n,
    {
        if v[n] == 0 {
            return (true, n);
        }
        n = n + 1;
    }
    // ? return (true, n);
    (false, n)
}

// R9 · v@.skip(m) is v@ without its first m entries: what was added since the length was m. After a
// push the added part has x at its end, but the verifier does not see skip and push together: one
// `=~=` puts that into the CONTEXT. old.is_prefix_of(new), "new starts with all of old", needs no step.
fn r9_append(v: &mut Vec<u32>, x: u32, Ghost(m): Ghost<int>)
    requires
        0 <= m <= old(v).len(),
    ensures
        old(v)@.is_prefix_of(final(v)@),
        final(v)@.skip(m).to_multiset() == old(v)@.skip(m).to_multiset().insert(x),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    v.push(x);
    assert(v@.skip(m) =~= old(v)@.skip(m).push(x));  // ◀ R9
}

// ==== Part W ==================================================================================

// W1 · R5 + R7: sell the last item in stock. No item appears or disappears: the goods in stock and the
// goods sold, taken together as one multiset, stay the same.
fn w1_sell(shop: &mut Shop)
    requires
        old(shop).stock.len() > 0,
    ensures
        final(shop).stock@.to_multiset().add(final(shop).sold@.to_multiset())
            == old(shop).stock@.to_multiset().add(old(shop).sold@.to_multiset()),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ W1
    let ghost p = shop.stock@;
    let e = shop.stock.pop().unwrap();
    shop.sold.push(e);
    assert(p =~= shop.stock@.push(e));  // ◀ W1
}

// W2 · R8 + R9: sell the last item again and again, at most `budget` times, and stop early at an item
// that costs more than `cash` or when nothing is left. What was sold in this call is the list of
// sold goods without its first old(shop).sold.len() entries.
fn w2_sell_many(shop: &mut Shop, cash: u32, budget: u32) -> (r: bool)
    ensures
        old(shop).sold@.is_prefix_of(final(shop).sold@),
        forall|i: int| old(shop).sold.len() <= i < final(shop).sold.len() ==> #[trigger] final(shop).sold[i] <= cash,
        !r ==> final(shop).sold@.skip(old(shop).sold.len() as int).len() == budget,
{
    let mut n: u32 = 0;
    while n < budget
        invariant
            n <= budget,  // ◀ W2
            shop.sold.len() == old(shop).sold.len() + n,  // ◀ W2
            old(shop).sold@.is_prefix_of(shop.sold@),  // ◀ W2
            forall|i: int| old(shop).sold.len() <= i < shop.sold.len() ==> #[trigger] shop.sold[i] <= cash,  // ◀ W2
        decreases budget - n,
    {
        let m = shop.stock.len();
        if m == 0 || shop.stock[m - 1] > cash {
            return true;
        }
        let e = shop.stock.pop().unwrap();
        shop.sold.push(e);
        n = n + 1;
    }
    false
}

} // verus!
