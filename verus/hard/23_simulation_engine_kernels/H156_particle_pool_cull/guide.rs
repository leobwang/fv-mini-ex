/* Guide for H156 (Particle pool: age and cull by swap-remove without skipping).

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
  - From a terminal: `tools/check-file verus/hard/23_simulation_engine_kernels/H156_particle_pool_cull/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H156` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no loop here removes an entry in the middle).
Assumed: Verus basics (fn, requires/ensures, old/final of a &mut parameter, while loops with
invariants and decreases, Vec and v@, spec fn, proof fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A race with runners 0..n-1. order[k] is the runner in position k, and rank[r] is the position of
// runner r. So the two Vecs are inverse to each other. All runners stay in the race.
struct Race {
    order: Vec<usize>,
    rank: Vec<usize>,
}

impl Race {
    // Every runner stands at the position that rank[] gives.
    spec fn ok(&self) -> bool {
        &&& self.order.len() == self.rank.len()
        &&& forall|r: int| 0 <= r < self.rank.len() ==> #[trigger] self.rank[r] < self.order.len() && self.order[self.rank[r] as int] == r
    }
}

// ==== Part R ==================================================================================

// R1 · `v.swap_remove(i)` adds a GOAL, i < v.len(), and then changes the CONTEXT: v is one entry
// shorter, the old last entry is in place i, and every other entry is where it was. When i was the
// last place, the entry is just gone, and v has no place i any more.
fn r1_swap_remove(v: &mut Vec<u32>, i: usize)
    requires
        i < old(v).len(),
    ensures
        final(v).len() == old(v).len() - 1,
        i < final(v).len() ==> final(v)[i as int] == old(v)[old(v).len() - 1],
        forall|k: int| 0 <= k < final(v).len() && k != i ==> final(v)[k] == old(v)[k],
{
    v.swap_remove(i);  // ◀ R1
    // ? assert(i < v.len());
    // ? assert(i < v.len() ==> v[i as int] == old(v)[v.len() as int]);
    // ? let next = v[i];
}

// R2 · an index map must follow every move. ok() ties the two Vecs together, so a write to
// `order` changes the GOAL LIST: ok() of the new state must be proved again, and it holds only when
// rank[] is repaired for each runner that moved. Here runners a and b trade positions, so two
// repairs. Every other runner stands where it was, and its rank[] entry is still right.
fn r2_trade(h: &mut Race, a: usize, b: usize)
    requires
        old(h).ok(),
        a < old(h).rank.len(),
        b < old(h).rank.len(),
    ensures
        final(h).ok(),
        final(h).order[old(h).rank[a as int] as int] == b,
{
    let at_a = h.rank[a];
    let at_b = h.rank[b];
    h.order.set(at_b, a);
    h.order.set(at_a, b);
    // ? assert(a != b ==> h.order[h.rank[a as int] as int] == a);
    // ? assert(forall|r: int| 0 <= r < h.rank.len() && r != a && r != b ==> h.order[#[trigger] h.rank[r] as int] == r);
    h.rank.set(b, at_a);  // ◀ R2
    h.rank.set(a, at_b);  // ◀ R2
}

// R3 · after a call f(v, …) with a `&mut` argument, the CONTEXT holds about v only what f's
// ensures say. What f's body does counts for nothing. The steps are in the ensures of `blank`, and
// the errors appear in its caller.
fn blank(v: &mut Vec<u32>, i: usize)
    requires
        i < old(v).len(),
    ensures
        final(v).len() == old(v).len(),  // ◀ R3
        forall|k: int| 0 <= k < i ==> final(v)[k] == old(v)[k],  // ◀ R3
{
    v.set(i, 0);
}

fn r3_caller(v: &mut Vec<u32>)
    requires
        old(v).len() == 3,
    ensures
        final(v).len() == 3,
        final(v)[0] == old(v)[0],
{
    blank(v, 1);
    // ? assert(v[1] == 0);
}

// R4 · `s.contains(y)` is an `exists` over the indices of s. As a GOAL it needs an index where y
// is; as a known fact it gives one, with `choose`. Here x is put in FRONT of s, so y's index
// moves from k to k + 1.
proof fn r4_front(s: Seq<u32>, x: u32, y: u32)
    ensures
        s.insert(0, x).contains(y) <==> y == x || s.contains(y),
{
    if y == x {
        assert(s.insert(0, x)[0] == y);  // ◀ R4
    }
    // ? assert(s.contains(y) ==> s.insert(0, x).contains(y));
    if s.contains(y) {
        let k = choose|k: int| 0 <= k < s.len() && s[k] == y;
        assert(s.insert(0, x)[k + 1] == y);  // ◀ R4
    }
}

// R5 · `decreases e` on a loop adds to the GOAL LIST: every pass makes e smaller. When the passes
// take different branches, e must get smaller in each of them. Here a pass moves one of two ends,
// and the distance hi - lo shrinks both ways; neither lo nor hi changes in every pass.
fn r5_two_ends(v: &Vec<u32>) -> (n: usize)
    ensures
        n <= v.len(),
{
    let mut lo: usize = 0;
    let mut hi: usize = v.len();
    while lo < hi
        invariant
            lo <= hi <= v.len(),
        decreases hi - lo,
    {
        if v[lo] < 10 {
            lo = lo + 1;  // ◀ R5
        } else {
            hi = hi - 1;  // ◀ R5
        }
    }
    lo
}

// R6 · a loop that rewrites a Vec in place needs two regions in its invariant (GOAL LIST): the
// entries left of i are done, and the entries from i on are still the old ones. The second one
// looks superfluous, but the pass that reads v[i] needs it: without it v[i] could be anything.
fn r6_two_regions(v: &mut Vec<u32>)
    ensures
        final(v).len() == old(v).len(),
        forall|k: int| 0 <= k < final(v).len() ==> final(v)[k] == old(v)[k] / 2,
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            v.len() == old(v).len(),
            forall|k: int| 0 <= k < i ==> v[k] == old(v)[k] / 2,  // ◀ R6
            forall|k: int| i <= k < v.len() ==> v[k] == old(v)[k],  // ◀ R6
        decreases v.len() - i,
    {
        let x = v[i];
        v.set(i, x / 2);
        i = i + 1;
    }
}

// R7 · `v@.no_duplicates()` survives a push only if the new entry is not in v yet. That fact often
// follows from a `forall` about the members of v, but the verifier uses the `forall` only when a
// line mentions v@.contains(x) for this x. The assert mentions it: it changes the CONTEXT.
fn r7_new_member(v: &mut Vec<u32>, x: u32)
    requires
        old(v)@.no_duplicates(),
        forall|y: u32| #[trigger] old(v)@.contains(y) ==> y < 50,
        x >= 50,
    ensures
        final(v)@.no_duplicates(),
{
    assert(!v@.contains(x));  // ◀ R7
    v.push(x);
}

// ==== Part W ==================================================================================

// W1 · R3 + R4: one fact about all y, then its use at a change of a Vec. front_all turns R4's
// lemma, which is about one y, into a `forall` with `assert forall … by`. Its caller sees only that
// `forall` (R3). There the winner of the race is written at the front of a list. The lemma speaks
// about news@ before the insert, so it is called there.
proof fn front_all(s: Seq<u32>, x: u32)
    ensures
        forall|y: u32| #[trigger] s.insert(0, x).contains(y) <==> y == x || s.contains(y),
{
    assert forall|y: u32| #[trigger] s.insert(0, x).contains(y) <==> y == x || s.contains(y) by {
        r4_front(s, x, y);  // ◀ W1
    }
}

fn w1_front_page(news: &mut Vec<u32>, winner: u32)
    ensures
        forall|y: u32| #[trigger] final(news)@.contains(y) <==> old(news)@.contains(y) || y == winner,
{
    proof {
        front_all(news@, winner);  // ◀ W1
    }
    news.insert(0, winner);
    // ? assert(news@ == old(news)@.insert(0, winner));
    // ? assert(news@.contains(winner));
}

// W2 · R5 + R6: a Vec that gets shorter while a loop goes through it. While v is longer than cap,
// a pass drops the last entry and i stays; otherwise the pass adds 1 to entry i, and i moves on.
// v.len() - i gets smaller both ways. (Dropping the last entry never disturbs place i.)
fn w2_trim_and_add(v: &mut Vec<u32>, cap: usize)
    requires
        forall|k: int| 0 <= k < old(v).len() ==> old(v)[k] < 1000,
    ensures
        final(v).len() <= cap,
        final(v).len() <= old(v).len(),
        forall|k: int| 0 <= k < final(v).len() ==> final(v)[k] == old(v)[k] + 1,
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            v.len() <= old(v).len(),
            i > 0 ==> v.len() <= cap,  // ◀ W2
            forall|k: int| 0 <= k < old(v).len() ==> old(v)[k] < 1000,
            forall|k: int| 0 <= k < i ==> v[k] == old(v)[k] + 1,  // ◀ W2
            forall|k: int| i <= k < v.len() ==> v[k] == old(v)[k],  // ◀ W2
        decreases v.len() - i,
    {
        if v.len() > cap {
            v.pop();  // ◀ W2
        } else {
            let x = v[i];
            v.set(i, x + 1);
            i = i + 1;  // ◀ W2
        }
    }
}

} // verus!
