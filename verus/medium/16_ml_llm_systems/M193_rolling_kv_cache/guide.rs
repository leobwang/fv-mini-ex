/* Guide for M193 (Rolling-buffer KV cache).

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
  - From a terminal: `tools/check-file verus/medium/16_ml_llm_systems/M193_rolling_kv_cache/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M193` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (an inventory whose item k sits in
bin k * s, with a ghost list of what was stocked, stands in for the buffer and its history).
Assumed: Verus basics (fn, requires/ensures, u32/u64/usize, Vec and v@, spec fn, proof fn, struct
and impl, if/else), and that for a divisor d >= 1 the verifier knows 0 <= x % d < d by itself.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A car park whose arrival g parks in bay g % bays.len(); a timetable with period d (time x is
// cycle x / d, minute x % d); a till that counts the tickets it sold and keeps a ghost log of
// their prices; a row of shelves; an inventory whose item k sits in bin(k, s) = k * s.

spec fn bin(k: int, s: int) -> int {
    k * s
}

// ==== Part R ==================================================================================

// R1 · reading through `%` by a variable: a `forall` in the `requires` changes the CONTEXT, but
// only at the terms that match its trigger. Here the trigger is `cars[k]` (Verus picks it: an
// arithmetic term such as `bays[k % m]` cannot be one), so the goal `r == cars[g]` fires it at g.
// Exec `g % m` on unsigned integers equals the spec `g % m` and is `< m`, so `(g % m) as usize`
// is an exact cast and an index in range. Casting first, `g as usize`, is not exact: usize may
// have 32 bits.
fn r1_car_in_bay(bays: &Vec<u32>, cars: Ghost<Seq<u32>>, g: u64) -> (r: u32)
    requires
        bays.len() >= 1,
        g < cars@.len(),
        forall|k: int| 0 <= k < cars@.len() ==> bays[k % (bays.len() as int)] == cars@[k],  // ◀ R1
    ensures
        r == cars@[g as int],
{
    let m = bays.len() as u64;
    // ? assert(bays[(g as usize % bays.len()) as int] == cars@[g as int]);
    bays[(g % m) as usize]
}

// R2 · `lemma_fundamental_div_mod(x, d)` changes the CONTEXT: afterwards x == d * (x / d) + x % d
// is known. With a variable d the verifier knows bounds on x / d and x % d, but not this link
// between them: two times with the same cycle and the same minute are not known to be equal.
proof fn r2_same_time(x: int, y: int, d: int)
    requires
        d >= 1,
        x / d == y / d,
        x % d == y % d,
    ensures
        x == y,
{
    // ? assert(x == d * (x / d) + x % d);
    lemma_fundamental_div_mod(x, d);  // ◀ R2
    lemma_fundamental_div_mod(y, d);  // ◀ R2
}

// R3 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL: F is proved with nonlinear
// reasoning (products of variables) from A alone, and afterwards F is known. The function's
// `requires`, earlier asserts and the branch condition are NOT visible inside: restate in A what F
// needs. F and A may use exec variables (u32) and sequence entries (s[i]): each counts as a
// number in its type's range. Here: a multiple d * c of the period that lies in [0, d) has c == 0.
proof fn r3_no_multiple_below(c: int, d: int)
    requires
        d >= 1,
        0 <= d * c < d,
    ensures
        c == 0,
{
    // ? assert(c == 0);
    // ? assert(c == 0) by (nonlinear_arith);
    assert(c == 0) by (nonlinear_arith) requires d >= 1, 0 <= d * c < d;  // ◀ R3
}

struct Till {
    sold: u64,
    log: Ghost<Seq<u32>>,
}

impl Till {
    spec fn ok(&self) -> bool {
        self.log@.len() == self.sold
    }

    // R4 · a `Ghost<T>` field assigned through `&mut self`, `self.log = Ghost(e);`, changes the
    // CONTEXT: afterwards `self.log@ == e`. It is spec state, so it costs nothing at run time,
    // and only such an assignment changes it. A field the body does not assign keeps its value:
    // `final(self).f == old(self).f`.
    fn r4_record(&mut self, price: u32)
        requires
            old(self).ok(),
            old(self).sold < u64::MAX,
        ensures
            final(self).ok(),
            final(self).log@ == old(self).log@.push(price),
    {
        self.sold = self.sold + 1;
        // ? assert(self.log@ == old(self).log@);
        self.log = Ghost(self.log@.push(price));  // ◀ R4
    }
}

struct Shelves {
    bins: Vec<u32>,
}

impl Shelves {
    // R5 · `self.v.set(i, x)` on a Vec field changes the CONTEXT: afterwards
    // `self.v@ == old(self).v@.update(i, x)`, so entry i is x, every other entry is unchanged and
    // the length is unchanged. Its own `requires` is `i < len` (a precondition goal).
    fn r5_restock(&mut self, i: usize, x: u32)
        requires
            i < old(self).bins.len(),
        ensures
            final(self).bins.len() == old(self).bins.len(),
            final(self).bins[i as int] == x,
            forall|j: int| 0 <= j < old(self).bins.len() && j != i ==> final(self).bins[j] == old(self).bins[j],
    {
        self.bins.set(i, x);  // ◀ R5
        // ? assert(self.bins@ == old(self).bins@.update(i as int, x));
    }
}

// R6 · a lemma call inside `assert forall|x| R(x) implies Q(x) by { … }` changes the CONTEXT: the
// block proves Q(x) for one arbitrary x with R(x), and afterwards the whole forall is known. A
// lemma whose `requires` hold for only some x is called under an `if` inside the block; the other
// x must hold without it. Here bin(k, s) for k < n differs from bin(n, s) (a nonlinear fact, so a
// helper lemma), and k == n needs nothing.
proof fn bins_differ(k: int, n: int, s: int)
    requires
        s >= 1,
        0 <= k < n,
    ensures
        bin(k, s) != bin(n, s),
{
    assert(k * s < n * s) by (nonlinear_arith) requires s >= 1, k < n;
}

proof fn r6_bins_up_to(n: int, s: int)
    requires
        s >= 1,
        n >= 0,
    ensures
        forall|k: int| 0 <= k <= n && bin(k, s) == bin(n, s) ==> k == n,
{
    assert forall|k: int| 0 <= k <= n && bin(k, s) == bin(n, s) implies k == n by {
        // ? bins_differ(k, n, s);
        if k < n {
            bins_differ(k, n, s);  // ◀ R6
        }
    }
}

// ==== Part W ==================================================================================

// W1 · R5 + R6 + a ghost push: stock the next item, number n = items@.len(), in bin(n, s) and keep
// "every stocked item k is in bin(k, s)" for the list extended by one. After `set`, R5 says only bin(n, s) changed; the
// lemma of R6, called for the older items only, says their bins are not bin(n, s); the new item
// is the bin just written. One assert forall, one guarded lemma call.
fn w1_stock(bins: &mut Vec<u32>, items: Ghost<Seq<u32>>, s: Ghost<int>, i: usize, x: u32)
    requires
        s@ >= 1,
        i == bin(items@.len() as int, s@),
        i < old(bins).len(),
        forall|k: int| 0 <= k < items@.len() ==> old(bins)[bin(k, s@)] == items@[k],
    ensures
        forall|k: int| 0 <= k <= items@.len() ==> final(bins)[bin(k, s@)] == items@.push(x)[k],
{
    bins.set(i, x);
    assert forall|k: int| 0 <= k <= items@.len() implies bins[bin(k, s@)] == items@.push(x)[k] by {
        if k < items@.len() {
            bins_differ(k, items@.len() as int, s@);  // ◀ W1
        }
    }
}

} // verus!
