/* Guide for H110 (Pro-rata allocation with FIFO remainder).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/16_trading_systems_and_ledgers/H110_pro_rata_allocation/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H110` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy or your work to any
    other file name and run `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (crates of bottles, buckets of
water).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences, slices and updates `s[i := v]`), and M192 (the update lemma for a head-first sum).
*/
module H110Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Total(s) adds up a seq<nat> head-first, s[0] + Total(s[1..]), the same shape as the
  // exercise's Sum. It is ghost: specs, lemmas and invariants may use it, code may not.
  // The everyday objects: meals in a canteen (R1), boxes of d (R2, R5), bottles packed into
  // crates of 3 (R3, W1), and buckets with capacities cap[k] filled in order from a hose (W2).
  // Every / is Dafny's / on nat, which rounds down.
  ghost function Total(s: seq<nat>): nat {
    if |s| == 0 then 0 else s[0] + Total(s[1..])
  }

  // MulMono: one product inequality, alone in a lemma. Its body is empty: in a context with no
  // division and no other products, the verifier proves it by itself.
  lemma MulMono(y: nat, z: nat, c: nat)
    requires y <= z
    ensures y * c <= z * c
  {
  }

  // ==== Part R ===============================================================================

  // R1 · a lemma call for a nonlinear step, `MulMono(d, k + d, x);`, changes the CONTEXT: the
  // product inequality d * x <= (k + d) * x is known, without the verifier searching for it.
  // With products and `/` together, the verifier's nonlinear search often fails or runs out of
  // resources, even for a true one-line fact, and `assert x * d <= x * (k + d);` in place of the
  // call fails too ("assertion might not hold"), in all four orders of the factors. Elsewhere
  // an assert may verify in one order and fail in another; the lemma call works in any. So: one
  // small lemma per step, proved in a clean context, then called. A canteen makes d of every k + d meals vegetarian: of x meals,
  // x * d / (k + d) (rounded down) are vegetarian, never more than x.
  lemma R1_veg(x: nat, k: nat, d: nat)
    requires d > 0
    ensures x * d / (k + d) <= x
  {
    MulMono(d, k + d, x);             // ◀ R1
  }

  // R2 · proof by contradiction, `if <negated goal> { L(..); }`, changes the CONTEXT inside the
  // branch: the negated goal is known there, and the lemma call adds a fact that contradicts it.
  // Then the branch is impossible, so after the `if` the goal holds. Here: if x / d were larger
  // than y / d, it would be at least y / d + 1, and multiplying back by d overshoots y.
  lemma R2_DivMono(x: nat, y: nat, d: nat)
    requires 0 < d && x <= y
    ensures x / d <= y / d
  {
    if x / d > y / d {
      // ? assert x / d >= y / d + 1;
      MulMono(y / d + 1, x / d, d);   // ◀ R2
      // ? assert false;
    }
  }

  // R3 · `{:induction false}` plus a recursive call on the tails changes the CONTEXT: the
  // lemma's own ensures at s[1..] and t[1..] (the induction hypothesis) is known. Without the
  // attribute Dafny inducts by itself, and this lemma verifies with an empty body; with it, the
  // call is yours. Products by a constant or a variable factor distribute over the head-first
  // Total with no further step. If every crate count is at most a third of its bottles, the
  // same holds for the totals.
  lemma {:induction false} R3_crates(s: seq<nat>, t: seq<nat>)
    requires |s| == |t|
    requires forall k :: 0 <= k < |s| ==> 3 * s[k] <= t[k]
    ensures 3 * Total(s) <= Total(t)
  {
    if |s| > 0 {
      R3_crates(s[1..], t[1..]);      // ◀ R3
    }
  }

  // R4 · `seq(n, k requires 0 <= k < n => e)` changes the CONTEXT: the result has length n and
  // entry k equal to e at k, for every k. The lambda body is checked on its own, so an index
  // inside it needs the `requires`. A floor fact comes with no step: (s[k] / d) * d <= s[k].
  method R4_seq(s: seq<nat>, d: nat) returns (r: seq<nat>)
    requires d > 0
    ensures |r| == |s|
  {
    r := seq(|s|, k requires 0 <= k < |s| => s[k] / d);
    // ? var bad := seq(|s|, k => s[k] / d);
    // ? assert forall k :: 0 <= k < |s| ==> r[k] == s[k] / d;
    // ? assert forall k :: 0 <= k < |s| ==> r[k] * d <= s[k];
  }

  // R5 · `forall k | R(k) ensures P(k) { L(k); }` changes the CONTEXT: it proves P(k) for an
  // arbitrary k, using the lemma at that k, and afterwards `forall k :: R(k) ==> P(k)` is known.
  // It is how a per-entry lemma (R1, R2) reaches every entry of a sequence.
  method R5_forall(s: seq<nat>, t: seq<nat>, d: nat)
    requires d > 0 && |s| == |t|
    requires forall k :: 0 <= k < |s| ==> s[k] <= t[k]
    ensures forall k :: 0 <= k < |s| ==> s[k] / d <= t[k] / d
  {
    // ? forall k | 0 <= k < |s| ensures s[k] / d <= t[k] / d { }
    forall k | 0 <= k < |s| ensures s[k] / d <= t[k] / d { R2_DivMono(s[k], t[k], d); }   // ◀ R5
  }

  // R6 · M192's update lemma, on Total: a recursive call on the tail at i - 1 changes the
  // CONTEXT: Total(s[i := v]) is known in terms of Total(s). Dafny already knows that
  // s[i := v][1..] is s[1..][i - 1 := v] (the probe).
  lemma R6_update(s: seq<nat>, i: nat, v: nat)
    requires i < |s|
    ensures Total(s[i := v]) == Total(s) - s[i] + v
  {
    if i > 0 {
      // ? assert s[i := v][1..] == s[1..][i - 1 := v];
      R6_update(s[1..], i - 1, v);    // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R3: pack every pallet's bottles into crates of 3 (rounding down), and bound the
  // crate total. The R3 lemma's requires needs no step: it is R4's floor fact.
  method W1_crates(b: seq<nat>) returns (c: seq<nat>)
    ensures |c| == |b|
    ensures 3 * Total(c) <= Total(b)
  {
    c := seq(|b|, k requires 0 <= k < |b| => b[k] / 3);
    R3_crates(c, b);                  // ◀ W1
  }

  // W2 · R6 + a disjunctive invariant + a sequence equality: buckets already hold lvl[k] litres
  // of cap[k]; pour w more litres into them in order, each bucket up to the brim.
  //   invariants: the length and the brim; no litre lost; "nothing left, or every bucket
  //   before i is full" (the step);
  //   in the body: the update lemma BEFORE f changes (R6);
  //   after the loop: water left means every bucket is full, so f == cap, and that equality
  //   (asserted) turns Total(f) into Total(cap).
  method W2_pour(lvl: seq<nat>, cap: seq<nat>, w: nat) returns (f: seq<nat>, left: nat)
    requires |lvl| == |cap|
    requires forall k :: 0 <= k < |cap| ==> lvl[k] <= cap[k]
    ensures |f| == |cap|
    ensures Total(f) + left == Total(lvl) + w
    ensures left == 0 || Total(f) == Total(cap)
  {
    f, left := lvl, w;
    for i := 0 to |cap|
      invariant |f| == |cap|
      invariant forall k :: 0 <= k < |cap| ==> f[k] <= cap[k]
      invariant Total(f) + left == Total(lvl) + w
      invariant left == 0 || forall k :: 0 <= k < i ==> f[k] == cap[k]   // ◀ W2
    {
      var room: nat := cap[i] - f[i];
      var p: nat := if left < room then left else room;
      R6_update(f, i, f[i] + p);                                         // ◀ W2
      f := f[i := f[i] + p];
      left := left - p;
    }
    if left > 0 {
      // ? assert Total(f) == Total(cap);
      assert f == cap;                                                   // ◀ W2
    }
  }
}
