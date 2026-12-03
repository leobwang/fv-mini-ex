// M024 | Lower bound within a probe budget | 20 min | export set, oracle class, old in invariants, ghost snapshot, nonlinear lemma
// GOAL
//   An Oracle o hides a sorted array; o.Contents (ghost) is its contents and n = |o.Contents|.
//   The only way to read element i is x := o.Get(i), and each call adds 1 to o.Probes(), a count
//   that module Client can neither read in code nor reset: ProbeOracle exports the class, its
//   constructor and its members' contracts, but no fields and no bodies.
//   Implement LowerBound: return the insertion point i of key (every element before i is < key,
//   every element from i on is >= key) with p calls of Get such that Pow2(p) <= 2n + 1, where
//   Pow2(k) = 2^k. That is at most floor(log2 n) + 1 probes, and none when n = 0.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
module ProbeOracle {
  export provides Oracle.Contents, Oracle.Repr, Oracle.Valid, Oracle.Probes, Oracle.Len, Oracle.Get
         reveals Oracle

  class Oracle {
    var probes: nat
    const data: array<int>
    ghost const Contents: seq<int>
    ghost const Repr: set<object>

    ghost predicate Valid()
      reads this, Repr
    { data in Repr && data[..] == Contents }

    ghost function Probes(): nat
      reads this
    { probes }

    function Len(): nat
      reads this, Repr
      requires Valid()
      ensures Len() == |Contents|
    { data.Length }

    constructor (a: array<int>)
      ensures Valid() && Contents == a[..] && Probes() == 0
    {
      data, Contents, Repr, probes := a, a[..], {a}, 0;
    }

    method Get(i: nat) returns (x: int)
      requires Valid() && i < |Contents|
      modifies this
      ensures Valid() && x == Contents[i]
      ensures Probes() == old(Probes()) + 1
    {
      x := data[i];
      probes := probes + 1;
    }
  }
}
// END SPEC

/* SKELETON · LowerBound
  1. Inside Client, an Oracle is known only through the contracts ProbeOracle exports: Get's
     requires and ensures, and Len() == |Contents|. A window lo, hi := 0, o.Len() and one loop,
     while lo < hi, that probes the midpoint: mid := (lo + hi) / 2; x := o.Get(mid).          R1
  2. The search invariants are M023's, for an insertion point: the bounds
     0 <= lo <= hi <= |o.Contents|, everything left of lo is < key, everything from hi on is
     >= key. After the loop lo == hi, so i := lo meets the four search postconditions.
  3. Each Get modifies o, so the loop keeps only what its invariants say about o:
       o stays usable:                o.Valid()                                              R2
       probes never go down:          o.Probes() >= old(o.Probes())   (put it FIRST of the
                                      two below: they subtract, and Pow2 takes a nat)        R3
  4. Two budget invariants, with s = o.Probes() - old(o.Probes()) the probes used so far:
       the window shrinks as fast as the probes grow:   (hi - lo) * Pow2(s) <= …            R3
       the final bound, already true now:               Pow2(s) <= …                        R3
  5. In the body: before Get, snapshot the width and s in ghost variables (R4). After moving lo
     or hi, the new width is at most half the old one. Call a helper lemma (yours, after
     LowerBound) that turns "new width * 2 <= old width" and the old invariants into the new
     ones: the products stay out of the loop's large context (R5, as in W1).             R4, R5
  Checkpoints. Without the step-5 lemma call: one error, "Verification out of resource
  (Client.LowerBound)" at the method. Without the o.Valid() invariant: "a precondition for
  this call could not be proved" at o.Get (requires Valid()) and a postcondition error on
  ensures o.Valid(). Without the probes-never-go-down invariant: a postcondition error on
  ensures o.Probes() >= old(o.Probes()), and "value does not satisfy the subset constraints of
  'nat'" on the width invariant and on the lemma call. Without the final-bound invariant:
  "a postcondition could not be proved on this return path" on the Pow2 ensures. A linear scan
  instead of halving: the same postcondition error.
*/

// BEGIN SPEC
module Client {
  import opened ProbeOracle

  predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }

  function Pow2(k: nat): nat { if k == 0 then 1 else 2 * Pow2(k - 1) }

  method LowerBound(o: Oracle, key: int) returns (i: int)
    requires o.Valid() && Sorted(o.Contents)
    modifies o
    ensures o.Valid()
    ensures 0 <= i <= |o.Contents|
    ensures forall k :: 0 <= k < i ==> o.Contents[k] < key
    ensures forall k :: i <= k < |o.Contents| ==> o.Contents[k] >= key
    ensures o.Probes() >= old(o.Probes())
    ensures Pow2(o.Probes() - old(o.Probes())) <= 2 * |o.Contents| + 1
// END SPEC
  {
    var lo, hi := 0, o.Len();
    while lo < hi
      invariant 0 <= lo <= hi <= |o.Contents|
      invariant forall k :: 0 <= k < lo ==> o.Contents[k] < key
      invariant forall k :: hi <= k < |o.Contents| ==> o.Contents[k] >= key
      invariant o.Valid()
      invariant o.Probes() >= old(o.Probes())
      invariant (hi - lo) * Pow2(o.Probes() - old(o.Probes())) <= |o.Contents|
      invariant Pow2(o.Probes() - old(o.Probes())) <= 2 * |o.Contents| + 1
    {
      ghost var w, s := hi - lo, o.Probes() - old(o.Probes());
      var mid := (lo + hi) / 2;
      var x := o.Get(mid);
      if x < key { lo := mid + 1; } else { hi := mid; }
      // WHY: inline, these two products run out of resource in this loop's context.
      HalvingStep(w, hi - lo, s, |o.Contents|);
    }
    i := lo;
  }

  lemma HalvingStep(w: int, w2: int, s: nat, n: int)
    requires 1 <= w && 0 <= w2 && 2 * w2 <= w && w * Pow2(s) <= n
    ensures w2 * Pow2(s + 1) <= n && Pow2(s + 1) <= 2 * n + 1
  {}
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Binary search for the insertion point (M023's window), reading only through o.Get. The
    budget is a loop invariant: the window halves each time a probe is spent (W1 is the same
    idea with thirds).
H2. Invariants: o.Valid() (R2); o.Probes() >= old(o.Probes()) first (R3); then, with
    s = o.Probes() - old(o.Probes()), (hi - lo) * Pow2(s) <= |o.Contents| and
    Pow2(s) <= 2 * |o.Contents| + 1. Snapshot w, s before Get (R4); a lemma does the products (R5).
H3. lemma HalvingStep(w: int, w2: int, s: nat, n: int)
      requires 1 <= w && 0 <= w2 && 2 * w2 <= w && w * Pow2(s) <= n
      ensures w2 * Pow2(s + 1) <= n && Pow2(s + 1) <= 2 * n + 1
    (body {}), called as HalvingStep(w, hi - lo, s, |o.Contents|); after moving lo or hi.
*/
