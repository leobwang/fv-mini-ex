/* Guide for M218 (Two-level all-reduce equals flat all-reduce).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/18_rdma_and_collectives/M218_hierarchical_allreduce/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M218` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (crates of apples on pallets,
not GPUs and shards).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, sequences and slices, `forall`, recursion).
*/
module M218Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A crate holds some apples and carries a tag. Apples(cs) is the number of apples in a list of
  // crates; like the exercise's sums, it peels off the LAST crate. A pallet is a list of crates;
  // Load(p) is the truck's load after it takes the pallets p[0], p[1], ... in order, also by
  // peeling off the last one. Stack(p, P, n) says p is P pallets of n crates each;
  // Layer(p, P, n, j) is crate j of every pallet: layer j of the stack. Tally(p, P, n) gives every
  // pallet a card per layer: card j of pallet k holds the number of apples in layer j.
  datatype Crate = Crate(apples: int, tag: int)

  ghost function Apples(cs: seq<Crate>): int
  {
    if |cs| == 0 then 0 else Apples(cs[..|cs| - 1]) + cs[|cs| - 1].apples
  }

  function Load(p: seq<seq<Crate>>): seq<Crate>
  {
    if |p| == 0 then [] else Load(p[..|p| - 1]) + p[|p| - 1]
  }

  predicate Stack(p: seq<seq<Crate>>, P: int, n: int)
  {
    1 <= P && 1 <= n && |p| == P && forall k :: 0 <= k < P ==> |p[k]| == n
  }

  function Layer(p: seq<seq<Crate>>, P: int, n: int, j: int): seq<Crate>
    requires Stack(p, P, n) && 0 <= j < n
  {
    seq(P, k requires 0 <= k < P => p[k][j])
  }

  ghost function Tally(p: seq<seq<Crate>>, P: int, n: int): seq<seq<int>>
    requires Stack(p, P, n)
  {
    seq(P, k requires 0 <= k < P => seq(n, j requires 0 <= j < n => Apples(Layer(p, P, n, j))))
  }

  // ==== Part R ===============================================================================

  // R1 · `{:induction false}` plus a recursive call on the prefixes changes the CONTEXT: the
  // lemma's ensures for the shorter lists becomes known, and the function peels off the last
  // element, so one more element gives the claim. Here: two lists of crates that agree on the
  // apples, crate by crate, hold as many apples. The lists themselves need not be equal (the
  // tags may differ), so no equation between them helps. Without {:induction false} Dafny may
  // try the induction by itself, and the call would be silently redundant.
  lemma {:induction false} R1_agree(a: seq<Crate>, b: seq<Crate>)
    requires |a| == |b|
    requires forall i :: 0 <= i < |a| ==> a[i].apples == b[i].apples
    ensures Apples(a) == Apples(b)
  {
    // ? assert a == b;
    if |a| > 0 {
      R1_agree(a[..|a| - 1], b[..|b| - 1]);   // ◀ R1
    }
  }

  // R2 · a forall statement `forall k | 0 <= k < n { L(k); }` changes the CONTEXT: the call's
  // ensures for EVERY k in range, as one `forall` fact. That is how a lemma about one object
  // proves an ensures that is a `forall` over many.
  lemma R2_every_pallet(p: seq<seq<Crate>>, q: seq<seq<Crate>>)
    requires |p| == |q|
    requires forall k :: 0 <= k < |p| ==> |p[k]| == |q[k]|
    requires forall k, i :: 0 <= k < |p| && 0 <= i < |p[k]| ==> p[k][i].apples == q[k][i].apples
    ensures forall k :: 0 <= k < |p| ==> Apples(p[k]) == Apples(q[k])
  {
    forall k | 0 <= k < |p| { R1_agree(p[k], q[k]); }   // ◀ R2
  }

  // R3 · inside a forall statement, a call on a named function of the bound variable,
  // `forall j | … { L(Layer(p, P, n, j), Layer(q, P, n, j)); }`, changes the CONTEXT with a
  // `forall j` fact whose trigger is Layer(p, P, n, j): the verifier uses it wherever such a term
  // appears, as when Tally unfolds in the ensures. The same call with the comprehension written
  // out gives a `forall j` with no trigger: Dafny warns "Could not find a trigger for this
  // quantifier" (the checker treats warnings as errors), and the fact is never used.
  // Commenting out the ◀ R3 line removes the whole statement, which is R2's lesson again. The R3
  // experiment is the SWAP: comment out the ◀ R3 line AND uncomment the probe below it. You get
  // the warning at the probe's line and "a postcondition could not be proved" at R3_layers' `{`.
  // (The probe alone, with the ◀ R3 line still there, gives just the warning.)
  lemma R3_layers(p: seq<seq<Crate>>, q: seq<seq<Crate>>, P: int, n: int)
    requires Stack(p, P, n) && Stack(q, P, n)
    requires forall k, j :: 0 <= k < P && 0 <= j < n ==> p[k][j].apples == q[k][j].apples
    ensures forall k, j :: 0 <= k < P && 0 <= j < n ==> Tally(p, P, n)[k][j] == Tally(q, P, n)[k][j]
  {
    forall j | 0 <= j < n { R1_agree(Layer(p, P, n, j), Layer(q, P, n, j)); }   // ◀ R3
    // ? forall j | 0 <= j < n { R1_agree(seq(P, k requires 0 <= k < P => p[k][j]), seq(P, k requires 0 <= k < P => q[k][j])); }
  }

  // R4 · extensionality asserts on an append change the CONTEXT. Apples(a + b) unfolds to
  // Apples((a + b)[..|a + b| - 1]) + the last crate, and the verifier does not see by itself that
  // the prefix is a + b[..|b| - 1], or that a + b is a when b is empty. The assert makes it
  // compare the two sequences element by element; afterwards they are the same term.
  lemma R4_drop_last(a: seq<Crate>, b: seq<Crate>)
    requires 0 < |b|
    ensures Apples(a + b) == Apples(a + b[..|b| - 1]) + b[|b| - 1].apples
  {
    assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];   // ◀ R4
  }

  lemma R4_empty(a: seq<Crate>, b: seq<Crate>)
    requires |b| == 0
    ensures Apples(a + b) == Apples(a)
  {
    assert a + b == a;   // ◀ R4
  }

  // R5 · what the verifier unfolds by itself, with no step. A recursive function applied to a
  // variable unfolds one level, exactly as written in its body (Load on p[..|p| - 1] and the
  // last pallet; Apples on the last crate). A slice keeps the elements it keeps (p[..n][k] is
  // p[k]), so a `forall` requires about p holds for the prefix. What needs the append lemma of
  // W1 is splitting Apples over the `+` that Load builds.
  lemma R5_unfold(p: seq<seq<Crate>>, cs: seq<Crate>, k: int)
    requires 0 < |p| && 0 < |cs| && 0 <= k < |p| - 1
  {
    // ? assert Load(p) == Load(p[..|p| - 1]) + p[|p| - 1];
    // ? assert Apples(cs) == Apples(cs[..|cs| - 1]) + cs[|cs| - 1].apples;
    // ? assert p[..|p| - 1][k] == p[k];
    // ? assert Apples(Load(p)) == Apples(Load(p[..|p| - 1])) + Apples(p[|p| - 1]);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R4: apples over an append. Induction on b, because Apples peels off the last crate
  // and the last crate of a + b is b's. Two separate branches: the empty b (R4) and the step
  // (R4, then the recursive call R1).
  lemma {:induction false} W1_append(a: seq<Crate>, b: seq<Crate>)
    ensures Apples(a + b) == Apples(a) + Apples(b)
  {
    if |b| == 0 {
      assert a + b == a;                                   // ◀ W1
    } else {
      assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];   // ◀ W1
      W1_append(a, b[..|b| - 1]);                          // ◀ W1
    }
  }

  // W2 · R1 + R5 + W1: the clerk writes one slip per pallet, and slip k records Apples(p[k]).
  // The slips together hold as many apples as the whole load. The slips are ANY list whose
  // entry k holds pallet k's count (not a list built from p), so the statement survives taking
  // prefixes: the recursive call is on p[..k] and s[..k]. Then W1 splits the load's last `+`.
  lemma {:induction false} W2_slips(p: seq<seq<Crate>>, s: seq<Crate>)
    requires |s| == |p|
    requires forall k :: 0 <= k < |p| ==> s[k].apples == Apples(p[k])
    ensures Apples(s) == Apples(Load(p))
  {
    if |p| > 0 {
      var k := |p| - 1;
      W2_slips(p[..k], s[..k]);       // ◀ W2
      W1_append(Load(p[..k]), p[k]);  // ◀ W2
    }
  }
}
