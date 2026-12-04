/* Guide for H035 (Chinese remainder for k pairwise-coprime moduli).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/05_number_theory_and_arithmetic/H035_crt_many_moduli/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H035` runs every experiment and
    prints what it says.
  - `tools/check-file` accepts only files inside a problem folder. To verify a scratch copy
    anywhere else with the checker's learner flags:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <path>`.
Part R: one entry per construct the exercise needs, on the guide's own objects: sums of two
squares (TwoSq), a sum over a sequence (Total), and "p divides N" read as a remainder. No
modulus is combined with another, nothing is coprime, and no product of a sequence appears.
Part W: R4's loop with R5's forall statement inside it, on a sequence of sums of two squares:
a per-index invariant re-proved after the running value changes.
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` loops, sequences and slices,
`:|`), from prefix_sums the unfolding step `assert s[..k + 1][..k] == s[..k];`, and from
division_is_unique the mod toolkit.
*/
module H035Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Divides, the same text as the exercise's GIVEN block: an exists, not %.
  ghost predicate Divides(d: int, n: int) { exists k :: n == d * k }

  // TwoSq(n): n is a sum of two squares. Like Coprime, an exists with TWO witnesses.
  ghost predicate TwoSq(n: int) { exists a, b :: n == a * a + b * b }

  // Total(s): the sum of s, peeling the LAST element (as the exercise's Prod does).
  function Total(s: seq<int>): int { if |s| == 0 then 0 else Total(s[..|s| - 1]) + s[|s| - 1] }

  // The mod toolkit, as in the exercise's GIVEN block (proved in division_is_unique). Only
  // DivModUnique is called below, by QuotOfProduct; MulLe is what its proof needs.
  lemma MulLe(a: int, b: int, c: int)
    requires a <= b && c >= 0
    ensures a * c <= b * c
  {
  }

  lemma DivModUnique(x: int, m: int, q: int, r: int)
    requires m > 0 && 0 <= r < m && x == q * m + r
    ensures x / m == q && x % m == r
  {
    if q > x / m {
      MulLe(x / m + 1, q, m);
    } else if q < x / m {
      MulLe(q + 1, x / m, m);
    }
  }

  // QuotOfProduct: a lemma stated for a product a * b of two positive numbers. R3 uses it.
  lemma QuotOfProduct(a: int, b: int)
    requires a > 0 && b > 0
    ensures (a * b) / a == b && (a * b) % a == 0
  {
    DivModUnique(a * b, a, b, 0);
  }

  // ==== Part R ===============================================================================

  // R1 · `var a, b :| P(a, b);` and a witness `assert` change the CONTEXT. One `:|` can name both
  // witnesses of a known two-variable exists; afterwards P(a, b) is known about them, and nothing
  // else. To PROVE a two-variable exists, the verifier needs both terms in the proof: assert the
  // body at them. It checks the polynomial identity itself, but it never invents a + b or a - b.
  lemma R1_two_witnesses(n: int)
    requires TwoSq(n)
    ensures TwoSq(2 * n)
  {
    var a, b :| n == a * a + b * b;
    // ? assert n == a * a + b * b;
    assert 2 * n == (a + b) * (a + b) + (a - b) * (a - b);   // ◀ R1
  }

  // R2 · a recursive call `L(s[..|s| - 1]);` in a {:induction false} lemma changes the CONTEXT: L's
  // ensures at the prefix becomes known (the induction hypothesis). Its requires at the prefix is
  // a goal, and an elementwise requires on s holds for the prefix by itself. Total(s) unfolds to
  // Total(s[..|s| - 1]) + s[|s| - 1] with no step, because s is the whole sequence.
  lemma {:induction false} R2_fold_induction(s: seq<int>)
    requires forall j :: 0 <= j < |s| ==> s[j] >= 1
    ensures Total(s) >= |s|
  {
    if |s| > 0 {
      // ? assert Total(s) == Total(s[..|s| - 1]) + s[|s| - 1];
      // ? assert Total(s[..|s| - 1]) >= |s| - 1;
      R2_fold_induction(s[..|s| - 1]);    // ◀ R2
    }
  }

  // R3 · naming the witness of Divides(p, N), then calling a lemma stated for a product, changes
  // the CONTEXT. After `var k :| N == p * k;` the verifier rewrites N as p * k wherever it needs
  // to, so the lemma's ensures about p * k is about N; and from N > 0, p > 0 it knows k > 0, the
  // lemma's requires. Without the call, a remainder fact about N runs out of resource.
  lemma R3_lemma_at_witness(N: int, p: int)
    requires N > 0 && p > 0 && Divides(p, N)
    ensures N % p == 0 && N / p > 0
  {
    var k :| N == p * k;
    // ? assert k > 0;
    // ? assert (p * k) % p == 0;
    QuotOfProduct(p, k);      // ◀ R3
  }

  // R4 · a `for` loop over a sequence with `invariant t == F(s[..i])` changes the GOAL LIST. Two
  // extensionality steps make it go through. In the body, F(s[..i + 1]) unfolds to F(s[..i]) only
  // after `assert s[..i + 1][..i] == s[..i];` (prefix_sums' R3). After the loop the invariant is
  // known at i = |s|, about s[..|s|]: the ensures, about s, needs `assert s[..|s|] == s;`.
  method R4_fold_loop(s: seq<int>) returns (t: int)
    ensures t == Total(s)
  {
    t := 0;
    for i := 0 to |s|
      invariant t == Total(s[..i])
    {
      // ? assert Total(s[..i + 1]) == Total(s[..i]) + s[i];
      assert s[..i + 1][..i] == s[..i];   // ◀ R4
      t := t + s[i];
    }
    // ? assert t == Total(s[..|s|]);
    // ? assert t == Total(s);
    assert s[..|s|] == s;                  // ◀ R4
  }

  // R5 · `forall j | R(j) ensures Q(j) { L1(..); L2(..); }` changes the CONTEXT: afterwards
  // forall j :: R(j) ==> Q(j) is known. The body proves Q at one arbitrary j, and may chain
  // calls: the first call's ensures supplies the second call's requires. With two statements in
  // the body the `ensures` is required (without it Dafny concludes nothing and warns).
  lemma R5_forall_two_calls(s: seq<int>)
    requires forall j :: 0 <= j < |s| ==> TwoSq(s[j])
    ensures forall j :: 0 <= j < |s| ==> TwoSq(4 * s[j])
  {
    forall j | 0 <= j < |s| ensures TwoSq(4 * s[j]) {
      R1_two_witnesses(s[j]);          // ◀ R5
      // ? assert TwoSq(2 * s[j]);
      R1_two_witnesses(2 * s[j]);      // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R5 (+ R1): a loop whose per-index invariant is about a running value w. Each pass
  // makes a new value w' from w, so the invariant's facts are about the OLD w. A forall statement
  // in the body re-proves them at w', one arbitrary j at a time, from the invariant at w (the
  // probe inside it); the new position i gets its fact separately. `seq(n, f)` is the sequence
  // f(0), ..., f(n - 1): here every earlier entry doubled.
  method W1_double_earlier(s: seq<int>) returns (w: seq<int>)
    requires forall j :: 0 <= j < |s| ==> TwoSq(s[j])
    ensures |w| == |s| && forall j :: 0 <= j < |s| ==> TwoSq(w[j])
  {
    w := [];
    for i := 0 to |s|
      invariant |w| == i
      invariant forall j :: 0 <= j < i ==> TwoSq(w[j])
    {
      var w' := seq(i, j requires 0 <= j < i => 2 * w[j]);
      // ? assert forall j :: 0 <= j < i ==> TwoSq(w'[j]);
      forall j | 0 <= j < i ensures TwoSq(w'[j]) {
        // ? assert TwoSq(w[j]);
        R1_two_witnesses(w[j]);        // ◀ W1
      }
      w := w' + [s[i]];
    }
  }
}
