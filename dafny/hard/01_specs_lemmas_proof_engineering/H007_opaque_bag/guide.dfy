/* Guide for H007 (A bag behind an opaque abstraction).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/01_specs_lemmas_proof_engineering/H007_opaque_bag/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H007` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no count sequences, no Abs).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences and slices), `opaque` and `reveal` with interface lemmas (M009), forall statements
(M003), `{:induction false}` with the hypothesis as a call (M006, H004).
*/
module H007Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // One opaque multiset, defined in R1; the lemmas and methods below are about it.
  //   R1_Ones(n)  the multiset {0, 1, …, n - 1}: each number below n once, nothing else. It is
  //               built by multiplicity updates: R1_Ones(n - 1) with the count of n - 1 set to 1.

  // ==== Part R ===============================================================================

  // R1 · `reveal R1_Ones();` inside ONE characterization lemma changes the CONTEXT of that lemma
  // only: the body of the opaque R1_Ones becomes known there (the probes before and after the
  // reveal). The lemma states the one fact every other proof needs, the count of each x, and
  // proves it by induction: the hypothesis at n - 1 is a call (`{:induction false}`). Everything
  // else about R1_Ones is then proved from this lemma, never from the body. Outside the lemma the
  // body stays hidden (the probe R1_Peek). Without the attribute, Dafny's automatic induction
  // proves the lemma from the reveal alone (the probe R1_Auto).
  opaque ghost function R1_Ones(n: nat): multiset<nat>
  {
    if n == 0 then multiset{} else R1_Ones(n - 1)[n - 1 := 1]
  }

  lemma {:induction false} R1_OnesCount(n: nat, x: nat)
    ensures R1_Ones(n)[x] == if x < n then 1 else 0
  {
    // ? assert n > 0 ==> R1_Ones(n) == R1_Ones(n - 1)[n - 1 := 1];
    reveal R1_Ones();                 // ◀ R1
    // ? assert 0 < n ==> R1_Ones(n) == R1_Ones(n - 1)[n - 1 := 1];
    if n > 0 {
      R1_OnesCount(n - 1, x);         // ◀ R1
    }
  }

  // ? lemma R1_Peek() ensures R1_Ones(1)[0] == 1 { }
  // ? lemma R1_Auto(n: nat, x: nat) ensures R1_Ones(n)[x] == if x < n then 1 else 0 { reveal R1_Ones(); }

  // R2 · multiset counts change the CONTEXT with no help: for a multiset m, m[y] is the number of
  // copies of y, and the verifier knows the count of y in m + p, in m - p, in multiset{x} and in
  // the multiplicity update m[x := k] (m with the count of x set to k) from the counts in m and p.
  // The size |m[x := k]| is |m| - m[x] + k: it depends on the OLD count m[x], so the size grows
  // by k only where m[x] == 0 is known. The probes are the count facts; the step is m[x] == 0.
  lemma R2_Update(m: multiset<nat>, x: nat, k: nat, y: nat)
    requires m[x] == 0                // ◀ R2
    requires y != x
    ensures |m[x := k]| == |m| + k
  {
    // ? assert m[x := k][x] == k;
    // ? assert m[x := k][y] == m[y];
    // ? assert (m + multiset{x})[x] == 1;
    // ? assert (m - multiset{y})[y] + 1 == m[y];
    // ? assert m[y] > 0 ==> (m - multiset{y})[y] == m[y] - 1;
  }

  // R3 · a forall statement over the counts, `forall y: nat ensures A[y] == B[y] { … }`, changes
  // the CONTEXT: afterwards A[y] == B[y] is known for every y, and two multisets with the same
  // counts are equal, so A == B follows with nothing more. Here A and B are built from the opaque
  // R1_Ones, so each count comes from a call of the characterization lemma (R1) in the body, one
  // per opaque multiset. Before the forall the verifier knows no count of R1_Ones(n) (the
  // first probe); after it, every count (the second).
  lemma R3_OnesNext(n: nat)
    requires n > 0
    ensures R1_Ones(n) == R1_Ones(n - 1)[n - 1 := 1]
  {
    // ? assert R1_Ones(n)[n - 1] == 1;
    forall y: nat
      ensures R1_Ones(n)[y] == R1_Ones(n - 1)[n - 1 := 1][y]
    {
      R1_OnesCount(n, y);             // ◀ R3
      R1_OnesCount(n - 1, y);         // ◀ R3
    }
    // ? assert 1 == R1_Ones(n)[n - 1];
  }

  // R4 · `seq(n, i requires 0 <= i < n => e)` changes the CONTEXT: a sequence of length n whose
  // entry i is e. The verifier checks e for every i the lambda may get, so an e that indexes
  // another sequence needs the `requires` that bounds i (the first probe: without it, "index out
  // of range"). Afterwards the length and every entry are known (the other probes).
  method R4_Inc(a: seq<nat>) returns (s: seq<nat>)
    ensures |s| == |a|
  {
    // ? var bad := seq(|a|, i => a[i] + 1);
    s := seq(|a|, i requires 0 <= i < |a| => a[i] + 1);
    // ? assert |s| == |a|;
    // ? assert forall i :: 0 <= i < |a| ==> s[i] == a[i] + 1;
  }

  // R5 · `assert s[..i + 1] == s[..i] + [s[i]];` changes the CONTEXT. A fact about s[..i] plus one
  // element is a fact about the sequence s[..i] + [s[i]]; the verifier must see that this IS
  // s[..i + 1], and the assert makes it compare the two element by element (extensionality).
  // After it, multiset(s[..i + 1]) splits into multiset(s[..i]) and the one new element.
  lemma R5_Split(s: seq<nat>, i: nat)
    requires i < |s|
    ensures multiset(s[..i + 1]) == multiset(s[..i]) + multiset{s[i]}
  {
    // ? assert multiset(s[..i] + [s[i]]) == multiset(s[..i]) + multiset{s[i]};
    assert s[..i + 1] == s[..i] + [s[i]];   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: |R1_Ones(n)| computed by a loop, reasoning through the lemmas only.
  //   before the loop: R1_Ones(0) is empty, by a forall over the counts (R3, R1);
  //   invariant: k is the size of R1_Ones(i);
  //   in the body: R1_Ones(i + 1) is R1_Ones(i) with the count of i set to 1 (R3), and
  //   that update grows the size by 1 only because the old count of i is 0 (R2, from R1).
  method W1_Card(n: nat) returns (k: nat)
    ensures k == |R1_Ones(n)|
  {
    k := 0;
    forall y: nat
      ensures R1_Ones(0)[y] == 0
    {
      R1_OnesCount(0, y);             // ◀ W1
    }
    for i := 0 to n
      invariant k == |R1_Ones(i)|     // ◀ W1
    {
      R3_OnesNext(i + 1);             // ◀ W1
      R1_OnesCount(i, i);             // ◀ W1
      k := k + 1;
    }
  }

  // W2 · R5 in a loop: collect the elements of s into a multiset, one per pass.
  //   invariant: m is the multiset of the part already scanned, s[..i];
  //   in the body: split s[..i + 1] before adding s[i] (R5);
  //   after the loop: the scanned part s[..|s|] is s itself (one more extensionality step).
  method W2_Collect(s: seq<nat>) returns (m: multiset<nat>)
    ensures m == multiset(s)
  {
    m := multiset{};
    for i := 0 to |s|
      invariant m == multiset(s[..i])           // ◀ W2
    {
      assert s[..i + 1] == s[..i] + [s[i]];     // ◀ W2
      m := m + multiset{s[i]};
    }
    // ? assert m == multiset(s[..|s|]);
    // ? assert m == multiset(s);
    assert s[..|s|] == s;                       // ◀ W2
  }
}
