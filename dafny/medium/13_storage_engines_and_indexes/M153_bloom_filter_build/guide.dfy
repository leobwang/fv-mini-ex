/* Guide for M153 (Bloom filter: exact bits, no false negatives).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/13_storage_engines_and_indexes/M153_bloom_filter_build/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M153` runs every experiment and
    prints what it says. `tools/check-file` only takes files inside a problem folder; for a
    scratch copy elsewhere run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1
    <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (lamps and badges, no filter).
Assumed: Dafny basics (methods and lemmas, `requires`/`ensures`, `for` loops with invariants,
arrays, sequences and slices, `exists`).
*/
module M153Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A door panel with 8 lamps, true = on. A visitor's badge number x (an int) switches on two
  // lamps, Lamp(0, x) and Lamp(1, x), where Lamp(i, x) = (x + 3i) % 8. Lit(xs, j): some lamp of
  // some badge in xs is lamp j. Lit is ghost, like the exercise's predicates.
  function Lamp(i: nat, x: int): nat
    requires i < 2
  {
    (x + 3 * i) % 8
  }

  ghost predicate Lit(xs: seq<int>, j: int) {
    exists n, i :: 0 <= n < |xs| && 0 <= i < 2 && Lamp(i, xs[n]) == j
  }

  // ==== Part R ===============================================================================

  // R1 · `new bool[n](_ => false)` changes the CONTEXT: every cell is known to be false. A plain
  // `new bool[n]` gives n cells the verifier knows nothing about (the first probe), so a proof
  // that needs "all off at the start" must use the initializer form.
  method R1_init(n: nat) returns (b: array<bool>)
    ensures b.Length == n
    ensures forall k :: 0 <= k < n ==> !b[k]
  {
    b := new bool[n];
    // ? assert forall k :: 0 <= k < n ==> !b[k];
    b := new bool[n](_ => false);                                   // ◀ R1
  }

  // R2 · an invariant `b[j] <==> exists i' :: 0 <= i' < i && P(i', j)` changes the GOAL LIST: it
  // says which cells the passes so far have set, exactly. It holds at i = 0 (the exists is empty,
  // so every cell is off) and one pass keeps it: the write b[Lamp(i, x)] := true puts the term
  // Lamp(i, x) into the proof, and that term is the witness i' = i for the newly set cell. Here
  // the badge lights its first c lamps, c <= 2 given as a parameter, so the loop runs c passes.
  method R2_one(x: int, c: nat) returns (b: array<bool>)
    requires c <= 2
    ensures b.Length == 8
    ensures forall j :: 0 <= j < 8 ==> (b[j] <==> exists i :: 0 <= i < c && Lamp(i, x) == j)
  {
    b := new bool[8](_ => false);
    for i := 0 to c
      invariant forall j :: 0 <= j < 8 ==> (b[j] <==> exists i' :: 0 <= i' < i && Lamp(i', x) == j)  // ◀ R2
    {
      b[Lamp(i, x)] := true;
    }
  }

  // R3 · a nested loop that writes an array changes the CONTEXT: at the inner loop's head the
  // verifier forgets every cell of the array, including the ones the outer invariant was about.
  // So the inner loop must restate them. Without that, the miss is reported on the OUTER
  // invariant, which can no longer be shown after the inner loop. Here lamp 0 is a power lamp
  // switched on first, and the passes write only lamps 1 .. 7.
  method R3_nested(m: nat) returns (b: array<bool>)
    ensures b.Length == 8 && b[0]
  {
    b := new bool[8];
    b[0] := true;
    for r := 0 to m
      invariant b[0]
    {
      for i := 0 to 2
        invariant b[0]                                              // ◀ R3
      {
        b[(r + i) % 7 + 1] := true;
      }
    }
  }

  // R4 · an accumulator invariant `r <==> forall i' :: 0 <= i' < i ==> P(i')` changes the GOAL
  // LIST: code computes a ghost `forall` over 0 .. c by folding P(i) into r with &&, and the
  // invariant says what r holds after i passes. At i = 0 the forall is empty (r = true); at i = c
  // it is the ensures. The verifier knows b[..][p] == b[p] by itself. AllOn(b, x, c): the first
  // c lamps of badge x are all on.
  ghost predicate AllOn(b: seq<bool>, x: int, c: nat)
    requires |b| == 8 && c <= 2
  {
    forall i :: 0 <= i < c ==> b[Lamp(i, x)]
  }

  method R4_all(b: array<bool>, x: int, c: nat) returns (r: bool)
    requires b.Length == 8 && c <= 2
    ensures r == AllOn(b[..], x, c)
  {
    r := true;
    for i := 0 to c
      invariant r <==> forall i' :: 0 <= i' < i ==> b[Lamp(i', x)]   // ◀ R4
    {
      r := r && b[Lamp(i, x)];
      // ? r := b[Lamp(i, x)];
    }
  }

  // R5 · `var n, i :| P(n, i);` (assign such that) changes the CONTEXT: from a known `exists`
  // (here the requires, unfolded) it gives names to one pair of witnesses. Afterwards P(n, i) is
  // known and nothing else about n and i: which badge and which lamp it was is not known.
  lemma R5_name(xs: seq<int>, j: int)
    requires Lit(xs, j)
  {
    var n, i :| 0 <= n < |xs| && 0 <= i < 2 && Lamp(i, xs[n]) == j;
    // ? assert Lamp(i, xs[n]) == j;
    // ? assert n < |xs| && i < 2;
    // ? assert Lamp(0, xs[n]) == j;
  }

  // R6 · `assert P(t);` before an `exists m :: P(m)` goal changes the CONTEXT: the verifier never
  // invents a witness, it tries only terms already in the proof. Asserting P at the right term
  // puts it in. In a concatenation s + t, element k of t is element |s| + k of s + t; element k
  // of s keeps its index. So the witness for a member of t is |s| + k (the probe at k fails).
  lemma R6_witness(s: seq<int>, t: seq<int>, k: nat, j: int)
    requires k < |t| && Lamp(0, t[k]) == j
    ensures exists m :: 0 <= m < |s + t| && Lamp(0, (s + t)[m]) == j
  {
    // ? assert Lamp(0, (s + t)[k]) == j;
    assert Lamp(0, (s + t)[|s| + k]) == j;                          // ◀ R6
  }

  // R7 · `forall k | R(k) ensures Q(k) { … }` (forall statement) changes the CONTEXT: it proves
  // Q(k) for an arbitrary k with R(k), and the body may use proof steps about that k (an assert,
  // a :|, an if). Afterwards forall k :: R(k) ==> Q(k) is known. A goal that needs a different
  // witness for each k is proved this way.
  lemma R7_each(s: seq<int>, t: seq<int>)
    ensures forall k :: 0 <= k < |t| ==> exists m :: 0 <= m < |s + t| && (s + t)[m] % 8 == t[k] % 8
  {
    forall k | 0 <= k < |t|
      ensures exists m :: 0 <= m < |s + t| && (s + t)[m] % 8 == t[k] % 8
    {
      assert (s + t)[|s| + k] % 8 == t[k] % 8;                      // ◀ R7
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + nested invariants: switch on the lamps of every badge in xs, and prove the
  // one-way fact "every lamp a badge lights is on". The outer invariant covers the badges done,
  // xs[..n]. The inner loop writes b, so it restates the outer invariant (R3; written with k so
  // the two lines differ) and adds the lamps of the current badge done so far. At n = |xs|,
  // xs[..n] is xs with no step, and the move from xs[..n] plus all lamps of xs[n] to
  // xs[..n + 1] needs none either. This one-way fact needs no initializer: a lamp that is on by
  // accident does not break it. "Exactly these lamps" would.
  method W1_panel(xs: seq<int>) returns (b: array<bool>)
    ensures b.Length == 8
    ensures forall j :: 0 <= j < 8 && Lit(xs, j) ==> b[j]
  {
    b := new bool[8];
    for n := 0 to |xs|
      invariant forall j :: 0 <= j < 8 && Lit(xs[..n], j) ==> b[j]           // ◀ W1
    {
      for i := 0 to 2
        invariant forall k :: 0 <= k < 8 && Lit(xs[..n], k) ==> b[k]         // ◀ W1
        invariant forall i' :: 0 <= i' < i ==> b[Lamp(i', xs[n])]             // ◀ W1
      {
        b[Lamp(i, xs[n])] := true;
      }
    }
  }

  // W2 · R5 + R6 + R7: every lamp lit by the badges xs is lit by xs + ys. One forall statement
  // over the lamps (R7); in it, name the badge and the lamp (R5) and assert the witness in
  // xs + ys (R6). A badge of xs keeps its position in xs + ys. The other way, from xs + ys back
  // to xs or ys, needs no step (the last probe).
  lemma W2_more(xs: seq<int>, ys: seq<int>)
    ensures forall j :: 0 <= j < 8 && Lit(xs, j) ==> Lit(xs + ys, j)
  {
    forall j | 0 <= j < 8 && Lit(xs, j)
      ensures Lit(xs + ys, j)
    {
      var n, i :| 0 <= n < |xs| && 0 <= i < 2 && Lamp(i, xs[n]) == j;
      assert Lamp(i, (xs + ys)[n]) == j;                                     // ◀ W2
    }
    // ? assert forall j :: 0 <= j < 8 && Lit(xs + ys, j) ==> Lit(xs, j) || Lit(ys, j);
  }
}
