/* Guide for H100 (MVCC readers see a consistent snapshot).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` (or `// ◀ Wk`) is the step that entry teaches. Comment it out
    (Cmd+/): the error that the step fixes appears. Uncomment it: the error goes away.
    cheatsheet.md lists, for every step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/14_transactions_and_recovery/H100_mvcc_snapshot_consistency/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H100` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy, edit the copy and run
    `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (integer sequences, no versions).
Assumed: Dafny basics (lemmas and methods with `requires`/`ensures`, `while` loops with
invariants, sequences and slices, datatypes with destructors and discriminators, maps).
*/
module H100Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Plain integer sequences u: seq<int>. Every function below peels off the LAST element, the way
  // the exercise's functions peel off the last commit or the last version:
  //   Sum(u)       the sum of u;
  //   Evens(u)     the even elements of u, in order (a filter that appends [last] or []);
  //   Biggest(u)   the largest element, as At(x), or NotFound for the empty sequence (a fold that
  //                keeps the best element so far; a later element wins a tie);
  //   LastNeg(u)   the last negative element, as At(x), or NotFound;
  //   Up(u)        u strictly increases.
  // Found is the guide's own optional value: NotFound, or At(x) with a field x.
  datatype Found = NotFound | At(x: int)

  ghost function Sum(u: seq<int>): int {
    if |u| == 0 then 0 else Sum(u[..|u| - 1]) + u[|u| - 1]
  }

  ghost function Evens(u: seq<int>): seq<int> {
    if |u| == 0 then []
    else Evens(u[..|u| - 1]) + (if u[|u| - 1] % 2 == 0 then [u[|u| - 1]] else [])
  }

  ghost function Biggest(u: seq<int>): Found {
    if |u| == 0 then NotFound
    else
      var b := Biggest(u[..|u| - 1]);
      var x := u[|u| - 1];
      if b.NotFound? || b.x <= x then At(x) else b
  }

  ghost function LastNeg(u: seq<int>): Found {
    if |u| == 0 then NotFound
    else if u[|u| - 1] < 0 then At(u[|u| - 1])
    else LastNeg(u[..|u| - 1])
  }

  ghost predicate Up(u: seq<int>) {
    forall i, j :: 0 <= i < j < |u| ==> u[i] < u[j]
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive call on the prefix, `L(u[..|u| - 1]);`, in a `{:induction false}` lemma
  // changes the CONTEXT: it adds L's ensures at the shorter sequence (the induction hypothesis).
  // With {:induction false} Dafny assumes no hypothesis by itself, so without the call the
  // verifier knows nothing about Sum(u[..|u| - 1]) (the probe). The call must also prove L's
  // requires at the prefix (here it follows by itself) and shrink `decreases |u|`.
  lemma {:induction false} R1_SumNonneg(u: seq<int>)
    requires forall i :: 0 <= i < |u| ==> u[i] >= 0
    ensures Sum(u) >= 0
    decreases |u|
  {
    if |u| > 0 {
      // ? assert Sum(u[..|u| - 1]) >= 0;
      R1_SumNonneg(u[..|u| - 1]);   // ◀ R1
    }
  }

  // R2 · `assert w + [] == w;` changes the CONTEXT. A filter like Evens appends `[]` when the
  // last element is dropped, so Evens(u) unfolds to Evens(u[..|u| - 1]) + [] (the first probe:
  // known). The verifier knows that sequence has the same length (the second probe), but it does
  // not rewrite `w + []` to `w` by itself, so a function APPLIED to it (Sum here) does not see
  // the two as equal. The assert makes it compare them element by element.
  lemma R2_OddLast(u: seq<int>)
    requires |u| > 0 && u[|u| - 1] % 2 != 0
    ensures Sum(Evens(u)) == Sum(Evens(u[..|u| - 1]))
  {
    // ? assert Evens(u) == Evens(u[..|u| - 1]) + [];
    // ? assert |Evens(u)| == |Evens(u[..|u| - 1])|;
    assert Evens(u[..|u| - 1]) + [] == Evens(u[..|u| - 1]);   // ◀ R2
  }

  // R3 · two sequence steps change the CONTEXT for a function on a concatenation a + b, in an
  // induction on b from the back. Sum(a + b) unfolds to Sum((a + b)[..|a + b| - 1]) plus the last
  // element, and the hypothesis is about a + b[..|b| - 1]: the verifier does not see that these
  // two are the same sequence until the first step says so. In the base case b is empty, and
  // `assert a + b == a;` lets it rewrite Sum(a + b) to Sum(a).
  lemma {:induction false} R3_SumAppend(a: seq<int>, b: seq<int>)
    ensures Sum(a + b) == Sum(a) + Sum(b)
    decreases |b|
  {
    if |b| == 0 {
      assert a + b == a;                                  // ◀ R3
    } else {
      assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];  // ◀ R3
      R3_SumAppend(a, b[..|b| - 1]);
    }
  }

  // R4 · a lemma whose ensures is a membership `y in u` changes the CONTEXT. From `y in u` the
  // verifier finds an index of y by itself, so every fact `forall j :: 0 <= j < |u| ==> P(u[j])`
  // in the context applies to y. R4_BiggestIn is that lemma for Biggest (proved as in R1).
  // R4_Below then needs only the call: before it, the bound is unknown (the probe).
  lemma {:induction false} R4_BiggestIn(u: seq<int>)
    ensures Biggest(u).At? ==> Biggest(u).x in u
    decreases |u|
  {
    if |u| > 0 {
      R4_BiggestIn(u[..|u| - 1]);
    }
  }

  lemma {:induction false} R4_Below(u: seq<int>, t: int)
    requires forall j :: 0 <= j < |u| ==> u[j] < t
    ensures Biggest(u).At? ==> Biggest(u).x < t
  {
    // ? assert Biggest(u).At? ==> Biggest(u).x < t;
    R4_BiggestIn(u);   // ◀ R4
  }

  // R5 · a `ghost` parameter changes the CONTEXT only: the caller passes it, specs and lemma
  // calls may use it, code may not read it (the probe is rejected before verification). Code
  // learns about it only through a requires that ties it to a compiled parameter.
  method R5_Ghost(ghost g: seq<int>, u: seq<int>) returns (n: nat)
    requires u == g + g    // ◀ R5
    ensures n == 2 * |g|
  {
    // ? n := 2 * |g|;
    n := |u|;
  }

  // R6 · a backward scan with the invariant `F(u) == F(u[..i])` changes the GOAL LIST. F peels
  // off the last element, and the elements at i and above are the ones already skipped; the
  // invariant says skipping them changed nothing. Three goals need help:
  //   on entry i == |u|, and F(u) == F(u[..i]) needs u[..i] seen as u (the step before the loop);
  //   kept by a pass: F(u[..i + 1]) unfolds to F(u[..i]) only after the step at the end of the
  //   body;
  //   after the loop i == 0, and u[..0] is [] by itself (the last probe).
  // The method also returns the stop position n, with "everything from n on was skipped" in its
  // ensures; the forall invariant over positions i and up carries that fact through the loop.
  // `var i := |u|` makes i an int, not a nat: the bound invariant keeps the slice u[..i] in range.
  // At an element that stops the scan the function unfolds by itself (the probe in the body),
  // and `return` leaves the loop without checking the invariant.
  method R6_LastNeg(u: seq<int>) returns (r: Found, n: nat)
    ensures n <= |u|
    ensures forall j :: n <= j < |u| ==> u[j] >= 0
    ensures r == LastNeg(u)
  {
    var i := |u|;
    assert u[..i] == u;                                 // ◀ R6
    while i > 0
      invariant 0 <= i <= |u|
      invariant forall j :: i <= j < |u| ==> u[j] >= 0  // ◀ R6
      invariant LastNeg(u) == LastNeg(u[..i])           // ◀ R6
    {
      i := i - 1;
      if u[i] < 0 {
        // ? assert LastNeg(u[..i + 1]) == At(u[i]);
        return At(u[i]), i + 1;
      }
      assert u[..i + 1][..i] == u[..i];                 // ◀ R6
    }
    // ? assert u[..i] == [];
    return NotFound, 0;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: an induction over a filter. Both cases need the hypothesis (R1); the case
  // that drops the last element also needs the empty-append step (R2).
  lemma {:induction false} W1_EvensBelow(u: seq<int>)
    requires forall i :: 0 <= i < |u| ==> u[i] >= 0
    ensures Sum(Evens(u)) <= Sum(u)
    decreases |u|
  {
    if |u| > 0 {
      var p := u[..|u| - 1];
      W1_EvensBelow(p);                       // ◀ W1
      if u[|u| - 1] % 2 != 0 {
        assert Evens(p) + [] == Evens(p);     // ◀ W1
      }
    }
  }

  // W2 · R1 + R4 on a sorted sequence: in an increasing sequence the last element is the
  // biggest. Biggest(u) compares the last element with the best of the prefix; R4_BiggestIn
  // says that best is IN the prefix, and Up makes every element of the prefix smaller than the
  // last one (the probe: unknown before the call).
  lemma {:induction false} W2_UpBiggest(u: seq<int>)
    requires Up(u) && |u| > 0
    ensures Biggest(u) == At(u[|u| - 1])
  {
    // ? assert Biggest(u[..|u| - 1]).At? ==> Biggest(u[..|u| - 1]).x < u[|u| - 1];
    R4_BiggestIn(u[..|u| - 1]);   // ◀ W2
  }
}
