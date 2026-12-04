/* Guide for H095 (Sort-merge join with duplicate keys).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/13_storage_engines_and_indexes/H095_sort_merge_join/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H095` runs every experiment and
    prints what it says. `tools/check-file` only takes files inside a problem folder; for a
    scratch copy elsewhere run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1
    <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (lockers, not tables).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` and `for` loops with invariants,
sequences and slices, lemmas), and M158 (append lemmas, prefix steps, nested loops).
*/
module H095Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A corridor list is a seq<int> of locker numbers. Odd(s) is the odd-numbered lockers of s, in
  // order: like the exercise's Matches and Join it is defined from the FRONT (the first element,
  // then the rest s[1..]). Upward(s): every number is <= every later one (all pairs), like
  // SortedByKey. Pick(s, ws) is the lockers of s at the positions listed in ws, in ws order; like
  // Glue it is defined from the BACK, and a position out of range contributes nothing, so Pick
  // needs no requires. All three are ghost: code cannot call them.
  ghost function Odd(s: seq<int>): seq<int> {
    if |s| == 0 then [] else (if s[0] % 2 == 1 then [s[0]] else []) + Odd(s[1..])
  }

  ghost predicate Upward(s: seq<int>) {
    forall p, q :: 0 <= p < q < |s| ==> s[p] <= s[q]
  }

  ghost function Pick(s: seq<int>, ws: seq<int>): seq<int> {
    if |ws| == 0 then []
    else Pick(s, ws[..|ws| - 1]) + (if 0 <= ws[|ws| - 1] < |s| then [s[ws[|ws| - 1]]] else [])
  }

  // ==== Part R ===============================================================================

  // R1 · `assert s + t == t;` and `assert (s + t)[1..] == s[1..] + t;` change the CONTEXT. A
  // front-recursive function over a concatenation is a lemma by induction on s. Dafny supplies
  // the induction (the lemma at s[1..]), but in each case the term it unfolds is not the term the
  // hypothesis or the goal speaks of. When s is empty, Odd(s + t) is not Odd(t) to the verifier
  // until it compares s + t with t element by element. Otherwise unfolding gives (s + t)[1..],
  // while the hypothesis speaks of s[1..] + t. One extensionality assert per case.
  lemma R1_OddConcat(s: seq<int>, t: seq<int>)
    ensures Odd(s + t) == Odd(s) + Odd(t)
  {
    if |s| == 0 {
      assert s + t == t;                                    // ◀ R1
    } else {
      // ? assert (s + t)[0] == s[0];
      assert (s + t)[1..] == s[1..] + t;                    // ◀ R1
    }
  }

  // R2 · `{:induction false}` with the recursive call `R2_NoOdd(s[1..]);` changes the CONTEXT.
  // Without the attribute Dafny proves this lemma with an empty body, by its own induction. With
  // it, the induction hypothesis is known only where you call the lemma on a smaller argument:
  // the call adds Odd(s[1..]) == [], and unfolding Odd(s) once does the rest. The call must come
  // after |s| > 0 is known, or s[1..] is not a valid slice.
  lemma {:induction false} R2_NoOdd(s: seq<int>)
    requires forall q :: 0 <= q < |s| ==> s[q] % 2 == 0
    ensures Odd(s) == []
  {
    if |s| > 0 {
      // ? assert Odd(s[1..]) == [];
      R2_NoOdd(s[1..]);                                     // ◀ R2
    }
  }

  // R3 · `assert s == s[..lo] + s[lo..hi] + s[hi..];` changes the CONTEXT. To use R1 on three
  // slices, Odd(s) must first be Odd of a concatenation: the assert makes the verifier compare the
  // two sequences, and afterwards Odd(s) and Odd(s[..lo] + s[lo..hi] + s[hi..]) are the same term.
  // Then R1 twice: once at the outer + (the first two parts against the third), once inside.
  // The lemma does not recurse, yet it carries {:induction false}: with Dafny's own induction on,
  // a missing step here makes the solver run out of resource instead of naming the ensures.
  lemma {:induction false} R3_Split(s: seq<int>, lo: int, hi: int)
    requires 0 <= lo <= hi <= |s|
    ensures Odd(s) == Odd(s[..lo]) + Odd(s[lo..hi]) + Odd(s[hi..])
  {
    assert s == s[..lo] + s[lo..hi] + s[hi..];              // ◀ R3
    R1_OddConcat(s[..lo] + s[lo..hi], s[hi..]);             // ◀ R3
    R1_OddConcat(s[..lo], s[lo..hi]);                       // ◀ R3
  }

  // R4 · `decreases |a| - i, |b| - j` changes the GOAL LIST. Dafny guesses a loop's measure from
  // its guard: `while i < |a|` gives |a| - i. A two-cursor walk has passes that move only j, and
  // there |a| - i stays the same, so the guessed measure fails. With the pair, every pass must
  // lower it lexicographically: i goes up (j may do anything), or i stays and j goes up. The
  // component that goes down must be >= 0 before the pass, which the guards give.
  method R4_walk(a: seq<int>, b: seq<int>) returns (n: nat)
  {
    n := 0;
    var i, j := 0, 0;
    while i < |a|
      decreases |a| - i, |b| - j                            // ◀ R4
    {
      if j < |b| && b[j] < a[i] {
        j := j + 1;
      } else {
        i := i + 1;
        n := n + 1;
      }
    }
  }

  // R5 · `while e < |s| && s[e] == k` with its two invariants changes the GOAL LIST. The guard is
  // read left to right, so s[e] is read only when e < |s|. After the loop the verifier knows the
  // invariants and the NEGATED guard, e == |s| || s[e] != k, which is the "cannot be extended"
  // half of a key group with no step. The bound e <= |s| must be an invariant: it is never
  // inferred from the guard. The forall invariant carries "every number I skipped is k".
  method R5_skipEqual(s: seq<int>, lo: int, k: int) returns (e: int)
    requires 0 <= lo <= |s|
    ensures lo <= e <= |s|
    ensures forall p :: lo <= p < e ==> s[p] == k
    ensures e == |s| || s[e] != k
  {
    e := lo;
    while e < |s| && s[e] == k
      invariant lo <= e <= |s|                              // ◀ R5
      invariant forall p :: lo <= p < e ==> s[p] == k       // ◀ R5
    {
      e := e + 1;
    }
    // ? assert e == |s| || s[e] != k;
  }

  // R6 · `assert F by { … }` changes the CONTEXT only by F. The lemma calls and asserts inside the
  // block are used to prove F, and then forgotten: after the block only F is known. In a small
  // proof that is just tidiness. In a loop body whose context already holds many quantified
  // invariants it is what keeps the proof small: every fact a lemma adds is one more thing the
  // solver may combine with all the others. ({:induction false} as in R3: no recursion here.)
  lemma {:induction false} R6_scoped(s: seq<int>, lo: int, hi: int)
    requires 0 <= lo <= hi <= |s|
    requires forall q :: 0 <= q < |s| && !(lo <= q < hi) ==> s[q] % 2 == 0
    ensures Odd(s) == Odd(s[lo..hi])
  {
    assert Odd(s) == Odd(s[lo..hi]) by {
      R3_Split(s, lo, hi);                                  // ◀ R6
      R2_NoOdd(s[..lo]);                                    // ◀ R6
      R2_NoOdd(s[hi..]);                                    // ◀ R6
    }
    // ? assert Odd(s[..lo]) == [];
  }

  // R7 · `assert Odd([s[i]]) == (if s[i] % 2 == 1 then [s[i]] else []);` changes the CONTEXT.
  // After an R6 block whose fact ends in a one-element application, Odd([s[i]]), the verifier
  // does not by itself work out that term's value: that takes two unfoldings, with [s[i]][1..]
  // seen to be [] in between. The same steps written as plain statements (no by-block) happen to
  // supply it; inside the block it is used and then forgotten. State the value once, AFTER the
  // block. The probe, before the step, asks for the invariant's next value: not known yet.
  method R7_oddCopy(s: seq<int>) returns (out: seq<int>)
    ensures out == Odd(s)
  {
    out := [];
    for i := 0 to |s|
      invariant out == Odd(s[..i])
    {
      assert Odd(s[..i + 1]) == Odd(s[..i]) + Odd([s[i]]) by {
        R1_OddConcat(s[..i], [s[i]]);
        assert s[..i + 1] == s[..i] + [s[i]];
      }
      // ? assert Odd(s[..i + 1]) == out + (if s[i] % 2 == 1 then [s[i]] else []);
      assert Odd([s[i]]) == (if s[i] % 2 == 1 then [s[i]] else []);   // ◀ R7
      if s[i] % 2 == 1 {
        out := out + [s[i]];
      }
    }
    assert s[..|s|] == s;
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R5's bound + a frontier invariant: a sorted semi-join. For each locker of a (in
  // order), say whether the same number occurs in b, walking both sorted lists once.
  //   the frontier: while a[i] exists, every number of b before j is below it. It survives
  //   moving j (the branch test) and moving i (a is Upward), and it is what proves a "no";
  //   the answers so far: one per locker of a already passed;
  //   the measure: one component per cursor (R4).
  method W1_semijoin(a: seq<int>, b: seq<int>) returns (hits: seq<bool>)
    requires Upward(a) && Upward(b)
    ensures |hits| == |a|
    ensures forall p :: 0 <= p < |a| ==> (hits[p] <==> a[p] in b)
  {
    hits := [];
    var i, j := 0, 0;
    while i < |a|
      invariant 0 <= i <= |a| && 0 <= j <= |b|
      invariant |hits| == i
      invariant forall p :: 0 <= p < i ==> (hits[p] <==> a[p] in b)     // ◀ W1
      invariant i < |a| ==> forall q :: 0 <= q < j ==> b[q] < a[i]      // ◀ W1
      decreases |a| - i, |b| - j                                         // ◀ W1
    {
      if j < |b| && b[j] < a[i] {
        j := j + 1;
      } else {
        // ? assert a[i] !in b[..j];
        hits := hits + [j < |b| && b[j] == a[i]];
        i := i + 1;
      }
    }
  }

  // W2 · R1 + R6 + a ghost out-parameter: copy the odd lockers of s, and return, as a ghost
  // witness, the positions they came from. The ensures describe out twice: through the witness
  // (out == Pick(s, ws), with every position valid and odd) and directly (out == Odd(s)). Each
  // description is its own invariant. Pick is defined from the back, so appending to ws needs no
  // step (the probe); Odd is defined from the front, so the prefix needs R1 and M158's prefix
  // step, inside one assert … by (R6). Odd([s[i]]) needs no R7 step here only because the
  // validity invariant also speaks of s[…] % 2: delete it and its ensures, and R7's error appears.
  method W2_oddWithWitness(s: seq<int>) returns (out: seq<int>, ghost ws: seq<int>)
    ensures forall t :: 0 <= t < |ws| ==> 0 <= ws[t] < |s| && s[ws[t]] % 2 == 1
    ensures out == Pick(s, ws)
    ensures out == Odd(s)
  {
    out, ws := [], [];
    for i := 0 to |s|
      invariant forall t :: 0 <= t < |ws| ==> 0 <= ws[t] < |s| && s[ws[t]] % 2 == 1   // ◀ W2
      invariant out == Pick(s, ws)                                                     // ◀ W2
      invariant out == Odd(s[..i])                                                     // ◀ W2
    {
      assert Odd(s[..i + 1]) == Odd(s[..i]) + Odd([s[i]]) by {
        R1_OddConcat(s[..i], [s[i]]);                                                  // ◀ W2
        assert s[..i + 1] == s[..i] + [s[i]];                                          // ◀ W2
      }
      if s[i] % 2 == 1 {
        // ? assert Pick(s, ws + [i]) == Pick(s, ws) + [s[i]];
        out, ws := out + [s[i]], ws + [i];
      }
    }
    assert s[..|s|] == s;                                                              // ◀ W2
  }
}
