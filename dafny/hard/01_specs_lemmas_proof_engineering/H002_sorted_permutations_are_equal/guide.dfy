/* Guide for H002 (A sort spec pins down its output).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/01_specs_lemmas_proof_engineering/H002_sorted_permutations_are_equal/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H002` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sorting, no keys, no items).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `if`, lemma calls, sequences, slices `s[i..]`,
`multiset(s)`, sequence extensionality `assert s == t;`).
*/
module H002Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Total(s)     the sum of s, peeling off the FIRST element.
  // Below(s, k)  the elements of s that are < k, in their order in s (a filter); it also peels off
  //              the first element: Below(s, k) is "s[0] or nothing" + Below(s[1..], k).
  function Total(s: seq<int>): int { if |s| == 0 then 0 else s[0] + Total(s[1..]) }

  function Below(s: seq<int>, k: int): seq<int>
  {
    if |s| == 0 then [] else (if s[0] < k then [s[0]] else []) + Below(s[1..], k)
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call on BOTH tails, `L(xs[1..], ys[1..]);`, changes the CONTEXT: L's
  // ensures at the two tails become known (the induction hypothesis), once its requires hold at the
  // tails. With `{:induction false}` Dafny adds no hypothesis of its own: the call is the induction.
  // The verifier unfolds Total(xs) and Total(ys) one level by itself; the tails are what it lacks.
  lemma {:induction false} R1_TotalLe(xs: seq<int>, ys: seq<int>)
    requires |xs| == |ys|
    requires forall i :: 0 <= i < |xs| ==> xs[i] <= ys[i]
    ensures Total(xs) <= Total(ys)
  {
    if |xs| > 0 {
      // ? assert Total(xs[1..]) <= Total(ys[1..]);
      R1_TotalLe(xs[1..], ys[1..]);   // ◀ R1
      // ? assert Total(ys[1..]) >= Total(xs[1..]);
    }
  }

  // R2 · `assert x in multiset(t);` changes the CONTEXT: it carries the membership of x across an
  // equation multiset(s) == multiset(t). The verifier knows s[i] is in s, but it does not by itself
  // ask whether s[i] is in t. Asserting it at the multiset makes it connect the two; afterwards
  // `s[i] in t` is known, so a fact about every element of t applies to s[i].
  lemma R2_Bound(s: seq<int>, t: seq<int>, i: int)
    requires multiset(s) == multiset(t) && 0 <= i < |s|
    requires forall j :: 0 <= j < |t| ==> t[j] < 100
    ensures s[i] < 100
  {
    // ? assert s[i] in t;
    assert s[i] in multiset(t);   // ◀ R2
    // ? assert s[i] in t && s[i] < 100;
  }

  // R3 · a multiset fact in a lemma OF ITS OWN, proved by one extensionality step, changes the
  // CONTEXT of every caller: here "dropping the last element removes one copy of it", written as a
  // difference of multisets. The step makes the verifier see s as front + [last], so multiset(s)
  // splits into multiset(front) + multiset{last}.
  lemma R3_DropLast(s: seq<int>)
    requires |s| > 0
    ensures multiset(s[..|s| - 1]) == multiset(s) - multiset{s[|s| - 1]}
  {
    assert s == s[..|s| - 1] + [s[|s| - 1]];   // ◀ R3
  }

  // R4 · a forall statement, `forall k ensures P(k) { … }`, changes the CONTEXT: inside, k is an
  // arbitrary value and the body proves P(k) for it (here by a lemma call at k); afterwards
  // `forall k :: P(k)` is known. That is how to supply a `requires forall k :: …` or prove an
  // `ensures forall k :: …`. R4_Len is a plain induction (R1's kind, on one sequence). R4_LenAll
  // carries `{:induction false}` too: otherwise Dafny's automatic induction on s proves it alone.
  lemma {:induction false} R4_Len(s: seq<int>, k: int)
    ensures |Below(s, k)| <= |s|
  {
    if |s| > 0 { R4_Len(s[1..], k); }
  }

  lemma {:induction false} R4_LenAll(s: seq<int>)
    ensures forall k :: |Below(s, k)| <= |s|
  {
    // ? assert |Below(s, 7)| <= |s|;
    forall k ensures |Below(s, k)| <= |s| {
      R4_Len(s, k);   // ◀ R4
    }
    // ? assert |Below(s, -3)| <= |s|;
  }

  // R5 · `assert (p + t)[|p|..] == t;` changes the CONTEXT: equal sequences with the same front p
  // have equal rests. The verifier does not cancel p by itself; slicing p off one side, by
  // extensionality, names the rest, and then p + t == p + u gives t == u.
  lemma R5_Cancel(p: seq<int>, t: seq<int>, u: seq<int>)
    requires p + t == p + u
    ensures t == u
  {
    // ? assert t == u;
    assert (p + t)[|p|..] == t;   // ◀ R5
  }

  // R6 · an assert that MENTIONS a term changes the CONTEXT: the verifier uses a `forall`
  // hypothesis, and unfolds a function, only at terms that appear in the proof. The requires says
  // Below(xs, k) == Below(ys, k) for every k, but the goal xs[0] == ys[0] mentions no Below at all.
  // Asserting what Below(xs, 100)[0] is picks k = 100 (both heads are < 100, so both filters start
  // with their head): the verifier unfolds Below(xs, 100) one level and indexes it, and the
  // requires at 100 carries that over to Below(ys, 100).
  lemma R6_SameHead(xs: seq<int>, ys: seq<int>)
    requires |xs| > 0 && |ys| > 0 && xs[0] < 100 && ys[0] < 100
    requires forall k :: Below(xs, k) == Below(ys, k)
    ensures xs[0] == ys[0]
  {
    // ? assert xs[0] == ys[0];
    assert Below(xs, 100)[0] == xs[0];   // ◀ R6
  }

  // ==== Part W ===============================================================================

  // W1 · R3 twice: two sequences with the same multiset and the same LAST element have fronts with
  // the same multiset. Call the difference lemma at both; the verifier then cancels the common
  // element itself (X - {x} == Y - {x} from X == Y). Writing the split inline instead (the probe:
  // both splits, then the goal) is not enough: the verifier accepts the splits but does not
  // derive the fronts' equation from them.
  lemma W1_Fronts(s: seq<int>, t: seq<int>)
    requires multiset(s) == multiset(t) && |s| > 0 && |t| > 0 && s[|s| - 1] == t[|t| - 1]
    ensures multiset(s[..|s| - 1]) == multiset(t[..|t| - 1])
  {
    // ? assert s == s[..|s| - 1] + [s[|s| - 1]] && t == t[..|t| - 1] + [t[|t| - 1]] && multiset(s[..|s| - 1]) == multiset(t[..|t| - 1]);
    R3_DropLast(s);   // ◀ W1
    R3_DropLast(t);   // ◀ W1
  }

  // W2 · R4 + R5: two sequences with the same first element and the same Below(·, k) for EVERY k
  // have tails with the same Below(·, k) for every k. A forall statement over k (R4); in its body,
  // Below(xs, k) is "xs[0] or nothing" + Below(xs[1..], k), so slicing off that front (n elements)
  // names the tail's filter (R5). The ys side follows from the requires at k. `{:induction false}`
  // keeps Dafny's automatic induction out of the way, so the experiment shows the forall error.
  lemma {:induction false} W2_Tails(xs: seq<int>, ys: seq<int>)
    requires |xs| > 0 && |ys| > 0 && xs[0] == ys[0]
    requires forall k :: Below(xs, k) == Below(ys, k)
    ensures forall k :: Below(xs[1..], k) == Below(ys[1..], k)
  {
    forall k ensures Below(xs[1..], k) == Below(ys[1..], k) {
      var n := if xs[0] < k then 1 else 0;
      assert Below(xs, k)[n..] == Below(xs[1..], k);   // ◀ W2
    }
  }
}
