// H011 | External merge sort over runs | 45-90 min | seq<seq<int>> runs, ghost Flatten, append lemma by induction, chunking with slices, loop stepping by 2, shrinking outer loop, sorted + multiset, explicit triggers, milestones
// GOAL
//   External merge sort with a memory of M elements, modeled on sequences. The disk holds RUNS,
//   rs: seq<seq<int>>; Flatten(rs) is their contents read in order (rs[0], then rs[1], …). It
//   is a ghost function: specs, invariants and lemmas may use it, code may not. Sorted(s) says
//   s[p] <= s[q] for every pair of positions p < q; AllSorted(rs) says every run is Sorted;
//   multiset(x) is the elements of x with their counts. Values are unbounded int.
//   CutRuns(s, M): cut s into runs with Flatten(rs) == s, each a full memory load of exactly M
//     elements except the last, which has 1 to M. (Sorting a run in memory is out of scope.)
//   MergePass(rs): one pass over sorted runs: out[k] is rs[2k] merged with rs[2k + 1] (sorted,
//     with the elements of both), and an odd last run is copied as it is. So there are
//     (|rs| + 1) / 2 sorted runs, and Flatten(out) has the elements of Flatten(rs).
//   ExternalMerge(rs): pass after pass until one sorted sequence with the same elements is left.
//   {:trigger T} on a forall (E051, M010) makes the verifier use the fact only where a term T
//   occurs: AllSorted at Sorted(…) terms, MergePass's pair clause at out[…] terms. Copy the
//   out[k] trigger into your invariant: without it MergePass runs out of resource.
//   Merge, a milestone, has M028's contract. The time assumes you paste your proved M028 (or
//   H010) Merge; proving it here adds a medium problem.
//
// GUIDE
//   Entries R1–R6 and W1–W3, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method below has a SKELETON: the order in which those entries are used. The three
//   MILESTONEs at the end (FlattenAppend, FlattenPair, Merge) are holes too; the SKELETONs say
//   where each one is used.

/* SKELETON · CutRuns
  W1 mirrored: W1 cuts from the right end and reads its rows with Glue; here cut from the LEFT
  (so the short run is the last one) and read the runs with Flatten.
  1. rs := [] and i := 0, where s[i..] is the part not cut yet. Loop while more than M
     elements remain, while i + M < |s|: then s[i..i + M] is in range and something remains
     after it. Each pass appends the run s[i..i + M] to rs and sets i := i + M.             R3
  2. Three invariants, in this order (the second slices s[..i], so the range comes FIRST):
       i stays in range:               0 <= i <= …                                          R3
       the runs spell the cut part:    Flatten(rs) == …   (sequence equality, not multiset)  W1
       every run so far is full:       forall k :: 0 <= k < |rs| ==> …                      R3
  3. In the body, BEFORE rs := rs + [run];, the call FlattenAppend(rs, [run]); with the same
     run. It gives Flatten(rs + [run]) == Flatten(rs) + Flatten([run]), and Flatten([run])
     unfolds to run by itself.                                                               R2
  4. After the loop, the negated guard and the range give 0 <= |s| - i <= M. If i < |s|,
     append the short run s[i..] the same way (FlattenAppend first); if i == |s| nothing is
     left. The "full" invariant gives both length ensures.                                  R3, W1
  5. The milestone FlattenAppend (after ExternalMerge's body): induction on xs. It carries
     {:induction false}, so the recursive call is yours to write, as in R1. Case |xs| == 0:
     one extensionality step for xs + ys. Otherwise: the step for (xs + ys)[1..], then the
     recursive call on xs[1..].                                                              R1
  Checkpoints. Without the FlattenAppend call in the loop: one error, "this invariant could not
  be proved to be maintained by the loop", on Flatten(rs) == s[..i]. Without the call after the
  loop: "a postcondition could not be proved on this return path", on ensures Flatten(rs) == s.
  Without the "full" invariant: that postcondition error on each of the two length ensures. The
  range invariant placed after the Flatten one: "upper bound below lower bound or above length
  of sequence", on s[..i]. The guard while i < |s|: the same message, on s[i..i + M] in the
  body. In FlattenAppend without the recursive call: "a postcondition could not be proved on
  this return path", pointing at the else branch.
*/

// BEGIN SPEC
predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }

ghost function Flatten(rs: seq<seq<int>>): seq<int>
{
  if |rs| == 0 then [] else rs[0] + Flatten(rs[1..])
}

predicate AllSorted(rs: seq<seq<int>>) { forall i {:trigger Sorted(rs[i])} :: 0 <= i < |rs| ==> Sorted(rs[i]) }

method CutRuns(s: seq<int>, M: nat) returns (rs: seq<seq<int>>)
  requires M >= 1
  ensures Flatten(rs) == s
  ensures forall i :: 0 <= i < |rs| ==> 1 <= |rs[i]| <= M
  ensures forall i :: 0 <= i < |rs| - 1 ==> |rs[i]| == M
// END SPEC
{
  rs := [];
  var i := 0;
  while i + M < |s|  // WHY: not i < |s|: s[i..i + M] must be in range, and the short run waits
    invariant 0 <= i <= |s|  // WHY: first, so the next invariant may slice s[..i]
    invariant Flatten(rs) == s[..i]
    invariant forall k :: 0 <= k < |rs| ==> |rs[k]| == M
  {
    FlattenAppend(rs, [s[i..i + M]]);  // WHY: Flatten does not unfold at the END of rs by itself
    rs := rs + [s[i..i + M]];
    i := i + M;
  }
  if i < |s| {
    FlattenAppend(rs, [s[i..]]);
    rs := rs + [s[i..]];
  }
}

/* SKELETON · MergePass
  W2 with Merge in place of gluing a pair, and multisets in place of ==.
  1. out := [] and i := 0. Loop while a PAIR is left, while i + 1 < |rs|: merge with
     var m := Merge(rs[i], rs[i + 1]);, append m to out, and set i := i + 2.                 R4
  2. Six invariants, in this order (the pair one reads out[k] and rs[2 * k + 1], so the range
     and the count come BEFORE it; the last slices rs[..i], so the range comes FIRST):
       i stays in range:                  0 <= i <= …                                       R4
       i is even:                         i % 2 == 0                                        R4
       one out-run per two runs used:     |out| == …                                        R4
       every out-run is sorted:           AllSorted(out)   (no step: Merge's ensures gives
                                                            Sorted(m))
       each out-run is its pair:          forall k {:trigger out[k]} :: 0 <= k < |out| ==> …
                                          (the pair ensures, with |out| for |rs| / 2; keep
                                          the trigger)                                       W2
       the out-runs hold the runs used:   multiset(Flatten(out)) == multiset(Flatten(…))    W2
  3. In the body, after the Merge call and before appending m: three steps for the used part
     growing by two runs, then one for out growing by one run:
       assert rs[..i + 2] == rs[..i] + [rs[i], rs[i + 1]];                                  R5
       FlattenAppend(rs[..i], [rs[i], rs[i + 1]]);  FlattenPair(rs[i], rs[i + 1]);          R5
       FlattenAppend(out, [m]);                                                             R2
  4. The step arithmetic after the loop: i is even, i <= |rs| and i + 1 >= |rs|, so i == |rs|
     (|rs| even) or i + 1 == |rs| (|rs| odd: one run left). If i < |rs|, copy rs[i] as the
     last out-run with the one-run version of step 3 (assert rs[..i + 1] == rs[..i] + [rs[i]];
     and two FlattenAppend calls), then i := i + 1. In both cases |out| == (|rs| + 1) / 2 now;
     the verifier does that division by 2 itself. The odd-run ensures needs no step: the last
     out-run is rs[|rs| - 1]. Nor does the pair ensures: the copy leaves out[k] for k < |rs| / 2
     as it was.                                                                              R4, W2
  5. Last: assert rs[..i] == rs; (i == |rs| now) turns the multiset invariant into the
     ensures.                                                                                W2
  6. The milestones after FlattenAppend: FlattenPair needs one stepping-stone assert about the
     one-run literal [y], as in R5. Merge has M028's contract: paste your M028 (or H010) Merge.  R5
  Checkpoints. Without i % 2 == 0: "a postcondition could not be proved on this return path",
  on ensures |out| == (|rs| + 1) / 2 and on the pair ensures, and "this invariant could not be
  proved to be maintained by the loop", on the pair invariant. The pair invariant placed before
  the range and the count: "index out of range", twice, on its multiset(out[k]) == … line.
  Without the pair invariant: the postcondition error on the pair ensures. Without its
  {:trigger out[k]}: "Verification out of resource (MergePass)", on the method, not on a line.
  The range invariant placed last: those two index errors, and "upper bound below lower bound or
  above length of sequence", on rs[..i]. Without the assert of step 3: "this invariant could not
  be proved to be maintained by the loop", on the multiset invariant. Without
  FlattenAppend(rs[..i], [rs[i], rs[i + 1]]), FlattenPair(rs[i], rs[i + 1]) or
  FlattenAppend(out, [m]): "Verification out of resource (MergePass)". Without any one of the
  three proof lines inside step 4's if (the assert and the two FlattenAppend calls), or without
  step 5: the postcondition error on ensures multiset(Flatten(out)) == multiset(Flatten(rs)).
  Without out := out + [rs[i]]; there: the postcondition error on ensures |out| == (|rs| + 1) / 2.
  Without i := i + 1; there, or without the whole if: "assertion might not hold", on
  assert rs[..i] == rs;.
*/

// BEGIN SPEC
method MergePass(rs: seq<seq<int>>) returns (out: seq<seq<int>>)
  requires AllSorted(rs)
  ensures AllSorted(out)
  ensures |out| == (|rs| + 1) / 2
  ensures forall k {:trigger out[k]} :: 0 <= k < |rs| / 2 ==>
            multiset(out[k]) == multiset(rs[2 * k]) + multiset(rs[2 * k + 1])
  ensures |rs| % 2 == 1 ==> out[|out| - 1] == rs[|rs| - 1]
  ensures multiset(Flatten(out)) == multiset(Flatten(rs))
// END SPEC
{
  out := [];
  var i := 0;
  while i + 1 < |rs|
    invariant 0 <= i <= |rs|  // WHY: first: the pair invariant reads rs[2 * k + 1], the last slices rs[..i]
    invariant i % 2 == 0  // WHY: without it an odd i == |rs| would break the count after the loop
    invariant |out| == i / 2
    invariant AllSorted(out)
    // WHY: the pair ensures with |out| for |rs| / 2; the trigger as in the ensures, or out of resource
    invariant forall k {:trigger out[k]} :: 0 <= k < |out| ==>
                multiset(out[k]) == multiset(rs[2 * k]) + multiset(rs[2 * k + 1])
    invariant multiset(Flatten(out)) == multiset(Flatten(rs[..i]))
  {
    var m := Merge(rs[i], rs[i + 1]);
    // WHY: these three name rs[..i + 2] as rs[..i] plus two runs, so Flatten splits without
    // a search; without either lemma call the method runs out of resource
    assert rs[..i + 2] == rs[..i] + [rs[i], rs[i + 1]];
    FlattenAppend(rs[..i], [rs[i], rs[i + 1]]);
    FlattenPair(rs[i], rs[i + 1]);
    FlattenAppend(out, [m]);
    out := out + [m];
    i := i + 2;
  }
  if i < |rs| {  // WHY: |rs| is odd: one run is left, and it is copied as it is
    assert rs[..i + 1] == rs[..i] + [rs[i]];
    FlattenAppend(rs[..i], [rs[i]]);
    FlattenAppend(out, [rs[i]]);
    out := out + [rs[i]];
    i := i + 1;
  }
  assert rs[..i] == rs;  // WHY: i == |rs| here; rs[..|rs|] and rs are different terms to the verifier
}

/* SKELETON · ExternalMerge
  W3 with AllSorted and multisets carried along.
  1. No runs: return [] (it is sorted, and Flatten([]) is []).                              R6
  2. var cur := rs; then while |cur| > 1 { cur := MergePass(cur); }. No decreases needed:
     Dafny guesses the measure |cur| - 1 from the guard, and MergePass's |out| ==
     (|cur| + 1) / 2 is smaller than |cur| when |cur| > 1.                                  R6
  3. Three invariants, in any order (none reads what another bounds):
       at least one run:              |cur| >= 1   (r := cur[0] reads cur[0] after the loop) R6
       every run sorted:              AllSorted(cur)   (MergePass's requires)               W3
       same elements as the input:    multiset(Flatten(cur)) == multiset(Flatten(…))        W3
  4. After the loop |cur| == 1: r := cur[0]. Flatten(cur) unfolds to cur[0] by itself.      W3
  Checkpoints. Without step 1: "this loop invariant could not be proved on entry", on
  |cur| >= 1. Without |cur| >= 1: "index out of range", on cur[0]. Without AllSorted(cur): "a
  precondition for this call could not be proved", at MergePass(cur), and "a postcondition
  could not be proved on this return path", on ensures Sorted(r). Without the multiset
  invariant: that postcondition error on ensures multiset(r) == multiset(Flatten(rs)).
*/

// BEGIN SPEC
method ExternalMerge(rs: seq<seq<int>>) returns (r: seq<int>)
  requires AllSorted(rs)
  ensures Sorted(r)
  ensures multiset(r) == multiset(Flatten(rs))
// END SPEC
{
  if |rs| == 0 { return []; }  // WHY: the loop needs |cur| >= 1 on entry
  var cur := rs;
  while |cur| > 1  // WHY: no decreases: Dafny guesses |cur| - 1, and MergePass shrinks cur
    invariant |cur| >= 1
    invariant AllSorted(cur)
    invariant multiset(Flatten(cur)) == multiset(Flatten(rs))
  {
    cur := MergePass(cur);
  }
  r := cur[0];
}

// MILESTONE (optional: change or delete)
// Flatten distributes over +. {:induction false}: without it Dafny inducts on xs by itself.
lemma {:induction false} FlattenAppend(xs: seq<seq<int>>, ys: seq<seq<int>>)
  ensures Flatten(xs + ys) == Flatten(xs) + Flatten(ys)
{
  if |xs| == 0 {
    assert xs + ys == ys;
  } else {
    assert (xs + ys)[1..] == xs[1..] + ys;  // WHY: lets Flatten(xs + ys) unfold to xs[0] + Flatten(xs[1..] + ys)
    FlattenAppend(xs[1..], ys);  // WHY: the induction hypothesis, on the shorter xs[1..]
  }
}

// MILESTONE (optional: change or delete)
lemma FlattenPair(x: seq<int>, y: seq<int>)
  ensures Flatten([x, y]) == x + y
{
  assert Flatten([y]) == y;  // WHY: a stepping stone: Flatten unfolds only about two levels by itself
}

// MILESTONE (optional: change or delete)
method Merge(a: seq<int>, b: seq<int>) returns (c: seq<int>)
  requires Sorted(a) && Sorted(b)
  ensures Sorted(c)
  ensures multiset(c) == multiset(a) + multiset(b)
{
  var i, j := 0, 0;
  c := [];
  while i < |a| || j < |b|
    invariant 0 <= i <= |a| && 0 <= j <= |b|
    invariant Sorted(c)
    invariant multiset(c) == multiset(a[..i]) + multiset(b[..j])
    invariant forall k :: 0 <= k < |c| && i < |a| ==> c[k] <= a[i]
    invariant forall k :: 0 <= k < |c| && j < |b| ==> c[k] <= b[j]
    decreases |a| - i + |b| - j  // WHY: a guard with two counters gets no guessed measure
  {
    if j == |b| || (i < |a| && a[i] <= b[j]) {
      assert a[..i + 1] == a[..i] + [a[i]];
      c := c + [a[i]];
      i := i + 1;
    } else {
      assert b[..j + 1] == b[..j] + [b[j]];
      c := c + [b[j]];
      j := j + 1;
    }
  }
  assert a[..|a|] == a && b[..|b|] == b;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three loops, one per method, and each is a guide W entry on the exercise's objects:
    CutRuns is W1 mirrored (cut from the left), MergePass is W2 with Merge, ExternalMerge is W3.
    Most of the proof is keeping Flatten facts true while runs are appended (R1, R2).
H2. CutRuns: guard i + M < |s|, the short run after the loop (R3), and the invariant
    Flatten(rs) == s[..i] kept by FlattenAppend(rs, [run]) before each append (R2). MergePass:
    step 2, invariants "i even" and "|out| is half of i" (R4), the pair ensures as an invariant
    over |out| with its trigger, the multiset invariant over rs[..i], the three R5 lines plus
    FlattenAppend(out, [m]) in the body, the odd run after the loop. ExternalMerge: the empty case, |cur| >= 1, AllSorted(cur) and the multiset (R6, W3).
H3. CutRuns:  invariant 0 <= i <= |s|  invariant Flatten(rs) == s[..i]
              invariant forall k :: 0 <= k < |rs| ==> |rs[k]| == M
    MergePass: invariant 0 <= i <= |rs|  invariant i % 2 == 0  invariant |out| == i / 2
              invariant AllSorted(out)
              invariant forall k {:trigger out[k]} :: 0 <= k < |out| ==>
                          multiset(out[k]) == multiset(rs[2 * k]) + multiset(rs[2 * k + 1])
              invariant multiset(Flatten(out)) == multiset(Flatten(rs[..i]))
      body:   var m := Merge(rs[i], rs[i + 1]);  assert rs[..i + 2] == rs[..i] + [rs[i], rs[i + 1]];
              FlattenAppend(rs[..i], [rs[i], rs[i + 1]]);  FlattenPair(rs[i], rs[i + 1]);
              FlattenAppend(out, [m]);  out := out + [m];  i := i + 2;
    ExternalMerge: invariant |cur| >= 1  invariant AllSorted(cur)
              invariant multiset(Flatten(cur)) == multiset(Flatten(rs))
    FlattenAppend: if |xs| == 0 { assert xs + ys == ys; }
              else { assert (xs + ys)[1..] == xs[1..] + ys;  FlattenAppend(xs[1..], ys); }
    FlattenPair: assert Flatten([y]) == y;
*/
