// M003 | Lemma for every element | 10-15 min | forall statement, pair quantifier, induction
// GOAL
//   Prove Pow2 monotone, then lift it pointwise: mapping Pow2 over a sorted seq keeps it sorted.
//   Pow2Mono is marked {:induction false}, so Dafny does not find the induction by itself: you
//   write it, as a recursive call.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Pow2Mono
  1. Case m == n: nothing to do (Pow2(m) <= Pow2(m)). Case m < n: one recursive call of
     Pow2Mono on a pair whose distance is one less; it gives the induction hypothesis.    R1
  2. Put the call under `if m < n`: that is what makes its requires (first <= second) hold.
     Shrink the side that Dafny's default termination measure accepts: for a lemma it is the
     parameters in order (m, then n). R2 shows the other side, which needs a decreases line.
     Dafny unfolds Pow2 one level by itself to finish the step.                           R2
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" (the
  {:induction false} attribute stops Dafny from inducting for you). The call at (m, n - 1)
  without the `if m < n`: "a precondition for this call could not be proved" (requires m <= n)
  and "value does not satisfy the subset constraints of 'nat'" (n - 1 when n == 0). A call at
  (m + 1, n) instead: "cannot prove termination; try supplying a decreases clause".
*/

// BEGIN SPEC
function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

function MapPow2(s: seq<nat>): seq<nat>
  ensures |MapPow2(s)| == |s|
  ensures forall i :: 0 <= i < |s| ==> MapPow2(s)[i] == Pow2(s[i])
{
  seq(|s|, i requires 0 <= i < |s| => Pow2(s[i]))
}

lemma {:induction false} Pow2Mono(m: nat, n: nat)
  requires m <= n
  ensures Pow2(m) <= Pow2(n)
// END SPEC
{
  if m < n { Pow2Mono(m, n - 1); }
}

/* SKELETON · SortedMap
  1. One forall statement over all pairs, with the same range as the ensures:
       forall i, j | 0 <= i < j < |s| ensures … { … }                                     R3, R4
     Its ensures can be the postcondition's body as written: MapPow2's own ensures tells the
     verifier MapPow2(s)[i] == Pow2(s[i]).
  2. In the body: one call of Pow2Mono at the pair's two elements. Its requires holds because
     the requires of SortedMap is known at (i, j) inside the body.                        R4
  Checkpoints. Empty body: "a postcondition could not be proved on this return path". The forall
  statement with an empty body: "possible violation of postcondition of forall statement".
*/

// BEGIN SPEC
lemma SortedMap(s: seq<nat>)
  requires forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j]
  ensures forall i, j :: 0 <= i < j < |s| ==> MapPow2(s)[i] <= MapPow2(s)[j]
// END SPEC
{
  forall i, j | 0 <= i < j < |s| ensures MapPow2(s)[i] <= MapPow2(s)[j] {
    Pow2Mono(s[i], s[j]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Pow2Mono is an induction on the distance n - m (R1, R2): if m < n, compare Pow2(m) with
    Pow2(n - 1), then Pow2(n - 1) with Pow2(n). SortedMap needs Pow2Mono once per pair: a forall
    statement (R3, R4).
H2. Pow2Mono: one recursive call under `if m < n` that shrinks n, so the default termination
    measure accepts it (R1, R2). SortedMap: a forall statement over all pairs (i, j) whose body
    calls Pow2Mono at the pair's elements (R4; W1 does the same with one index).
H3. Pow2Mono:  if m < n { Pow2Mono(m, n - 1); }
    SortedMap: forall i, j | 0 <= i < j < |s| ensures MapPow2(s)[i] <= MapPow2(s)[j] { … }
               with the R4 call Pow2Mono(s[i], s[j]); as its body.
*/
