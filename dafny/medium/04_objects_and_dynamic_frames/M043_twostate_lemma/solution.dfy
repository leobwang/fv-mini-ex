// M043 | Two-state lemma | 15-20 min | twostate lemma, old, seq update
// GOAL
//   Bump increments one array element, a[i], and changes no other. Prove the array's Sum grows by
//   exactly 1, via a seq lemma and a twostate lemma that relates the method's pre-state (old) and
//   the current state.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the method below each have a SKELETON: the order in which those entries are used.

/* SKELETON · SumBumped
  1. First a helper lemma on sequences, outside the spec (below SumBumped is fine): how
     Sum(s[i := v]) relates to Sum(s), the old value s[i] and the new value v.                R3
  2. Prove the helper by induction on i: for i > 0, call it at (s[1..], i - 1, v). The tail of
     the updated sequence, s[i := v][1..] == s[1..][i - 1 := v], is known by itself.          R3
  3. SumBumped sees two heaps, related only by its requires. Bridge them with one
     extensionality assert: the current contents a[..] are the old contents old(a[..]) with
     index i replaced by a[i].                                                            R1, R2
  4. Call the helper at the old contents, index i and the new value a[i]. With step 3 its
     ensures is the goal (the requires on a[i] turns "- old value + new value" into "+ 1").   W1
  Checkpoints. Without the step 3 assert: one error, "a postcondition could not be proved on
  this return path", on SumBumped's ensures. Without the step 4 call: the same error. Without
  the recursive call of step 2: the same error, on the helper's ensures. An assert of the tail
  fact in step 2 changes nothing (it is known by itself), and the helper needs no
  {:induction false}: Dafny's automatic induction does not supply this call.
*/

// BEGIN SPEC
function Sum(s: seq<int>): int { if |s| == 0 then 0 else s[0] + Sum(s[1..]) }

twostate lemma SumBumped(a: array<int>, i: int)
  requires 0 <= i < a.Length
  requires a[i] == old(a[i]) + 1
  requires forall j :: 0 <= j < a.Length && j != i ==> a[j] == old(a[j])
  ensures Sum(a[..]) == Sum(old(a[..])) + 1
// END SPEC
{
  assert a[..] == old(a[..])[i := a[i]];
  SumUpdate(old(a[..]), i, a[i]);
}

lemma SumUpdate(s: seq<int>, i: int, v: int)
  requires 0 <= i < |s|
  ensures Sum(s[i := v]) == Sum(s) - s[i] + v
{
  if i > 0 {
    SumUpdate(s[1..], i - 1, v);
  }
}

/* SKELETON · Bump
  1. Write the new value: a[i] := a[i] + 1.
  2. Then call SumBumped(a, i). In the call, old(...) is Bump's entry state and the current heap
     is the heap after the write, so SumBumped's requires are what step 1 made true, and its
     ensures is Bump's ensures about Sum.                                                 R4, W2
  Checkpoints. Without the call: one error, "a postcondition could not be proved on this return
  path", on Bump's ensures about Sum. The ensures about a[..] needs step 1 only. The call before the
  write (or no write): one error, "a precondition for this call could not be proved", related
  location requires a[i] == old(a[i]) + 1.
*/

// BEGIN SPEC
method Bump(a: array<int>, i: int)
  requires 0 <= i < a.Length
  modifies a
  ensures a[..] == old(a[..])[i := old(a[i]) + 1]
  ensures Sum(a[..]) == Sum(old(a[..])) + 1
// END SPEC
{
  a[i] := a[i] + 1;
  SumBumped(a, i);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. First prove how Sum changes when one index of a *seq* is replaced: a plain lemma, by
    induction on the index (R3). SumBumped then only has to connect the array's two heaps to
    that seq (R1, R2), and Bump only has to call SumBumped at the right moment (R4).
H2. Helper: for i > 0 call it at (s[1..], i - 1, v) (R3). SumBumped: assert that a[..] is
    old(a[..]) with index i replaced by a[i] (R2), then call the helper at old(a[..]), i, a[i]
    (W1). Bump: write a[i] first, then call SumBumped(a, i) (R4, W2).
H3. lemma SumUpdate(s: seq<int>, i: int, v: int) requires 0 <= i < |s|
      ensures Sum(s[i := v]) == Sum(s) - s[i] + v
    (step, for i > 0: SumUpdate(s[1..], i - 1, v);)
*/
