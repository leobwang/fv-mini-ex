// H052 | Horspool string search | 45-75 min | string search, bad-character shift, ghost function as the algorithm, map<char, int> table, induction on an index, generalized induction, skip soundness, loop that follows a recursive function, milestones
// GOAL
//   Prove Horspool's string search correct, then run it with a table. MatchAt(p, t, i) says the
//   pattern p occurs in the text t at i: 0 <= i, i + |p| <= |t| and t[i..i + |p|] == p.
//   LastBefore(p, c, k) is the largest j < k with p[j] == c, or -1 if c is not in p[..k]; its
//   ensures -1 <= LastBefore(p, c, k) < k is proved by Dafny from the definition.
//   Shift(p, c) = |p| - 1 - LastBefore(p, c, |p| - 1) is the bad-character shift: how far the
//   window t[i..i + |p|] moves when its last character is c, so that the last c in p[..|p| - 1]
//   (p without its last position) lines up under it; if p[..|p| - 1] has no c, the window jumps
//   |p|. So 1 <= Shift(p, c) <= |p|. HorspoolFrom(p, t, i) is the algorithm, frozen: from i, it
//   returns i if the window at i matches, moves on by Shift of the window's last character if
//   not, and returns -1 once the window runs past the end of t.
//   Named subset: Horspool's rule on the window's last character only (no good-suffix rule), the
//   window compared by slice equality. Chars compare by code.
//   Three tasks. HorspoolCorrect: HorspoolFrom(p, t, 0) is the first match, or -1 if p occurs
//   nowhere. ShiftTable: build the run-time table, a map<char, int> that gives Shift.
//   Horspool: a loop that returns HorspoolFrom(p, t, 0), using the table. LastBefore, Shift and
//   HorspoolFrom are ghost, so code cannot call them. A loop that tries every i would also meet
//   Horspool's ensures, but only by going through HorspoolCorrect.
//   The milestones carry {:induction false}: Dafny's automatic induction would prove
//   LastBeforeOk with an empty body, so here the induction hypothesis is a call you write.
//   Review rule (./check cannot enforce it): every lemma outside the spec regions, the
//   milestones included, carries {:induction false}, and no other {:induction ...} attribute
//   appears.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the two methods below each have a SKELETON: the order in which those entries are used.

/* SKELETON · HorspoolCorrect
  HorspoolFrom recurses UP on i, and its answer from 0 depends on every window it skipped. So
  HorspoolCorrect is a call to a stronger statement about any start i. Three milestones, after
  this lemma, in this order:
  1. LastBeforeOk: what LastBefore means beyond its bounds: p holds c there when it is not -1,
     and no c lies strictly between it and k. An induction on k that follows LastBefore's own
     recursion down.                                                                          R1
  2. Skip: skip soundness. If the window at i does not match, then no window at i, i + 1, ...,
     i + Shift(p, c) - 1 matches, c the window's last character. The proof is milestone 1,
     used once; read its arguments off Shift's definition. A matching window in that range
     would put c under a position of p where milestone 1 says there is no c; the verifier
     finds this contradiction by itself.                                                       R3
  3. FromOk: for any start i before which no window matches, HorspoolFrom(p, t, i) is the first
     match, or -1 if there is none. That "nothing before i" requires is what lets the
     induction hypothesis apply after a jump. An induction that follows HorspoolFrom's
     recursion up: its measure, the guard of the branch that recurses, and in that branch the
     jump lemma before the recursive call.                                            R1, R4, W1
  4. HorspoolCorrect itself: milestone 3 at the start, where "nothing before 0" is trivial.   R4
  Checkpoints. ./check prints the last errors in full and one line for each earlier error;
  `./check -v dafny H052` prints everything. In LastBeforeOk, without the recursive call: two "a
  postcondition could not be proved on this return path", one per ensures. The call without its
  guard: "a precondition for this call could not be proved", related location requires 0 <= k <=
  |p|. In Skip, without the call: that postcondition error once, on its ensures. In FromOk:
  without the measure, "cannot prove termination; try supplying a decreases clause" at the
  recursive call; without the Skip call, "a precondition for this call could not be proved" at the
  recursive call, related location the "nothing before i" requires; without the recursive call,
  five postcondition errors: one on the -1 ensures, three on the MatchAt half of the other (one
  per conjunct of MatchAt, shown as related locations) and one on its forall half; without the
  "nothing before i" requires, two: on the -1 ensures and on the forall half. HorspoolCorrect with
  an empty body: the same five errors as FromOk without its recursive call.
*/

// BEGIN SPEC
ghost predicate MatchAt(p: string, t: string, i: int)
{
  0 <= i && i + |p| <= |t| && t[i..i + |p|] == p
}

ghost function LastBefore(p: string, c: char, k: int): int
  requires 0 <= k <= |p|
  ensures -1 <= LastBefore(p, c, k) < k
  decreases k
{
  if k == 0 then -1 else if p[k - 1] == c then k - 1 else LastBefore(p, c, k - 1)
}

ghost function Shift(p: string, c: char): int
  requires |p| > 0
{
  |p| - 1 - LastBefore(p, c, |p| - 1)
}

ghost function HorspoolFrom(p: string, t: string, i: int): int
  requires |p| > 0 && 0 <= i
  decreases |t| - i
{
  if i + |p| > |t| then -1
  else if t[i..i + |p|] == p then i
  else HorspoolFrom(p, t, i + Shift(p, t[i + |p| - 1]))
}

lemma HorspoolCorrect(p: string, t: string)
  requires |p| > 0
  ensures HorspoolFrom(p, t, 0) == -1 ==> forall k :: 0 <= k ==> !MatchAt(p, t, k)
  ensures HorspoolFrom(p, t, 0) != -1 ==>
            MatchAt(p, t, HorspoolFrom(p, t, 0)) &&
            forall k :: 0 <= k < HorspoolFrom(p, t, 0) ==> !MatchAt(p, t, k)
// END SPEC
{
  FromOk(p, t, 0);
}

// MILESTONE (optional: change or delete)
// LastBefore(p, c, k), when it is not -1, holds c, and no c lies after it below k.
lemma {:induction false} LastBeforeOk(p: string, c: char, k: int)
  requires 0 <= k <= |p|
  ensures LastBefore(p, c, k) >= 0 ==> p[LastBefore(p, c, k)] == c
  ensures forall j :: LastBefore(p, c, k) < j < k ==> p[j] != c
{
  if k > 0 {
    LastBeforeOk(p, c, k - 1);
  }
}

// MILESTONE (optional: change or delete)
// Skip soundness: if the window at i does not match, no window at i, i + 1, ..., i + sh - 1
// matches, where sh is the bad-character shift of the window's last character.
lemma {:induction false} Skip(p: string, t: string, i: int)
  requires |p| > 0 && 0 <= i && i + |p| <= |t| && !MatchAt(p, t, i)
  ensures forall k :: i <= k < i + Shift(p, t[i + |p| - 1]) ==> !MatchAt(p, t, k)
{
  LastBeforeOk(p, t[i + |p| - 1], |p| - 1);
}

// MILESTONE (optional: change or delete)
// From any start i with no match before it, HorspoolFrom finds the first match, or -1.
lemma {:induction false} FromOk(p: string, t: string, i: int)
  requires |p| > 0 && 0 <= i
  requires forall k :: 0 <= k < i ==> !MatchAt(p, t, k)
  ensures HorspoolFrom(p, t, i) == -1 ==> forall k :: 0 <= k ==> !MatchAt(p, t, k)
  ensures HorspoolFrom(p, t, i) != -1 ==>
            MatchAt(p, t, HorspoolFrom(p, t, i)) &&
            forall k :: 0 <= k < HorspoolFrom(p, t, i) ==> !MatchAt(p, t, k)
  decreases |t| - i
{
  if i + |p| <= |t| && t[i..i + |p|] != p {
    Skip(p, t, i);
    FromOk(p, t, i + Shift(p, t[i + |p| - 1]));
  }
}

/* SKELETON · ShiftTable
  1. Start from the empty map. One loop over the positions j of p[..|p| - 1], from the left,
     writing the shift |p| - 1 - j for p[j]: a later write for the same character wins, which
     is what "the last c" in Shift asks for.                                                  R2
  2. Three invariants, all about the part of p scanned so far:
       j stays in range (the other two apply LastBefore at j)                                 R2
       every key holds the shift that part gives (LastBefore at j, not Shift: see the
         cheatsheet's Traps)                                                                  R2
       a character that is not a key does not occur in that part                              R2
  3. The body and the exit need no step: LastBefore at j + 1 unfolds one level by itself, and
     at j == |p| - 1 the invariants, with Shift unfolded, are the ensures.
  Checkpoints. Without the bound invariant: four errors, "a postcondition could not be proved
  on this return path" on each ensures and "function precondition could not be proved" on each
  of the other two invariants (related location requires 0 <= k <= |p|). Without the key
  invariant: one postcondition error, on the key ensures. Without the non-key invariant: one,
  on the non-key ensures. The key invariant stated with Shift: "this invariant could not be
  proved to be maintained by the loop"; the non-key one stated with Shift: "this loop invariant
  could not be proved on entry". Shift(p, c) in code: "a call to a ghost function is allowed
  only in specification contexts".
*/

// BEGIN SPEC
method ShiftTable(p: string) returns (tbl: map<char, int>)
  requires |p| > 0
  ensures forall c :: c in tbl ==> tbl[c] == Shift(p, c)
  ensures forall c :: c !in tbl ==> Shift(p, c) == |p|
// END SPEC
{
  tbl := map[];
  var j := 0;
  while j < |p| - 1
    invariant 0 <= j <= |p| - 1
    invariant forall d :: d in tbl ==> tbl[d] == |p| - 1 - LastBefore(p, d, j)
    invariant forall d :: d !in tbl ==> LastBefore(p, d, j) == -1
  {
    tbl := tbl[p[j] := |p| - 1 - j];
    j := j + 1;
  }
}

/* SKELETON · Horspool
  1. Get the table from ShiftTable. One loop over the window start i, while the window fits
     in t.                                                                                    R5
  2. In the body: return i if the window at i equals p; otherwise move i on by the table's
     shift for the window's last character (|p| for a character that is not a key).
  3. One invariant: the answer from i is the answer from 0. Nothing else is needed: Dafny
     infers 0 <= i from the loop's guessed measure, and the measure goes down because
     ShiftTable's ensures and LastBefore's ensures give a shift of at least 1.                R5
  4. After the loop, return -1: the window at i no longer fits, so HorspoolFrom gives -1 there.
  Checkpoints. Without the invariant: one "a postcondition could not be proved on this return
  path", related location ensures r == HorspoolFrom(p, t, 0). It points at one return only
  (measured: return i): both returns meet at the same ensures, and Dafny reports it once.
  HorspoolFrom(p, t, 0) in code: "a call to a ghost function is allowed only in specification
  contexts".
*/

// BEGIN SPEC
method Horspool(p: string, t: string) returns (r: int)
  requires |p| > 0
  ensures r == HorspoolFrom(p, t, 0)
// END SPEC
{
  var tbl := ShiftTable(p);
  var i := 0;
  while i + |p| <= |t|
    invariant HorspoolFrom(p, t, i) == HorspoolFrom(p, t, 0)
  {
    if t[i..i + |p|] == p {
      return i;
    }
    var c := t[i + |p| - 1];
    var sh := if c in tbl then tbl[c] else |p|;
    i := i + sh;
  }
  return -1;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Milestones first. LastBeforeOk is R1 turned around: LastBefore recurses down on k, so the
    lemma calls itself on k - 1. Skip is R3: one call. FromOk is R4 with a jump, as in W1:
    HorspoolFrom recurses up, so it needs R1's measure, and the jump needs Skip before the
    recursive call. HorspoolCorrect is R4's call at 0. ShiftTable is R2; Horspool is R5.
H2. LastBeforeOk: one if, one recursive call. Skip: one call, at the window's last character
    and k = |p| - 1. FromOk: decreases |t| - i; when the window fits and does not match, call
    Skip, then FromOk at i + Shift(...). Table loop: a bound on j, "keys hold
    |p| - 1 - LastBefore(p, d, j)", "non-keys have LastBefore(p, d, j) == -1". Search loop:
    HorspoolFrom from i equals HorspoolFrom from 0.
H3. LastBeforeOk:    if k > 0 { LastBeforeOk(p, c, k - 1); }
    Skip:            LastBeforeOk(p, t[i + |p| - 1], |p| - 1);
    FromOk:          decreases |t| - i
                     if i + |p| <= |t| && t[i..i + |p|] != p {
                       Skip(p, t, i); FromOk(p, t, i + Shift(p, t[i + |p| - 1]));
                     }
    HorspoolCorrect: FromOk(p, t, 0);
    ShiftTable:      invariant 0 <= j <= |p| - 1
                     invariant forall d :: d in tbl ==> tbl[d] == |p| - 1 - LastBefore(p, d, j)
                     invariant forall d :: d !in tbl ==> LastBefore(p, d, j) == -1
    Horspool:        while i + |p| <= |t| invariant HorspoolFrom(p, t, i) == HorspoolFrom(p, t, 0)
*/
