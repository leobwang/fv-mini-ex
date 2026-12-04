// M075 | Quick-find union | 8-12 min | union-find, partition-join spec, old, snapshot before a loop, in-place loop invariants
// GOAL
//   Quick-find union-find on the elements 0..n-1, n = id.Length: id[x] is the label of x's class,
//   so x and y are in the same class exactly when id[x] == id[y]. Union(id, a, b) merges the
//   classes of a and b by relabelling, in place, with ONE loop over id. Join(s, t, a, b) says the
//   classes of t are those of s with a's and b's classes merged: t[x] == t[y] exactly when
//   s[x] == s[y], or x is in a's class and y in b's (s[x] == s[a] && s[y] == s[b]), or the other
//   way round. old(id[..]) is the contents of id when Union starts. The spec cannot force a loop
//   (see Traps in cheatsheet.md); writing one loop is part of the exercise.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Union
  1. Before the loop, read the two labels into locals: la (a's label) and lb (b's). The loop
     relabels id[a] itself, so id[a] is a's label only until the loop passes position a; the
     locals keep the starting values (la == old(id[a]) with no step).                   R2, W1
  2. One loop: for i := 0 to id.Length. In the body, an element whose label is la gets lb;
     every other element is left alone.                                                       R3
  3. Two invariants, both written with old (the values when Union started):                  R1
       the DONE part: every cell k < i holds its new label, which depends only on
       old(id[k]), la and lb;                                                                  R3
       the UNTOUCHED part: every cell k >= i still holds old(id[k]).                           R3
  4. After the loop, the done part at i = id.Length gives every cell's new label, and Join
     follows with no further step, also when la == lb (W2: a pairwise postcondition from a
     pointwise invariant).                                                                     W2
  Checkpoints. Without the untouched-part invariant: one error, "this invariant could not be
  proved to be maintained by the loop", on the done part. Without the done-part invariant: "a
  postcondition could not be proved on this return path", reported at the for line, with related
  locations at the Join ensures and at the forall in Join's body. Skipping step 1, reading id[a]
  and id[b] in the body and writing old(id[a]), old(id[b]) in the done part instead: "this
  invariant could not be proved to be maintained by the loop" on the done part, and this time the
  program is really wrong. Using old(id[a]) in the body: rejected before verification,
  "assignment to array element is not allowed in this context, because the statement is in a
  ghost context".
*/

// BEGIN SPEC
ghost predicate Join(s: seq<nat>, t: seq<nat>, a: nat, b: nat)
  requires |t| == |s| && a < |s| && b < |s|
{
  forall x, y :: 0 <= x < |s| && 0 <= y < |s| ==>
    (t[x] == t[y] <==> s[x] == s[y] || (s[x] == s[a] && s[y] == s[b]) || (s[x] == s[b] && s[y] == s[a]))
}

method Union(id: array<nat>, a: nat, b: nat)
  requires a < id.Length && b < id.Length
  modifies id
  ensures Join(old(id[..]), id[..], a, b)
// END SPEC
{
  var la, lb := id[a], id[b];  // WHY: the loop relabels id[a] itself; read both labels once, before it
  for i := 0 to id.Length
    invariant forall k :: 0 <= k < i ==> id[k] == (if old(id[k]) == la then lb else old(id[k]))
    invariant forall k :: i <= k < id.Length ==> id[k] == old(id[k])  // WHY: the loop writes id, so unvisited cells are forgotten without it
  {
    if id[i] == la { id[i] := lb; }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. a is in a's class, so the loop relabels id[a] too: after that pass id[a] is no longer a's
    old label. Read both labels into locals before the loop (R2, W1).
H2. Relabel la to lb in one pass. The invariants are R3's pair, written with old (R1): the done
    part (new label in terms of old(id[k])) and the untouched part. Join needs nothing more (W2).
H3. var la, lb := id[a], id[b];
    invariant forall k :: 0 <= k < i ==> id[k] == (if old(id[k]) == la then lb else old(id[k]))
    invariant forall k :: i <= k < id.Length ==> id[k] == old(id[k])
*/
