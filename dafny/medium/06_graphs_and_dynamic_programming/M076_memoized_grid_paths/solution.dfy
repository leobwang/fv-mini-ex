// M076 | Memoized grid paths | 8-12 min | memoization, maps, pair keys, recursive methods, multiple returns, ghost functions
// GOAL
//   A grid is given as blocked: seq<seq<bool>>, row i, column j; blocked[i][j] means cell
//   (i, j) cannot be entered. Rect(blocked): at least one row, all rows as long as row 0.
//   InGrid(blocked, i, j): the grid is Rect and (i, j) is one of its cells. Paths(blocked, i, j)
//   is the number of paths from (0, 0) to (i, j) that step only down (i + 1) or right (j + 1)
//   and avoid blocked cells, given by its recurrence: 0 on a blocked cell, 1 at the origin,
//   otherwise the value above plus the value to the left (0 off the grid). It is ghost: code
//   cannot call it. A memo is a map from cells (i, j) to numbers; MemoOK(blocked, memo): every
//   key is a cell and its value is that cell's Paths. PathsMemo returns v, the number
//   Paths(blocked, i, j), and memo', the grown memo. Compute v top-down, by recursion that
//   threads the memo through every call: look the cell up first, store it last. Honest caveat:
//   the spec cannot force the memo to be read. On a hit it only forces memo' == memo, so any
//   correct computation that returns memo itself on a hit passes, e.g. a compiled copy of
//   Paths, or recursion with fresh empty memos.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · PathsMemo
  1. Memo hit: if (i, j) is a key of memo, return its value and memo itself, in one
     `return e1, e2;`. MemoOK(blocked, memo) says that value is Paths(blocked, i, j), and the
     last ensures (memo' == memo on a hit) holds. After the `if`, (i, j) !in memo is known,
     so that ensures says nothing on the paths below.                                       R1, R3
  2. Miss: start memo' at memo, then follow the recurrence of Paths case by case: a blocked
     cell is 0; the origin (0, 0) is 1; any other cell is the value above (only when i > 0)
     plus the value to the left (only when j > 0). Each of those two is a recursive call,
     whose ensures is all the caller learns about it. Paths is ghost: compute, don't call it. R3
  3. Thread the memo: each call gets the memo' the previous call returned and assigns the
     one it returns back to memo'. Then the second call finds what the first one stored.    W1
  4. Store last: memo' := memo'[(i, j) := v]. MemoOK survives because v is already
     Paths(blocked, i, j) (R2). InGrid for the new key (i, j) comes from the requires; the
     old keys keep theirs from the calls' MemoOK (R4: MemoOK needs InGrid for every key).
     No invariant and no assert is needed: the calls' ensures carry MemoOK and the keys.    R2, R4
  Checkpoints. Without step 1: "a postcondition could not be proved on this return path" on
  (i, j) in memo ==> memo' == memo (recomputing a hit adds the neighbours' keys). Without the
  store of step 4: "a postcondition could not be proved on this return path" on (i, j) in
  memo'. Storing a placeholder 0 for (i, j) before the calls instead: "a precondition for this
  call could not be proved" at both calls (MemoOK of the memo passed in). Without the i > 0
  guard on the call above: "value does not satisfy the subset constraints of 'nat'" at i - 1
  (j - 1 likewise). Without the blocked case, or without the origin case: "a postcondition
  could not be proved on this return path" on MemoOK(blocked, memo'). Passing memo instead of
  memo' to the second call still verifies (and wastes the first call's work).
*/

// BEGIN SPEC
ghost predicate Rect(blocked: seq<seq<bool>>) {
  |blocked| > 0 && forall r :: 0 <= r < |blocked| ==> |blocked[r]| == |blocked[0]|
}

ghost predicate InGrid(blocked: seq<seq<bool>>, i: nat, j: nat) {
  Rect(blocked) && i < |blocked| && j < |blocked[0]|
}

ghost function Paths(blocked: seq<seq<bool>>, i: nat, j: nat): nat
  requires InGrid(blocked, i, j)
  decreases i + j
{
  if blocked[i][j] then 0
  else if i == 0 && j == 0 then 1
  else (if i > 0 then Paths(blocked, i - 1, j) else 0) + (if j > 0 then Paths(blocked, i, j - 1) else 0)
}

ghost predicate MemoOK(blocked: seq<seq<bool>>, memo: map<(nat, nat), nat>) {
  forall k :: k in memo ==> InGrid(blocked, k.0, k.1) && memo[k] == Paths(blocked, k.0, k.1)
}

method PathsMemo(blocked: seq<seq<bool>>, i: nat, j: nat, memo: map<(nat, nat), nat>)
  returns (v: nat, memo': map<(nat, nat), nat>)
  requires InGrid(blocked, i, j) && MemoOK(blocked, memo)
  ensures MemoOK(blocked, memo') && v == Paths(blocked, i, j)
  ensures (i, j) in memo' && memo.Keys <= memo'.Keys
  ensures (i, j) in memo ==> memo' == memo
// END SPEC
{
  if (i, j) in memo { return memo[(i, j)], memo; }
  memo' := memo;
  v := 0;
  if !blocked[i][j] {
    if i == 0 && j == 0 {
      v := 1;
    } else {
      var up, left := 0, 0;
      // WHY: i - 1 must stay a nat, so the call sits under its guard (Paths adds 0 there)
      if i > 0 { up, memo' := PathsMemo(blocked, i - 1, j, memo'); }
      // WHY: memo', not memo: the second call then reuses what the first one stored
      if j > 0 { left, memo' := PathsMemo(blocked, i, j - 1, memo'); }
      v := up + left;
    }
  }
  memo' := memo'[(i, j) := v];  // WHY: store last; a placeholder stored earlier breaks MemoOK for the calls
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write the recurrence of Paths as code, one recursive call per term, between a lookup at the
    start (R1) and a store at the end (R2). W1 is the same method on Stairs.
H2. A call can assign two out-parameters at once: `up, memo' := PathsMemo(…, memo');`. Guard
    the call above with i > 0 and the one to the left with j > 0, so the arguments stay nats
    (R3), and thread memo' through both calls (W1). No invariants, no asserts.
H3. if (i, j) in memo { return memo[(i, j)], memo; }
    memo' := memo;  … blocked: 0, origin: 1, else …
      if i > 0 { up, memo' := PathsMemo(blocked, i - 1, j, memo'); }   (left: the same with j - 1)
    memo' := memo'[(i, j) := v];
*/
