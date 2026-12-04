// M077 | Coin change ways, in place | 10-15 min | dynamic programming, in-place update, two-generation invariant, aggregate forall, nested loops, recursive spec function
// GOAL
//   coins lists coin kinds: coins[t] is the value of kind t, each > 0, and every kind may be
//   used any number of times. Ways(coins, i, x) is the number of ways to pay the amount x with
//   the first i kinds coins[0], ..., coins[i-1], order ignored (1+2 and 2+1 are one way). Kinds
//   are counted by position, so two kinds with the same value count separately
//   (Ways([1, 1], 2, 2) == 3); with distinct values it is the usual coin-change count. Its
//   recurrence: a way either never uses kind i-1 (Ways(coins, i - 1, x)) or uses it at least
//   once, and then the rest pays x - coins[i-1] with the same i kinds. Ways is ghost: specs,
//   invariants and asserts may use it, code may not. T is a given array with arbitrary contents
//   and T.Length cells. Fill it IN PLACE so that T[x] = Ways(coins, |coins|, x) for every amount
//   x < T.Length, with no second array or copy of T. The BANNED names are forbidden outside
//   the spec: no new array (new), no slice T[..] (..), no seq or map built from T, and no
//   helper function, method or lemma over coins, not even a ghost one, since its type would
//   name seq. None is needed: Ways unfolds one step by itself.
// BANNED: new, .., map, imap, seq
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · CountWays
  1. Generation 0, no coin kinds yet: Ways(coins, 0, x) is 1 at x = 0 and 0 elsewhere. One
     aggregate forall statement writes every cell; T's old contents never matter.             R1
  2. Outer loop for i := 0 to |coins|: pass i adds kind i (value coins[i]). Its invariant:
     T holds generation i in every cell, T[y] == Ways(coins, i, y) for all y < T.Length.      R4
     Every Ways(coins, i, y) you write must meet Ways's requires: i <= |coins| (the loop
     bounds) and positive coins (CountWays's requires). Both are known, so nothing to add.    R2
  3. Inner loop for x := 0 to T.Length, over the amounts, rewriting T[x] in place. During the
     pass T holds two generations (R3's shape), so two invariants:
       the cells already rewritten hold generation i + 1:  forall y :: 0 <= y < x ==> …
       the cells not yet rewritten hold generation i:      forall y :: x <= y < T.Length ==> …
     The second also carries the outer invariant into the inner loop, which writes T and so
     forgets every cell (R4).                                                                 R3, R4
  4. The body. With c := coins[i], Ways(coins, i + 1, x) equals Ways(coins, i, x), which is
     T[x] before the write, plus, when c <= x, Ways(coins, i + 1, x - c). For x > 0 that is
     its unfolding; at x = 0 both sides are 1 (c > 0). The verifier sees it with no step.
     Which cell holds Ways(coins, i + 1, x - c), and in which generation, when x runs
     upward? R3's probes answer it. W1 runs the other way: Pascal's rule needs the OLD
     neighbour, so it goes downward.                                                          R3, W1
  5. Nothing after the inner loop: its first invariant at x = T.Length is the outer invariant
     at i + 1 (R4's probe), and the outer invariant at i = |coins| is the ensures.            R4
  Checkpoints, with the invariants written as in H3. Without step 1: "this loop invariant
  could not be proved on entry" on the outer invariant (the same with a for loop that fills T
  but has no invariant). Without the outer invariant: "a postcondition could not be proved on
  this return path", and "this loop invariant could not be proved on entry" on the
  not-yet-rewritten invariant. Without the not-yet-rewritten invariant: "this invariant could
  not be proved to be maintained by the loop" on the already-rewritten one. Without the
  already-rewritten invariant: "not maintained" on the outer invariant. x running downward
  (for x := T.Length downto 0, the two invariants mirrored): "not maintained" on the
  rewritten-part invariant, because T[x - c] still holds generation i. No guard c <= x:
  "index out of range" at T[x - c].
*/

// BEGIN SPEC
ghost function Ways(coins: seq<nat>, i: nat, x: nat): nat
  requires i <= |coins|
  requires forall t :: 0 <= t < |coins| ==> coins[t] > 0
  decreases i, x
{
  if x == 0 then 1
  else if i == 0 then 0
  else Ways(coins, i - 1, x) + (if coins[i - 1] <= x then Ways(coins, i, x - coins[i - 1]) else 0)
}

method CountWays(coins: seq<nat>, T: array<nat>)
  requires forall t :: 0 <= t < |coins| ==> coins[t] > 0
  modifies T
  ensures forall x :: 0 <= x < T.Length ==> T[x] == Ways(coins, |coins|, x)
// END SPEC
{
  forall x | 0 <= x < T.Length { T[x] := if x == 0 then 1 else 0; }
  for i := 0 to |coins|
    invariant forall y :: 0 <= y < T.Length ==> T[y] == Ways(coins, i, y)
  {
    var c := coins[i];
    for x := 0 to T.Length
      invariant forall y :: 0 <= y < x ==> T[y] == Ways(coins, i + 1, y)
      // WHY: the inner loop writes T, so it forgets every cell no invariant mentions
      invariant forall y :: x <= y < T.Length ==> T[y] == Ways(coins, i, y)
    {
      // WHY: x - c < x, so T[x - c] already holds generation i + 1: the coin can be used again
      if c <= x { T[x] := T[x] + T[x - c]; }
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One array, two generations at once: during pass i the cells below x are already
    generation i + 1 and the rest are still generation i (R3). Start from generation 0 with
    one forall statement (R1); one pass per coin kind (R4).
H2. Outer invariant: every cell holds Ways(coins, i, ·). Inner invariants: below x it is
    Ways(coins, i + 1, ·), from x on Ways(coins, i, ·). Upward x makes T[x - c] already
    generation i + 1, which is what the recurrence asks for: the coin can be used again
    (R3's probes; W1 and W2 run downward because Pascal's rule wants the old neighbour).
H3. outer:  invariant forall y :: 0 <= y < T.Length ==> T[y] == Ways(coins, i, y)
    inner:  invariant forall y :: 0 <= y < x ==> T[y] == Ways(coins, i + 1, y)
            invariant forall y :: x <= y < T.Length ==> T[y] == Ways(coins, i, y)
    body:   one guarded update of T[x] that adds one other cell. Which cell already holds
            Ways(coins, i + 1, x - c)? R3's second and third probes.
*/
