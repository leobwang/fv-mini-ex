// M272 | Clamped log-odds occupancy updates | 8-12 min | fold with an accumulator, {:induction false}, induction on a sequence, decreases on a lemma, two sequences in lockstep, exists witness, log-odds occupancy grid, mapping, robotics
// GOAL
//   An occupancy-grid mapper (as in OctoMap) stores for each cell the log-odds l = ln(p / (1 - p))
//   of the probability p that the cell is occupied, times 10 and rounded to an integer: l > 0
//   leans occupied, l < 0 leans free. Each sensor reading adds an update u to l (u > 0 for a hit,
//   the beam ended in the cell; u < 0 for a miss, the beam passed through it), and the sum is
//   clamped to [LMin, LMax] = [-20, 35] (p from about 0.12 to 0.97), so that a cell seen many
//   times can still change its mind. Clamp(l) is that clamping, Upd(l, u) = Clamp(l + u) is one
//   reading, and Fold(l, us) is the value after the readings us, in order, starting from l.
//   Prove Bounds (from a value in [LMin, LMax], every sequence of readings keeps it there), Mono
//   (a start no lower, and at each step a reading no lower, never gives a lower value: more hit
//   evidence never lowers occupancy) and NotCommute (for some value in range, two readings give
//   different results in the two orders; without the clamp, Fold(l, us) would be l plus the sum
//   of us, and order would not matter). Bounds and Mono are marked {:induction false}, which
//   turns off Dafny's automatic induction for them, and that is what leaves the induction to
//   you: without it, once `decreases |us|` is added, Dafny proves both with empty bodies (and
//   any lemma that restates them without the attribute). Write the recursive call yourself.
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
// Clamping thresholds: scaled integer log-odds (10 * ln(p / (1 - p)), rounded).
const LMin := -20
const LMax := 35

// Clamp l into [LMin, LMax].
function Clamp(l: int): int
{
  if l < LMin then LMin else if l > LMax then LMax else l
}

// One reading: add the update u (hit u > 0, miss u < 0), then clamp.
function Upd(l: int, u: int): int
{
  Clamp(l + u)
}

// The value after the readings us, in order, from l. It peels off the FIRST reading, and the
// value so far is the accumulator l.
function Fold(l: int, us: seq<int>): int
  decreases |us|
{
  if |us| == 0 then l else Fold(Upd(l, us[0]), us[1..])
}
// END SPEC

/* SKELETON · Bounds
  Induction on us, along Fold: Fold(l, us) is Fold at the NEXT value Upd(l, us[0]) on the
  rest us[1..], so the induction hypothesis is needed at that value, not at l.
  1. Between `// END SPEC` and the `{`, add the line `decreases |us|`. The recursive call
     passes Upd(l, us[0]), which can be larger than l, and Dafny's default measure starts with
     l; |us| is what goes down, as in Fold's own decreases.                                    R2
  2. if |us| > 0 { … }. For us = [] the requires is the ensures: Fold(l, []) is l.             R1
  3. Inside, one recursive call at the next value and the rest. Its requires (the next value
     is in range) holds by itself: Upd clamps.                                                 R1
  Checkpoints. The stub (empty body): "a postcondition could not be proved on this return
  path" twice at the opening brace, related locations the two halves of the ensures,
  `LMin <= Fold` and `Fold(l, us) <= LMax`. Without step 1: "cannot prove termination; try
  supplying a decreases clause" and "decreases expression at index 0 must be bounded below by
  0", both at the recursive call; the second has the related location "this decreases clause
  was not satisfied", at the parameter l in the signature. Without step 3: the stub's two
  errors, now at the `{` of the if. The call at the old value, Bounds(l, us[1..]): the same
  two errors (it is the hypothesis for the wrong value). The call at the unclamped l + us[0]:
  "a precondition for this call could not be proved" twice at the call, related locations the
  two halves of the requires. Without the `if` (the call alone): "index out of range" at
  us[0].
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} Bounds(l: int, us: seq<int>)
  requires LMin <= l <= LMax
  ensures LMin <= Fold(l, us) <= LMax
// END SPEC
  decreases |us|
{
  if |us| > 0 {
    Bounds(Upd(l, us[0]), us[1..]);
  }
}

/* SKELETON · Mono
  The same induction, on two sequences at once: us and vs have the same length and are read in
  lockstep, and both values move to their next value.
  1. `decreases |us|` between `// END SPEC` and the `{`, as for Bounds.                       R2
  2. if |us| > 0 { … }, and inside one recursive call: both next values, both rests. Its three
     requires hold by themselves: Upd is monotone (a larger sum clamps to a value no smaller),
     the rests have equal length, and the rests are still pointwise ordered.               W1, R1
  Checkpoints. The stub (empty body): "a postcondition could not be proved on this return
  path" at the opening brace, related location the ensures. Without step 1, three errors at
  the call: "cannot prove termination; try supplying a decreases clause", and "decreases
  expression at index 0 must be bounded below by 0" and the same "at index 1" (the default
  measure starts l1, l2), each with the related location "this decreases clause was not
  satisfied", at l1 and at l2 in the signature. Without the call: the stub's error at the `{`
  of the if. The call at the old values, Mono(l1, l2, us[1..], vs[1..]): the same error.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} Mono(l1: int, l2: int, us: seq<int>, vs: seq<int>)
  requires l1 <= l2
  requires |us| == |vs|
  requires forall i :: 0 <= i < |us| ==> us[i] <= vs[i]
  ensures Fold(l1, us) <= Fold(l2, vs)
// END SPEC
  decreases |us|
{
  if |us| > 0 {
    Mono(Upd(l1, us[0]), Upd(l2, vs[0]), us[1..], vs[1..]);
  }
}

/* SKELETON · NotCommute
  The verifier never invents a witness for an exists. Choose l, a and b, and state one fact
  about them; the verifier evaluates Fold on short literal sequences by itself.
  1. Choose a value l in [LMin, LMax] and two readings a, b such that the clamp cuts the sum in
     one order but not in the other. Work Fold(l, [a, b]) and Fold(l, [b, a]) out by hand.     R3
  2. assert that the two folds differ, with your numbers.                                      R3
  Checkpoints. The stub (empty body): "a postcondition could not be proved on this return
  path" at the opening brace, related location the ensures. Readings the clamp never cuts
  (l = 0, a = 3, b = -4): "assertion might not hold" on your assert. A good pair at l = 100:
  the assert holds, and the postcondition fails as in the stub, since 100 > LMax.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma NotCommute()
  ensures exists l, a, b :: LMin <= l <= LMax && Fold(l, [a, b]) != Fold(l, [b, a])
// END SPEC
{
  // WHY: 0 + 40 is clamped to 35 before the miss, so [40, -5] ends at 30; in the other order
  // nothing is cut until the end, and [-5, 40] ends at 35.
  assert Fold(0, [40, -5]) != Fold(0, [-5, 40]);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Bounds and Mono are R1's shape: induction from the front of the sequence, with the next
    value as the new accumulator, plus R2's decreases line. Mono is W1 with Upd for the next
    value. NotCommute is R3: one assert at a witness.
H2. Bounds: inside `if |us| > 0`, call Bounds at Upd(l, us[0]) and us[1..]. Mono: the same with
    both values and both sequences. Each lemma needs `decreases |us|` after `// END SPEC`.
    NotCommute: start at 0 and let a large hit reach the ceiling LMax = 35 first.
H3. Bounds's recursive call: Bounds(Upd(l, us[0]), us[1..]);  Mono's moves l1, l2, us and vs
    the same way. NotCommute: l = 0, a = 40, b = -5 (one order gives 30, the other 35).
*/
