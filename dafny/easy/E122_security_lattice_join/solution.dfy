// E122 | Join in a diamond security lattice | 2-3 min | datatype, predicate, case analysis, lemma as specification, least upper bound, security lattice
// GOAL
//   A security level labels data. Level has four values: Low (public), Left and Right (two
//   separate compartments, e.g. two tenants' secrets) and High (both). Flows(a, b) says data at
//   level a may flow into a container at level b: Low flows everywhere, everything flows to High,
//   each level flows to itself, nothing else. So Left and Right are incomparable (neither flows to
//   the other): the levels form a diamond, not a chain. Write Join(a, b), the level of data mixed
//   from a and b: the LEAST upper bound, i.e. both a and b flow to it, and it flows to every level
//   c that both a and b flow to. The lemma JoinIsLub says exactly that; it is frozen together with
//   its empty proof and verifies by itself once Join is right.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Join
  1. The specification is the lemma JoinIsLub, not an ensures on Join: its first ensures says
     Join(a, b) is an upper bound of a and b, its second that it is the least one. An error
     appears on the lemma, never inside Join.                                                R2, R4
  2. The comparable cases: if a flows to b, the join is b; if b flows to a, it is a. One
     if-then-else line each, as in W1 (upside down: W1 builds a lower bound).               R2, W1
  3. What is left: a and b incomparable. To see which level the lemma wants there, probe one
     concrete pair (assert Flows(Left, Right), or a guess for Join at it) in a lemma of your
     own. Find every level both flow to; there is only one.                                  R3, R1
  Checkpoints. The stub a: one error, "a postcondition could not be proved on this return
  path" at the lemma's {}, related location the first ensures (b need not flow to a). Without
  the "a flows to b" line: the same error, related location the second ensures (Low and Left
  get High, which does not flow to Left). The incomparable case giving a instead of the level
  step 3 finds: the same error on the first ensures. The constant High: the same error on the
  second ensures; it is an upper bound, but not the least.
*/

// BEGIN SPEC
datatype Level = Low | Left | Right | High

predicate Flows(a: Level, b: Level) { a == Low || b == High || a == b }

function Join(a: Level, b: Level): Level
// END SPEC
{
  if Flows(a, b) then b
  else if Flows(b, a) then a
  else High
}

// BEGIN SPEC
lemma JoinIsLub(a: Level, b: Level, c: Level)
  ensures Flows(a, Join(a, b)) && Flows(b, Join(a, b))
  ensures Flows(a, c) && Flows(b, c) ==> Flows(Join(a, b), c)
{}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The stub a fails the upper-bound ensures: b need not flow to a. Handle the cases where one
    level flows to the other first, like W1's first two lines (R2).
H2. if Flows(a, b) then b else if Flows(b, a) then a else <the incomparable case>. That last
    case is only Left with Right (either order); probe it at concrete values (R3, R1).
H3. The incomparable case is High: Flows(Left, c) && Flows(Right, c) holds only for c == High,
    so Join(Left, Right) == Join(Right, Left) == High.
*/
