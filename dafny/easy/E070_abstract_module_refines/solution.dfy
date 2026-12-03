// E070 | Refine an abstract max | 2-3 min | abstract module, refines, abstract import
// GOAL
//   Spec is an abstract module: it declares Max(a, b) with no body, only a contract (Max(a, b) is
//   at least a and at least b, and it equals a or b), and proves MaxComm (Max(a, b) == Max(b, a))
//   from that contract alone. UsesSpec imports "some module S that refines Spec" and proves
//   S.Max(3, 5) == 5, again from the contract. Impl refines Spec: give its Max a body that meets
//   the contract it inherits. UsesImpl then plugs Impl in for S.
//
// GUIDE
//   Entry R1 (the one new construct) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
abstract module Spec {
  function Max(a: int, b: int): int
    ensures Max(a, b) >= a && Max(a, b) >= b
    ensures Max(a, b) == a || Max(a, b) == b

  lemma MaxComm(a: int, b: int)
    ensures Max(a, b) == Max(b, a)
  {
  }
}

abstract module UsesSpec {
  import S : Spec

  lemma L()
    ensures S.Max(3, 5) == 5
  {
  }
}
// END SPEC

/* SKELETON · Max
  1. Impl refines Spec, so its Max inherits both ensures of Spec's Max: the body you write is
     checked against them, and errors point at Spec's ensures lines ("Related location").    R1, W1
  2. MaxComm (in Spec) and L (in UsesSpec) know Max only through those ensures, so they need
     nothing from you: only the body matters.                                                 R1
  3. The body is one expression of type int: on each of the two cases (a >= b, a < b) it
     must give one of a, b that is at least the other.                                       R1
  Checkpoints. The stub's body 0: three errors, "a postcondition could not be proved on this
  return path", on the two halves of the first ensures (Max(a, b) >= a, Max(a, b) >= b) and on
  the second ensures. The body a: one such error, on Max(a, b) >= b. The two cases swapped
  (if a >= b then b else a): two such errors, one per branch: the then-branch on
  Max(a, b) >= a, the else-branch on Max(a, b) >= b.
*/

// BEGIN SPEC
module Impl refines Spec {
  function Max(a: int, b: int): int
// END SPEC
  {
    if a >= b then a else b
  }
}

// BEGIN SPEC
module UsesImpl refines UsesSpec {
  import S = Impl
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Read the errors' "Related location": the goals are Spec's ensures, inherited by Impl's Max
    (R1). Nothing else in the file needs work.
H2. Split on which argument is larger and return that one, as Bigger's body in R1_Impl is
    checked against R1_Spec's ensures.
H3. if a >= b then … else …
*/
