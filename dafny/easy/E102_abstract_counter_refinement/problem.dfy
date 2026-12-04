// E102 | Refine an abstract counter | 2-3 min | abstract module, refines, bodiless function, abstraction function
// GOAL
//   CounterSpec is an abstract module: an interface. Its type C (how a counter is stored) and its
//   functions have no bodies, only contracts. Val(c) is the number the counter c stands for (the
//   abstraction function), Zero() is a counter with value 0, and Inc(c) adds one. TwoIncs is
//   proved inside CounterSpec from the contracts alone. NatCounter refines CounterSpec with
//   C = nat: give Val, Zero and Inc their bodies, and Dafny checks CounterSpec's ensures against
//   them. A refining declaration repeats only the signature, with the same parameter names, and
//   cannot add a requires.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The module below has a SKELETON: the order in which those entries are used.

/* SKELETON · NatCounter
  NatCounter inherits every declaration of CounterSpec, contracts included. Val, Zero and Inc
  are already redeclared below with CounterSpec's signatures; write only their bodies.        R2
  1. Val, the abstraction function: which number a counter c : nat stands for. Val has no
     ensures of its own, so Dafny checks it only through Zero and Inc.                        R2
  2. Zero: its body must make the inherited ensures Val(Zero()) == 0 true.                    R2
  3. Inc: its body must make Val(Inc(c)) == Val(c) + 1 true for every c.                     R2
  4. TwoIncs needs nothing: CounterSpec proved it from the two ensures alone, and your bodies
     now satisfy those ensures.                                                               R1
  Steps 1–3 on a parity bit stored as a nat are W1.
  Checkpoints. The stub as given: one error, "a postcondition could not be proved on this
  return path" at Inc's body (related location: Val(Inc(c)) == Val(c) + 1). Val still 0 with
  Zero and Inc done: the same error, at Inc, not at Val. Zero returning 1: that error at Zero's
  body (related location: Val(Zero()) == 0). Renaming c to x in Val: rejected before
  verification, "there is a difference in name of parameter 0 ('x' versus 'c') of function
  Val compared to corresponding function in the module it refines", and "unresolved
  identifier: x" in its body. A requires on Inc: rejected, "a refining function is not
  allowed to add preconditions".
*/

// BEGIN SPEC
abstract module CounterSpec {
  type C

  function Val(c: C): nat

  function Zero(): C
    ensures Val(Zero()) == 0

  function Inc(c: C): C
    ensures Val(Inc(c)) == Val(c) + 1

  lemma TwoIncs()
    ensures Val(Inc(Inc(Zero()))) == 2
  {}
}

module NatCounter refines CounterSpec {
  type C = nat
// END SPEC

  function Val(c: C): nat
  {
    0 // TODO
  }

  function Zero(): C
  {
    0 // TODO
  }

  function Inc(c: C): C
  {
    0 // TODO
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Val is the abstraction function: it says which number a stored counter stands for. With
    C = nat, a counter can simply store its own value (R2, and W1 for a Val that computes).
H2. Each body is checked against the ensures CounterSpec gives that function (R2): Zero must
    have value 0, Inc one more than its argument. TwoIncs comes for free from those ensures (R1).
H3. function Val(c: C): nat { c }; then the ensures decide Zero and Inc.
*/
