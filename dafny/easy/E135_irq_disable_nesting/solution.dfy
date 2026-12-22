// E135 | Interrupt-disable nesting counter | 1-3 min | datatype update, function requires, nat subtraction, invariant preservation, interrupts, xv6 push_off/pop_off
// GOAL
//   A CPU keeps a nesting depth of interrupt-disable calls, as xv6's push_off/pop_off do (the
//   named subset: xv6-riscv push_off/pop_off, with interrupts on outside every critical section).
//   Irq(depth, enabled): depth is how many disables are still outstanding (xv6's noff), enabled
//   whether interrupts are on. Ok(i), the invariant, says interrupts are on exactly when no
//   disable is outstanding. Write Disable(i) (push_off: interrupts off, depth one more) and
//   Enable(i) (pop_off: depth one less, interrupts back on only when the depth returns to 0; xv6
//   panics on a pop_off at depth 0, hence the requires). The ensures pin the new depth and say
//   that each function keeps Ok (safety only: Ok holds in every state that Disable and Enable
//   reach from Irq(0, true)). The frozen lemma Nesting is a concrete test: disable, disable,
//   enable leaves interrupts off, and one more enable gives back Irq(0, true). It follows from
//   the ensures, so it needs nothing from you.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Disable
  1. The body is one update of i that sets both fields; each right-hand side reads the OLD i.  R1
  2. depth: one more than i.depth (the first ensures). enabled: what Ok says about the NEW
     depth. Ok(i) is the hypothesis of the second ensures: the verifier assumes it, unfolds Ok
     on both sides and proves Ok of your result.                                              R2
  Checkpoints. The stub i: "a postcondition could not be proved on this return path", related
  location the depth ensures. Only depth updated (i.(depth := i.depth + 1)): the same error,
  related locations the Ok ensures and the body of Ok.
*/

// BEGIN SPEC
datatype Irq = Irq(depth: nat, enabled: bool)

ghost predicate Ok(i: Irq) { i.enabled <==> i.depth == 0 }

function Disable(i: Irq): Irq
  ensures Disable(i).depth == i.depth + 1
  ensures Ok(i) ==> Ok(Disable(i))
// END SPEC
{
  i.(depth := i.depth + 1, enabled := false)
}

/* SKELETON · Enable
  1. The requires i.depth > 0 is known in the body, so i.depth - 1 is a nat: no step needed.  R3
  2. One update of i, both right-hand sides from the OLD i: depth one less; enabled true
     exactly when the NEW depth is 0, written in terms of i.depth.                           R1, R2
  3. Nothing to write in Nesting. Each Enable call there must meet the requires; Disable's and
     Enable's depth ensures supply depth > 0 for it.                                         R3
  Checkpoints. enabled := true (interrupts on after every pop_off): "a postcondition could not
  be proved on this return path", related locations the Ok ensures and the body of Ok. Testing
  the OLD depth (enabled := i.depth == 0): the same error.
*/

// BEGIN SPEC
function Enable(i: Irq): Irq
  requires i.depth > 0
  ensures Enable(i).depth == i.depth - 1
  ensures Ok(i) ==> Ok(Enable(i))
// END SPEC
{
  i.(depth := i.depth - 1, enabled := i.depth == 1)
}

// BEGIN SPEC
lemma Nesting()
  ensures !Enable(Disable(Disable(Irq(0, true)))).enabled
  ensures Enable(Enable(Disable(Disable(Irq(0, true))))) == Irq(0, true)
{}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each body is one update i.(depth := …, enabled := …) (R1). The depth part is the first
    ensures; the enabled part is whatever makes Ok true of the result.
H2. Ok says enabled <==> depth == 0, about the NEW depth. Both right-hand sides of an update
    read the old i (R1), so write the new depth in terms of i.depth. Enable's requires makes
    i.depth - 1 a nat (R3).
H3. Disable: i.(depth := i.depth + 1, enabled := false). Enable: depth := i.depth - 1, and
    enabled compares that new depth with 0.
*/
