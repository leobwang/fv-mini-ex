// M106 | A timer over a replaceable clock | 8-12 min | replaceable module, replaces, loop over an interface, bv8
// GOAL
//   Clock is a replaceable module: a placeholder for a cycle counter, given only by contracts. A
//   device state d : Dev counts clock cycles. Ok(d) is the device's invariant, Boot() its state at
//   power-on, Read(d) the number of cycles counted so far and Tick(d) its state one cycle later.
//   Timer imports Clock and is verified against those contracts alone. Its frozen ghost function
//   Ticks(d, n) is d ticked n times. Write Timer's method WaitUntil(d, deadline), where deadline
//   is a cycle number: tick until the count reaches deadline and return the new state d'; if the
//   count is already at or past deadline, return d itself. The third ensures pins d' exactly:
//   d ticked deadline - Read(d) times, or 0 times.
//   Tcnt8 replaces Clock in the whole program with a real counter, Dev(lo, wraps), like an 8-bit
//   timer register (an AVR's TCNT0) with an overflow count kept in software: lo is the register
//   (a bv8, so lo + 1 wraps from 255 to 0) and wraps counts how often lo has wrapped, kept by the
//   driver in a signed int. The count is Read(d) = wraps * 256 + lo. Write Tcnt8's Ok, Boot, Read
//   and Tick so that Clock's contracts hold of them. Bench reads the registers through Tcnt8 and
//   pins the representation with two frozen {} lemmas: Registers (a few states) and FullCount
//   (the count equation in every state that is Ok).
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · WaitUntil
  1. Timer imports the placeholder Clock by name: it knows Clock's contracts and nothing of
     Tcnt8's bodies, so every fact about Read and Tick comes from an ensures.                 R1
  2. If the count is already at or past deadline, the ensures ask for d itself (Ticks(d, 0)
     is d): return d before any Tick. Otherwise tick in a loop while Read(d') < deadline.     W1
  3. Three invariants, in this order. First the device's invariant on d': Read and Tick require
     it, and the guard and the next invariants apply Read to d'. Then the bound that deadline
     sets on Read(d'); with the negated guard it gives Read(d') == deadline. Then the state
     itself: d' is d ticked as many times as the count has gone up since d.              R3, R6, W1
  4. No decreases clause: Dafny guesses deadline - Clock.Read(d') from the guard, and Tick's
     ensures says that each pass raises Read(d') by one. The same guess is why the number of
     ticks Read(d') - Read(d) is a nat with no invariant of yours (R4's probe).               R4
  Checkpoints. The empty body: four errors, three "a postcondition could not be proved on this
  return path" (one per ensures) and "out-parameter 'd'', which is subject to
  definite-assignment rules, might be uninitialized at this return point". Without the first
  invariant: two errors, "function precondition could not be proved" (related location:
  requires Ok(d) in Clock), one at the bound and one at the third invariant; the guard and the
  Tick call are not reported, because a failed check is assumed once it is reported. The first
  invariant last instead of first: the same two errors. Without the bound: one postcondition
  error, at the second ensures. Without the third invariant: one postcondition error, at the
  third ensures. Without the early return: one error, "this loop invariant could not be proved
  on entry", at the bound.
*/

// BEGIN SPEC
replaceable module Clock {
  type Dev

  ghost predicate Ok(d: Dev)

  function Boot(): Dev
    ensures Ok(Boot())
    ensures Read(Boot()) == 0

  function Read(d: Dev): nat
    requires Ok(d)

  function Tick(d: Dev): Dev
    requires Ok(d)
    ensures Ok(Tick(d))
    ensures Read(Tick(d)) == Read(d) + 1
}

module Timer {
  import Clock

  ghost function Ticks(d: Clock.Dev, n: nat): Clock.Dev
    requires Clock.Ok(d)
    ensures Clock.Ok(Ticks(d, n))
    ensures Clock.Read(Ticks(d, n)) == Clock.Read(d) + n
  {
    if n == 0 then d else Clock.Tick(Ticks(d, n - 1))
  }

  method WaitUntil(d: Clock.Dev, deadline: nat) returns (d': Clock.Dev)
    requires Clock.Ok(d)
    ensures Clock.Ok(d')
    ensures Clock.Read(d') == if Clock.Read(d) >= deadline then Clock.Read(d) else deadline
    ensures d' == Ticks(d, if Clock.Read(d) >= deadline then 0 else deadline - Clock.Read(d))
  {
// END SPEC
    d' := d;
    if Clock.Read(d) >= deadline {
      return;
    }
    while Clock.Read(d') < deadline
      invariant Clock.Ok(d')
      invariant Clock.Read(d') <= deadline
      invariant d' == Ticks(d, Clock.Read(d') - Clock.Read(d))
    {
      d' := Clock.Tick(d');
    }
  }
}

/* SKELETON · Ok
  Tcnt8 replaces Clock: each declaration below repeats Clock's signature with Clock's parameter
  names, and each ensures Clock gives it is a goal for its body, checked here. Each requires
  Clock gives it is known in its body.                                                        R2
  1. Ok is the invariant Read needs: Read returns a nat, and wraps is an int. Say when the
     count wraps * 256 + lo cannot be negative. Boot must satisfy it and Tick keep it.         R2
  Checkpoints. The stub true (the other bodies written): one error, "value does not satisfy
  the subset constraints of 'nat'", at Read's body. Ok false: one postcondition error, at
  Boot's body (related locations: ensures Ok(Boot()) in Clock, and false).
*/

// BEGIN SPEC
module Tcnt8 replaces Clock {
  datatype Dev = Dev(lo: bv8, wraps: int)

  ghost predicate Ok(d: Dev)
// END SPEC
  {
    d.wraps >= 0
  }

/* SKELETON · Boot
  1. The state at power-on: nothing counted yet. Clock's two ensures for Boot are its goals,
     and Bench.Registers pins the registers.                                                  R2
  Checkpoint. The stub Dev(1, 0) (the other bodies written): one error, "a postcondition could
  not be proved on this return path", at Boot's body (related location: Read(Boot()) == 0 in
  Clock). Bench is not reported: see the Traps in cheatsheet.md.
*/

// BEGIN SPEC
  function Boot(): Dev
// END SPEC
  {
    Dev(0, 0)
  }

/* SKELETON · Read
  1. The full count wraps * 256 + lo. lo is a bv8 and the count an int: convert lo first. The
     requires Ok(d) from Clock is known here, and it is what makes the result a nat.        R5, R2
  Checkpoints. The stub 0 (the other bodies written): two errors, none at Read:
  "a postcondition could not be proved on this return path" at Tick's body (related location:
  Read(Tick(d)) == Read(d) + 1) and at FullCount in Bench. Read has no ensures of its own, so it
  is checked only through Boot, Tick and Bench. Without the conversion: rejected before
  verification, "type of right argument to + (bv8) must agree with the result type (int)".
*/

// BEGIN SPEC
  function Read(d: Dev): nat
// END SPEC
  {
    d.wraps * 256 + d.lo as int
  }

/* SKELETON · Tick
  1. One cycle: lo + 1 already wraps from 255 to 0 (bv8 arithmetic), and wraps goes up by one
     exactly when lo wraps. No assert is needed.                                              R5
  Checkpoint. The stub d, or a Tick that never changes wraps: one error, "a postcondition could
  not be proved on this return path", at Tick's body (related location: Read(Tick(d)) ==
  Read(d) + 1).
*/

// BEGIN SPEC
  function Tick(d: Dev): Dev
// END SPEC
  {
    Dev(d.lo + 1, if d.lo == 255 then d.wraps + 1 else d.wraps)
  }
}

// BEGIN SPEC
module Bench {
  import T = Tcnt8

  lemma Registers()
    ensures T.Boot() == T.Dev(0, 0)
    ensures T.Tick(T.Dev(7, 3)) == T.Dev(8, 3)
    ensures T.Tick(T.Dev(255, 3)) == T.Dev(0, 4)
    ensures T.Ok(T.Dev(5, 2)) && T.Read(T.Dev(5, 2)) == 517
  {}

  lemma FullCount(d: T.Dev)
    requires T.Ok(d)
    ensures T.Read(d) == d.wraps * 256 + d.lo as int
  {}
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. WaitUntil is the guide's W1 plus one case: W1 starts from at most k flips, WaitUntil may
    start past deadline (R3, R4, R6, W1). In Tcnt8 every body is one line: Clock's ensures and
    Bench are the tests (R2), and the bv8 register needs R5.
H2. WaitUntil: return early when Clock.Read(d) >= deadline; then loop with three invariants,
    Clock.Ok(d') first (R3), a bound on Clock.Read(d'), and d' as a Ticks of d (R6). Ok: the
    int wraps must not be negative. Read: convert lo with `as int` (R5). Tick: let bv8 do the
    wrap of lo; only wraps needs an if.
H3. invariant Clock.Ok(d')  invariant Clock.Read(d') <= deadline
    invariant d' == Ticks(d, Clock.Read(d') - Clock.Read(d))
    Ok: d.wraps >= 0
*/
