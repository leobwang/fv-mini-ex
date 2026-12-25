// M013 | Result and :- | 10-15 min | failure-compatible type, :- (elephant operator)
// GOAL
//   Make Result failure-compatible (add the three members), implement SafeDiv, then write
//   DivTwice with :- so failures propagate automatically. The check does not see the three members
//   or the :- in DivTwice: a conditional on b and c passes too.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · Result
  The hole is the member block of Result: a { ... } block right after the constructors (the TODO
  line), as Outcome's in the guide.
  1. predicate IsFailure(): true exactly for the Failure values.                              R1
  2. function PropagateFailure<U>(): Result<U>, with requires IsFailure(): a Failure of the
     new type U carrying the same error message.                                              R2
  3. function Extract(): T, with requires !IsFailure(): the value.                           R1
  Checkpoints. Without the block: "member IsFailure does not exist in Result<int>, in :-
  statement" at each :- line of DivTwice. Without the requires of step 2: "destructor 'error'
  can only be applied to datatype values constructed by 'Failure'"; without that of step 3: the
  same error for 'value' and 'Success'.
*/

// BEGIN SPEC
datatype Result<T> = Success(value: T) | Failure(error: string)
// END SPEC
  // the member block (the TODO line of problem.dfy)
{
  predicate IsFailure() { Failure? }
  function PropagateFailure<U>(): Result<U> requires IsFailure() { Failure(error) }
  function Extract(): T requires !IsFailure() { value }
}

/* SKELETON · SafeDiv
  1. If b == 0: return a Failure at once (any message).                                      R3
  2. Otherwise return Success(a / b). After the early return, b != 0 is known here, as in W1. R3
  Checkpoint. Without step 1: one error, "possible division by zero", at return Success(a / b).
*/

// BEGIN SPEC
method SafeDiv(a: int, b: int) returns (r: Result<int>)
  ensures b == 0 <==> r.Failure?
  ensures r.Success? ==> r.value == a / b
// END SPEC
{
  if b == 0 { return Failure("division by zero"); }
  return Success(a / b);
}

/* SKELETON · DivTwice
  1. Divide a by b with a :- call of SafeDiv, naming the quotient. If SafeDiv fails, DivTwice
     returns that failure at once (a return path where the ensures must hold).               R4
  2. Divide that quotient by c with a second :- call, as in W2.                              R4
  3. Return Success of the second quotient.                                                  R3
  SafeDiv's ensures are all the verifier knows about each call, and they are enough: no assert
  is needed.
  Checkpoints. Without step 3: "a postcondition could not be proved on this return path", once
  for each ensures, and "out-parameter 'r' ... might be uninitialized at this return point".
  Step 2 written with := instead of :- : "incorrect argument type for datatype constructor
  parameter 'value' (expected int, found Result<int>)" at the return: := gives the whole Result.
*/

// BEGIN SPEC
method DivTwice(a: int, b: int, c: int) returns (r: Result<int>)
  ensures r.Failure? <==> b == 0 || c == 0
  ensures r.Success? ==> r.value == (a / b) / c
// END SPEC
{
  var x :- SafeDiv(a, b);
  var y :- SafeDiv(x, c);
  return Success(y);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The member block goes right after the constructors (on the TODO line), shaped like Outcome's
    in the guide (R1, R2); use Failure? and the field names value and error. SafeDiv checks b
    first and returns early (R3, W1).
H2. DivTwice: two :- calls, the second on the value the first produced (R4, W2), then return
    Success of the second value (R3). Each :- adds a return path; SafeDiv's ensures make
    DivTwice's iff hold on every path.
H3. function PropagateFailure<U>(): Result<U> requires IsFailure() { Failure(error) }
    var x :- SafeDiv(a, b);
*/
