/* Guide for E061 (Two digits with :-).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` (or `// ◀ Wk`) is the step that entry teaches. Comment it out
    (Cmd+/): the error that the step fixes appears. Uncomment it: the error goes away.
    cheatsheet.md lists, for every step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E061_failure_compatible_result/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E061` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no digits, no strings).
Assumed: Dafny basics (functions with an expression body, datatypes with constructors and the
`.Ctor?` tests, `if … then … else` expressions, `ensures` on a function).
*/
module E061Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Res<T> is a result: Pass(val) carries a value of type T, Fail(code) carries an error code.
  // The three members after the constructors make it FAILURE-COMPATIBLE, so `:-` works on it:
  //   IsFailure()        which values are failures;
  //   PropagateFailure() turns a failure into a failure of ANY result type Res<U> (same code);
  //   Extract()          the value inside a success.
  datatype Res<T> = Pass(val: T) | Fail(code: int) {
    predicate IsFailure() { Fail? }
    function PropagateFailure<U>(): Res<U>
      requires IsFailure()
    { Fail(code) }
    function Extract(): T
      requires !IsFailure()
    { val }
  }

  // Half(n) = Pass(n / 2) when n is even; Fail(n), with the odd number as the code, when it is odd.
  function Half(n: int): Res<int> { if n % 2 == 0 then Pass(n / 2) else Fail(n) }

  // ==== Part R ===============================================================================

  // R1 · `var x :- e; body` in a function body changes the CONTEXT and the result. Dafny reads it
  //   as: if e.IsFailure() then e.PropagateFailure() else (var x := e.Extract(); body).
  // So on a failure the whole expression IS e's failure, passed on unchanged, and `body` is never
  // reached; inside `body` the verifier knows e succeeded and x is its value. Quarter(n) halves n
  // twice; an odd number on the way is the failure that comes out.
  function R1_quarter(n: int): Res<int>
    ensures n % 2 != 0 ==> R1_quarter(n) == Fail(n)
    ensures R1_quarter(n).Pass? ==> 4 * R1_quarter(n).val == n
  {
    // ? assert Half(n).Pass?;
    var h :- Half(n);
    // ? assert n % 2 == 0;
    // ? assert h == n / 2;
    Half(h)
  }

  // R1 (values) · the verifier evaluates such a function on literals by itself: 8 → 4 → 2;
  // 6 → 3, odd, so the second Half fails with code 3; 5 is odd at once.
  lemma R1_values()
  {
    // ? assert R1_quarter(8) == Pass(2);
    // ? assert R1_quarter(6) == Fail(3);
    // ? assert R1_quarter(6) == Fail(6);
    // ? assert R1_quarter(5) == Fail(5);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 twice, in order, with the values unused: `var _ :- e;` is a CHECK (stop with e's
  // failure, or go on). Two checks in a row: the FIRST failure is the result, so the order of the
  // lines decides which code comes out when both fail.
  function W1_both_even(m: int, n: int): Res<int>
    ensures m % 2 != 0 ==> W1_both_even(m, n) == Fail(m)
    ensures m % 2 == 0 && n % 2 != 0 ==> W1_both_even(m, n) == Fail(n)
  {
    var _ :- Half(m);      // ◀ W1
    var _ :- Half(n);      // ◀ W1
    Pass(m + n)
  }
}
