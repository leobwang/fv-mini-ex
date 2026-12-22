/* Guide for E135 (Interrupt-disable nesting counter).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is an
    `ensures` line asks the same about the function's body.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E135_irq_disable_nesting/guide.dfy` verifies
    the file as it stands; `tools/guide_sync.py -v dafny E135` runs every experiment and prints
    what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Dafny basics (datatypes and their fields, functions and predicates with
`requires`/`ensures`, lemmas, `nat`), and datatype update `d.(f := e)` (E031).
*/
module E135Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A slot buffer with room for 3 items, shared by a producer and a consumer. Buf(n, full): n is
  // how many items it holds, full the flag the producer reads before it puts one more. Tidy(b),
  // the buffer's invariant: it holds at most 3 items, and the flag is up exactly when it holds 3.
  datatype Buf = Buf(n: nat, full: bool)

  ghost predicate Tidy(b: Buf) { b.n <= 3 && (b.full <==> b.n == 3) }

  // ==== Part R ===============================================================================

  // R1 · a two-field update `b.(n := e1, full := e2)` changes the CONTEXT: the result has n == e1
  // and full == e2, and both e1 and e2 are computed from the OLD b. So a flag that must describe
  // the NEW count is written in terms of the old one: after putting one item in, the count is
  // b.n + 1, and the flag is `b.n + 1 == 3`. Writing `b.n == 3` tests the count before the put.
  lemma R1_TwoFields(b: Buf) {
    // ? assert b.(n := b.n + 1, full := b.n + 1 == 3).full <==> b.n == 2;
    // ? assert b.(n := b.n + 1, full := b.n == 3).full <==> b.n + 1 == 3;
    // ? assert b.(n := b.n + 1, full := b.n == 3).n == b.n + 1;
  }

  // R2 · an invariant-preservation postcondition `ensures Tidy(b) ==> Tidy(F(b))` changes the
  // GOAL: the body is checked assuming Tidy(b), and Tidy (a ghost predicate, not opaque) unfolds
  // on both sides, so the verifier compares the fields of the result with Tidy's body. The
  // hypothesis matters: Tidy of every result is a stronger goal (the probe on the ensures), false
  // here for Buf(5, false). With the hypothesis and `requires !b.full` the count is below 3
  // (the probe in the body), so one more item still fits.
  function R2_Put(b: Buf): Buf
    requires !b.full                    // ◀ R2
    ensures Tidy(b) ==> Tidy(R2_Put(b))
    // ? ensures Tidy(R2_Put(b))
  {
    // ? assert Tidy(b) ==> b.n < 3;
    b.(n := b.n + 1, full := b.n + 1 == 3)
  }

  // R3 · `requires P` on a function changes the CONTEXT inside it and the GOAL LIST outside it.
  // Inside, P is known, so with `requires b.n > 0` the value b.n - 1 is a nat and may be stored in
  // the nat field n. Outside, every application R3_Drop(t), in code or in a spec (an ensures, a
  // lemma, a nested call), must prove P at t. R3_DropOne's ensures applies R3_Drop(b), so the
  // lemma needs the requires as well.
  function R3_Drop(b: Buf): Buf
    requires b.n > 0
  {
    // ? assert b.n - 1 >= 0;
    b.(n := b.n - 1)
  }

  lemma R3_DropOne(b: Buf)
    requires b.n > 0                    // ◀ R3
    ensures R3_Drop(b).n == b.n - 1
  {
    // ? assert R3_Drop(Buf(0, false)).n == 0;
  }
}
