/* Guide for M004 (Mutual recursion).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/01_specs_lemmas_proof_engineering/M004_mutual_recursion/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M004` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no parity, no % 2).
Assumed: Dafny basics (functions, predicates, lemmas, `requires`/`ensures`, `if`).
*/
module M004Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Tick and Tock call EACH OTHER: Tick(n) = Tock(n - 1) + 1 and Tock(n) = Tick(n - 1) + 1, both 0
  // at 0. Each call goes from n to n - 1, so both count n down to 0, and both equal n.
  function Tick(n: nat): nat { if n == 0 then 0 else Tock(n - 1) + 1 }
  function Tock(n: nat): nat { if n == 0 then 0 else Tick(n - 1) + 1 }

  // Double(n) = 2 * n, one step back at a time.
  function Double(n: nat): nat { if n == 0 then 0 else Double(n - 1) + 2 }

  // ==== Part R ===============================================================================

  // R1 · a mutually recursive group (Ping calls Pong, Pong calls Ping) changes the GOAL LIST: every
  // call inside the group gets a termination goal, and the measure of the caller is compared with
  // the measure of the callee. Dafny's default measure is the parameters in order (here i, n),
  // which does not shrink when i counts UP; `decreases n - i` on every member of the group does.
  // Tick/Tock count DOWN (n to n - 1), so the default already works for them: no clause needed.
  function R1_Ping(i: nat, n: nat): nat
    decreases n - i                   // ◀ R1
  {
    if i >= n then 0 else R1_Pong(i + 1, n) + 1
  }
  function R1_Pong(j: nat, n: nat): nat
    decreases n - j                   // ◀ R1
  {
    if j >= n then 0 else R1_Ping(j + 1, n) + 1
  }

  // A function of a mutual group unfolds like any function, from its definition: Dafny goes a level
  // or two by itself (Tick to Tock to Tick). A fact for every n is out of reach: that needs R3.
  lemma R1_unfold(n: nat)
    requires n >= 2
  {
    // ? assert Tick(n) == Tock(n - 1) + 1;
    // ? assert Tick(n) == Tick(n - 2) + 2;
    // ? assert Tick(n) == n;
  }

  // R2 · `lemma {:induction false}` plus a recursive call changes the CONTEXT. Without the
  // attribute, Dafny tries induction on its own and proves simple lemmas like this one with an
  // empty body (R2_auto). `{:induction false}` turns that off: the lemma now needs an explicit
  // recursive call `L(n - 1);`, which puts the statement at n - 1 (the induction hypothesis) in
  // the context. The call must be on a smaller argument: Dafny checks termination of lemmas too.
  lemma {:induction false} R2_double(n: nat)
    ensures Double(n) == 2 * n
  {
    if n > 0 {
      // ? assert Double(n - 1) == 2 * (n - 1);
      R2_double(n - 1);               // ◀ R2
    }
  }

  // The same statement without the attribute: Dafny's automatic induction proves it alone.
  lemma R2_auto(n: nat)
    ensures Double(n) == 2 * n
  {
  }

  // R3 · mutually recursive lemmas change the CONTEXT. Tick(n) unfolds to Tock(n - 1) + 1, so a
  // fact about Tick at n needs the matching fact about Tock at n - 1, and vice versa. Write two
  // lemmas that call EACH OTHER on n - 1: the call puts the other lemma's ensures at n - 1 in the
  // context. They terminate for the same reason the functions do (n shrinks across the group).
  lemma {:induction false} R3_tick(n: nat)
    ensures Tick(n) == n
  {
    if n > 0 {
      // ? assert Tock(n - 1) == n - 1;
      R3_tock(n - 1);                 // ◀ R3
    }
  }
  lemma {:induction false} R3_tock(n: nat)
    ensures Tock(n) == n
  {
    if n > 0 {
      R3_tick(n - 1);                 // ◀ R3
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: Ping and Pong count i up to n, and both give n - i. The two lemmas call
  // each other on i + 1 (R3), so they need the group's measure `decreases n - i` too (R1).
  lemma {:induction false} W1_ping(i: nat, n: nat)
    requires i <= n
    ensures R1_Ping(i, n) == n - i
    decreases n - i                   // ◀ W1
  {
    if i < n {
      W1_pong(i + 1, n);              // ◀ W1
    }
  }
  lemma {:induction false} W1_pong(j: nat, n: nat)
    requires j <= n
    ensures R1_Pong(j, n) == n - j
    decreases n - j
  {
    if j < n {
      W1_ping(j + 1, n);
    }
  }
}
