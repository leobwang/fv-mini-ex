/* Guide for E129 (Verb gating on a queue pair).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is not
    an `assert` is a different line of code on purpose: uncomment it and see which `ensures` breaks.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E129_qp_verb_gating/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E129` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a café, not a queue pair).
Assumed: Dafny basics (methods, `requires`/`ensures`, `if` statements, datatypes, sequences and
`s + [x]`).
*/
module E129Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A café. Its phase is Closed, Setup (staff in, doors shut), Open, or Cleanup (doors shut,
  // staff still in). Cafe(phase, orders, crates): orders are the customers' order ids and crates
  // the supplier's delivery ids, oldest first.
  datatype Phase = Closed | Setup | Open | Cleanup
  datatype Cafe = Cafe(phase: Phase, orders: seq<int>, crates: seq<int>)

  // ==== Part R ===============================================================================

  // R1 · two out-parameters, a flag and a new value, with `ensures ok ==> …` and
  // `ensures !ok ==> …`, change the GOAL LIST: every `ensures` must hold at the end, for both
  // names at once. A clause `ok ==> F` is a goal only on paths where ok is true, so the usual
  // body computes ok, assigns the refusal answer, and changes it under `if ok`. Inside the `if`
  // the verifier knows ok, and so the test ok was computed from. R1_Withdraw: take amt out of a
  // balance only if it is covered.
  method R1_Withdraw(bal: int, amt: int) returns (bal': int, ok: bool)
    ensures ok == (amt <= bal)
    ensures ok ==> bal' == bal - amt
    ensures !ok ==> bal' == bal
  {
    ok := amt <= bal;
    bal' := bal;
    if ok { bal' := bal - amt; }          // ◀ R1
    // ? assert ok ==> amt <= bal;
    // ? assert bal' == bal;
  }

  // R2 · `c.(orders := e)` (datatype update) changes the CONTEXT: the result is c with the field
  // orders replaced by e, and every field not named keeps c's value. So it equals the
  // constructor written out in full, Cafe(c.phase, e, c.crates). `s + [x]` puts x at the END of
  // s (the newest element); `[x] + s` would put it first. R2_AddOrder: queue order x.
  method R2_AddOrder(c: Cafe, x: int) returns (c': Cafe)
    ensures c' == Cafe(c.phase, c.orders + [x], c.crates)
  {
    c' := c;
    c' := c.(orders := c.orders + [x]);   // ◀ R2
    // ? c' := c.(orders := [x] + c.orders);
    // ? assert c'.phase == c.phase && c'.crates == c.crates;
    // ? assert c'.orders[|c'.orders| - 1] == x;
    // ? assert c'.orders[0] == x;
  }

  // R3 · `p in {Setup, Open, Cleanup}` (membership in a set display) changes the CONTEXT: it is
  // the same as p == Setup || p == Open || p == Cleanup. Compiled code may use it (a test on a
  // datatype whose constructors have no fields). Every Phase is exactly one of its four
  // constructors, so the verifier also turns p != Closed into the three-way disjunction.
  // R3_Staffed(p): someone is in the café.
  predicate R3_Staffed(p: Phase) { p in {Setup, Open, Cleanup} }

  lemma R3_NotClosed(p: Phase)
    requires p != Closed                  // ◀ R3
    ensures R3_Staffed(p)
  {
    // ? assert p == Setup || p == Open || p == Cleanup;
    // ? assert p in {Open, Cleanup};
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: take an order only while the café is open. ok is the test (R1); the
  // refusal answer is c itself; under `if ok` the order is appended by an update (R2). The probe
  // is a wrong test written as a set display (R3) that also takes orders during Setup.
  method W1_TakeOrder(c: Cafe, x: int) returns (c': Cafe, ok: bool)
    ensures ok == (c.phase == Open)
    ensures ok ==> c' == c.(orders := c.orders + [x])
    ensures !ok ==> c' == c
  {
    ok := c.phase == Open;
    // ? ok := c.phase in {Setup, Open};
    c' := c;
    if ok { c' := c.(orders := c.orders + [x]); }    // ◀ W1
  }
}
