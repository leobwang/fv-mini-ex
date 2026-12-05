/* Guide for M223 (Interleaved-addressing reduction step is race-free).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/19_gpu_kernels/M223_interleaved_reduction_race_free/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M223` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a ternary (3-way) reduction step (no Base, no Other, no BLOCK).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, datatypes, sets, `forall` in specs).
*/
module M223Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // N = 90 workers. An Op is (who, cell, store): which worker, which cell, a store or a load.
  // Two Ops Clash when different workers touch the same cell and at least one stores; a set of
  // Ops is Clean when no two of them clash. For a step k >= 1, worker t stores into Lo(k, t) =
  // 3*k*t and loads Hi(k, t) = 3*k*t + k: one step of a 3-way tree. Lo and Hi are opaque, as
  // the exercise's address functions are.
  const N: int := 90

  datatype Op = Op(who: int, cell: int, store: bool)

  predicate Clash(x: Op, y: Op) { x.who != y.who && x.cell == y.cell && (x.store || y.store) }

  ghost predicate Clean(ops: set<Op>) { forall x, y :: x in ops && y in ops ==> !Clash(x, y) }

  opaque function Lo(k: int, t: int): int { 3 * k * t }
  opaque function Hi(k: int, t: int): int { 3 * k * t + k }

  ghost function TernaryStep(k: int): set<Op>
    requires k >= 1
  {
    (set t | 0 <= t < N && Hi(k, t) < N :: Op(t, Lo(k, t), true))
    + (set t | 0 <= t < N && Hi(k, t) < N :: Op(t, Hi(k, t), false))
  }

  // ==== Part R ===============================================================================

  // R1 · `reveal Lo();` changes the CONTEXT. An `opaque function` is a black box: the verifier
  // knows its signature and nothing about its body, not even on literals. After `reveal Lo();`
  // the body is known on every path below it, so Lo(k, t) == 3 * k * t, and the linear-looking
  // fact "3*k*t == 3*k*u with k >= 1 gives t == u" then needs no further step.
  lemma R1_reveal(k: int, t: int, u: int)
    requires k >= 1 && Lo(k, t) == Lo(k, u)
    ensures t == u
  {
    // ? assert Lo(1, 2) == 6;
    reveal Lo();                                  // ◀ R1
    // ? assert Lo(k, t) == 3 * k * t;
  }

  // R2 · `assert e == k * (f);` (factoring) changes the CONTEXT. A product of two variables
  // (k * t) is nonlinear: the verifier treats it almost as an unknown, and on a goal like the one
  // below it searches until it runs out of resource. Asserting the difference in factored form
  // (k times a linear expression) gives it a shape it can finish: here k * (3 * (t - u)) == k
  // would need 3 * (t - u) == 1, which is linear and false.
  lemma R2_factor(k: int, t: int, u: int)
    requires k >= 1
    ensures 3 * k * t != 3 * k * u + k
  {
    // ? assert 3 * (t - u) != 1;
    assert 3 * k * t - 3 * k * u == k * (3 * (t - u));   // ◀ R2
  }

  // R3 · `forall t, u | P(t, u) ensures Q(t, u) { L(t, u); }` changes the CONTEXT. A lemma call
  // L(k, t, u) gives its fact for ONE pair (t, u). The forall statement proves Q for an
  // arbitrary pair (the body runs once, on fresh t and u), and afterwards `forall t, u ::
  // P(t, u) ==> Q(t, u)` is known. The verifier then uses it at every pair of terms Lo(k, _)
  // that comes up later, including pairs it invents itself.
  lemma R3_lift(k: int)
    requires k >= 1
    ensures forall t, u :: Lo(k, t) == Lo(k, u) ==> t == u
  {
    forall t, u | Lo(k, t) == Lo(k, u) ensures t == u { R1_reveal(k, t, u); }   // ◀ R3
  }

  // R4 · a hypothesis `x in (set t | R(t) :: F(t))` changes the CONTEXT: the verifier knows that
  // some t with R(t) gave x == F(t), so it knows x's fields in terms of that t. What it does not
  // know is anything about the opaque address in it: comparing it with another address needs an
  // address fact (R1–R3). No step: every probe is either known or unknown.
  lemma R4_member(k: int, x: Op)
    requires k >= 1
    requires x in (set t | 0 <= t < N && Hi(k, t) < N :: Op(t, Lo(k, t), true))
  {
    // ? assert x.store;
    // ? assert 0 <= x.who < N;
    // ? assert x.cell == Lo(k, x.who);
    // ? assert x.cell != Hi(k, x.who);
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R1, R3 + R2: the ternary step is Clean. Two different workers clash only if a
  // store address equals another store address (ruled out by: Lo is injective, R1 lifted by R3)
  // or a store address equals a load address (ruled out by: Lo(k, t) != Hi(k, u), R2 lifted by
  // R3, with Lo and Hi revealed). With both facts in the context, the verifier splits the
  // set-comprehension cases (R4) by itself.
  lemma W1_ternary_clean(k: int)
    requires k >= 1
    ensures Clean(TernaryStep(k))
  {
    forall t, u | Lo(k, t) == Lo(k, u) ensures t == u { R1_reveal(k, t, u); }   // ◀ W1
    forall t, u ensures Lo(k, t) != Hi(k, u) { reveal Lo(), Hi(); R2_factor(k, t, u); }   // ◀ W1
  }
}
