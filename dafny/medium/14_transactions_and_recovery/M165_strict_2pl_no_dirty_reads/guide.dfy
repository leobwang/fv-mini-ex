/* Guide for M165 (Strict 2PL prevents dirty reads).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/14_transactions_and_recovery/M165_strict_2pl_no_dirty_reads/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M165` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, edit a copy of solution.dfy and run `tools/check-file <copy>`
    (it prints the last 25 lines; `./check -v --scratch <copy>` prints every error).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a tank with a reserve, and
desks with badge holders).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
`match`, maps, `exists`/`forall`).
*/
module M165Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A tank machine (R1). level is the water in the tank, reserve what one Pour adds to it.
  // Pour adds the reserve to the level and, if the result would be negative, records it in
  // alarms. Refill(d) adds d >= 0 to the reserve. TSafe: no alarm was ever recorded.
  datatype Tank = Tank(level: int, reserve: int, alarms: set<int>)
  datatype Act = Pour | Refill(d: nat)

  ghost predicate TNext(p: Tank, p': Tank, a: Act) {
    match a
    case Pour =>
      p' == Tank(p.level + p.reserve, p.reserve,
                 p.alarms + (if p.level + p.reserve < 0 then {p.level + p.reserve} else {}))
    case Refill(d) =>
      p' == p.(reserve := p.reserve + d)
  }

  ghost predicate TStep(p: Tank, p': Tank) {
    exists a: Act :: TNext(p, p', a)
  }

  ghost predicate TSafe(p: Tank) {
    p.alarms == {}
  }

  // Desks (R2, R3, R4, W1). m[j] == c says desk j is taken by badge c. Holder(m, j) reads desk
  // j: Taken(m[j]), or Free. OneDesk(m): no badge holds two desks.
  datatype Seat = Free | Taken(badge: nat)

  function Holder(m: map<nat, nat>, j: nat): Seat {
    if j in m then Taken(m[j]) else Free
  }

  ghost predicate OneDesk(m: map<nat, nat>) {
    forall i: nat, j: nat :: i != j && Holder(m, i).Taken? ==> Holder(m, j) != Holder(m, i)
  }

  // Leave(m, b): badge b gives back every desk it holds.
  function Leave(m: map<nat, nat>, b: nat): map<nat, nat> {
    map j | j in m && m[j] != b :: m[j]
  }

  // ==== Part R ===============================================================================

  // R1 · a conjunct added to an invariant changes the CONTEXT of every step lemma: it is known
  // before the step (requires TInv(p)), and it becomes one more GOAL after it (ensures TInv(p')).
  // TSafe alone is not inductive: a Pour from level 0 with reserve -1 records an alarm, so
  // "TSafe before" does not give "TSafe after". The extra conjuncts rule out the states from which
  // a step breaks TSafe, and must themselves be kept by every step. Each conjunct is on its own
  // line, so it can be commented out.
  ghost predicate TInv(p: Tank) {
    && TSafe(p)
    && p.level >= 0      // ◀ R1
    && p.reserve >= 0    // ◀ R1
  }

  lemma R1_strengthen(p: Tank, p': Tank)
    requires TInv(p) && TStep(p, p')
    ensures TInv(p')
  {
    // ? assert p.level + p.reserve >= 0;
  }

  // R2 · mentioning a term changes the CONTEXT. A `forall` fact (here OneDesk(m), from the
  // requires) has a TRIGGER: a term pattern, here Holder(m, _), that Dafny picks from its body.
  // The fact is used only at terms already in the proof that match the trigger. The goal talks
  // about Holder(Leave(m, b), _) of the new map only, so OneDesk(m) is never used.
  // `var x, y := Holder(m, i), Holder(m, j);` puts the old map's terms in, at the same arguments
  // as the goal, and the fact fires.
  lemma R2_mention(m: map<nat, nat>, b: nat, i: nat, j: nat)
    requires OneDesk(m)
    requires i != j && Holder(Leave(m, b), i).Taken?
    ensures Holder(Leave(m, b), j) != Holder(Leave(m, b), i)
  {
    // ? assert Holder(m, i).Taken?;
    var x, y := Holder(m, i), Holder(m, j);   // ◀ R2
  }

  // R3 · a `forall` statement changes the GOAL: to prove a `forall` (here OneDesk of the new
  // map, unfolded), prove its body for an arbitrary pair i, j that satisfies the range, and the
  // whole `forall` is known after the statement. Written with `ensures Q(i, j) { … }`, the body
  // proves Q(i, j) (W1 and the exercise). When the body is one lemma call, as here, `ensures`
  // may be left out: the statement concludes the callee's ensures. Here the callee is R2's
  // per-pair lemma, so the statement lifts R2 to every pair. Without the statement there is no
  // pair to name, and the goal fails.
  lemma R3_forall(m: map<nat, nat>, b: nat)
    requires OneDesk(m)
    ensures OneDesk(Leave(m, b))
  {
    // ? assert OneDesk(Leave(m, b));
    forall i: nat, j: nat | i != j && Holder(Leave(m, b), i).Taken? { R2_mention(m, b, i, j); }   // ◀ R3
  }

  // R4 · a map comprehension `map j | j in m && m[j] != b :: m[j]` changes the CONTEXT with no
  // step: a desk j is in the result exactly when it is in m and passes the filter, and its value
  // there is m's. So the verifier reads Leave(m, b) by itself, at any desk.
  lemma R4_map_filter(m: map<nat, nat>, b: nat, j: nat)
    requires j in m
  {
    // ? assert m[j] != b ==> j in Leave(m, b) && Leave(m, b)[j] == m[j];
    // ? assert m[j] == b ==> j !in Leave(m, b);
    // ? assert Holder(Leave(m, b), j) == (if m[j] == b then Free else Taken(m[j]));
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R2 on a machine step: a badge takes a free desk, or gives all its desks back.
  // Take(c, k) needs desk k free and badge c holding no desk. OneDesk is kept by either step.
  // There is no case split on the step: one forall statement, whose body mentions the old map's
  // terms at the same pair, covers both, because the verifier unfolds DNext itself.
  datatype DAct = Take(c: nat, k: nat) | GiveBack(c: nat)

  ghost predicate DNext(m: map<nat, nat>, m': map<nat, nat>, a: DAct) {
    match a
    case Take(c, k) =>
      && Holder(m, k) == Free
      && (forall j: nat :: Holder(m, j) != Taken(c))
      && m' == m[k := c]
    case GiveBack(c) =>
      m' == Leave(m, c)
  }

  lemma W1_step(m: map<nat, nat>, m': map<nat, nat>)
    requires OneDesk(m) && (exists a: DAct :: DNext(m, m', a))
    ensures OneDesk(m')
  {
    forall i: nat, j: nat | i != j && Holder(m', i).Taken?
      ensures Holder(m', j) != Holder(m', i)
    {
      var x, y := Holder(m, i), Holder(m, j);   // ◀ W1
    }
  }
}
