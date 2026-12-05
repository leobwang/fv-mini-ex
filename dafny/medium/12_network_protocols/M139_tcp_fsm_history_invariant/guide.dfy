/* Guide for M139 (TCP connection FSM keeps its history straight).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/12_network_protocols/M139_tcp_fsm_history_invariant/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M139` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no TCP states, no segments).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, `match`, `if`, sequences and slices `s[1..]`).
*/
module M139Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A vending machine as a transition function. GMode is where it is, GEv what happens to it. G
  // carries the mode and two ghost history flags: coin (a coin went in during this sale) and
  // pushed (the button was pressed during this sale). GStep is total: a pair the match does not
  // list leaves g unchanged. A new sale (Coin from Idle) and a refund start with fresh flags.
  // GRun feeds the events to GStep one at a time, first event first.
  datatype GMode = Idle | Paid | Vending
  datatype GEv = Coin | Push | Done | Refund
  datatype G = G(m: GMode, ghost coin: bool, ghost pushed: bool)

  const GStart := G(Idle, false, false)

  function GStep(g: G, e: GEv): G
  {
    match (g.m, e)
    case (Idle, Coin)    => G(Paid, true, false)
    case (Paid, Push)    => g.(m := Vending, pushed := true)
    case (Paid, Refund)  => G(Idle, false, false)
    case (Vending, Done) => g.(m := Idle)
    case _               => g
  }

  function GRun(g: G, es: seq<GEv>): G
    decreases |es|
  {
    if |es| == 0 then g else GRun(GStep(g, es[0]), es[1..])
  }

  // GSafe: while vending, a coin went in. True after every run from GStart (R4), but one GStep
  // from an arbitrary state does not keep it (R2).
  ghost predicate GSafe(g: G)
  {
    g.m == Vending ==> g.coin
  }

  // ==== Part R ===============================================================================

  // R1 · a function defined by `match (g.m, e)` changes the CONTEXT wherever GStep(g, e) appears:
  // Dafny unfolds it at a symbolic g and e and splits the pair into the listed cases plus the
  // catch-all, so a lemma about one step needs no body when its facts suffice. A flag the arc
  // does not set keeps its old value, so what holds after the step depends on what held before:
  // the step from Paid to Vending sets pushed, not coin.
  lemma R1_step(g: G, e: GEv)
    requires g.m == Paid
    requires g.coin                         // ◀ R1
    ensures GSafe(GStep(g, e))
  {
    // ? assert GStep(g, Push).m == Vending;
    // ? assert GStep(g, Push).coin == g.coin;
  }

  // R2 · strengthening a property changes the GOAL LIST of the one-step lemma: "P(g) ==>
  // P(GStep(g, e))" must hold from EVERY state with P, reachable or not. GSafe alone fails from
  // Paid with no coin. Adding the fact the predecessor state needs (a conjunct per mode) makes
  // the predicate inductive: the hypothesis is stronger, and so is what must be re-proved.
  ghost predicate R2_inv(g: G)
  {
    && (g.m == Vending ==> g.coin)
    && (g.m == Paid ==> g.coin)             // ◀ R2
  }

  lemma R2_keep(g: G, e: GEv)
    requires R2_inv(g)
    ensures R2_inv(GStep(g, e))
  {
    // ? assert forall h: G :: GSafe(h) ==> GSafe(GStep(h, e));
  }

  // R3 · a left fold changes the CONTEXT as follows: GRun(g, es) unfolds to
  // GRun(GStep(g, es[0]), es[1..]), a run of the REST from a DIFFERENT start state. It does not
  // unfold to "the run of all but the last event, then one step": that is a lemma of its own.
  lemma R3_peel(g: G, es: seq<GEv>)
    requires |es| > 0
  {
    // ? assert GRun(g, es) == GRun(GStep(g, es[0]), es[1..]);
    // ? assert GRun(g, es) == GStep(GRun(g, es[..|es| - 1]), es[|es| - 1]);
  }

  // R4 · a generalized helper lemma changes the CONTEXT of the induction: its hypothesis holds of
  // every state with R2_inv, so the recursive call may pass the state after the first event (R3).
  // A lemma about GStart alone would have a hypothesis about GRun(GStart, es[1..]), which is not
  // the run that happens. `{:induction false}` keeps Dafny from finding the call itself, and
  // `decreases |es|` replaces the default measure (g, es), whose first component does not shrink.
  lemma {:induction false} R4_run(g: G, es: seq<GEv>)
    requires R2_inv(g)
    ensures R2_inv(GRun(g, es))
    decreases |es|                          // ◀ R4
  {
    if |es| > 0 {
      R4_run(GStep(g, es[0]), es[1..]);     // ◀ R4
    }
  }

  lemma R4_start(es: seq<GEv>)
    ensures GSafe(GRun(GStart, es))
  {
    R4_run(GStart, es);                     // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: a kettle. It is filled (Off to Ready), switched on (Heating), clicks
  // off when boiled (Boiled), and poured (back to Off, empty). The ghost flag filled records the
  // filling. KSafe: a boiled kettle was filled. Work backwards: Boiled is entered only from
  // Heating, which is entered only from Ready, so both need the fact too (R1, R2). Then the
  // generalized run lemma (R3, R4), used at the start.
  datatype KMode = Off | Ready | Heating | Boiled
  datatype KEv = Fill | Switch | Click | Pour
  datatype K = K(m: KMode, ghost filled: bool)

  function KStep(k: K, e: KEv): K
  {
    match (k.m, e)
    case (Off, Fill)      => K(Ready, true)
    case (Ready, Switch)  => k.(m := Heating)
    case (Heating, Click) => k.(m := Boiled)
    case (Boiled, Pour)   => K(Off, false)
    case _                => k
  }

  function KRun(k: K, es: seq<KEv>): K
    decreases |es|
  {
    if |es| == 0 then k else KRun(KStep(k, es[0]), es[1..])
  }

  ghost predicate W1_inv(k: K)
  {
    && (k.m == Boiled ==> k.filled)
    && (k.m == Heating ==> k.filled)        // ◀ W1
    && (k.m == Ready ==> k.filled)          // ◀ W1
  }

  lemma {:induction false} W1_run(k: K, es: seq<KEv>)
    requires W1_inv(k)
    ensures W1_inv(KRun(k, es))
    decreases |es|
  {
    if |es| > 0 {
      W1_run(KStep(k, es[0]), es[1..]);     // ◀ W1
    }
  }

  lemma W1_start(es: seq<KEv>)
    ensures KRun(K(Off, false), es).m == Boiled ==> KRun(K(Off, false), es).filled
  {
    W1_run(K(Off, false), es);              // ◀ W1
  }
}
