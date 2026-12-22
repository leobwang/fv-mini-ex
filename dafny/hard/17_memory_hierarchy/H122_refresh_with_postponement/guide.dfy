/* Guide for H122 (Refresh within the retention window).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. A step can be one line of a predicate: commenting it out
    removes that clause.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/17_memory_hierarchy/H122_refresh_with_postponement/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H122` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a ring of three stamped slots).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes with update syntax,
sequences, ghost predicates and functions, `if` in a lemma body) and M197 (an induction over a
run with `decreases |ops|`).
*/
module H122Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A token bucket: every step takes one tick of clock, and one token arrives whenever the new
  // clock value is a multiple of 5. Wait does nothing else; Take uses up one token (it needs
  // one). No field counts the tokens taken so far: Spent computes it from the other two.
  datatype Bucket = Bucket(clock: nat, tokens: nat)

  function WaitB(b: Bucket): Bucket
  {
    Bucket(b.clock + 1, b.tokens + (if (b.clock + 1) % 5 == 0 then 1 else 0))
  }

  function TakeB(b: Bucket): Bucket
    requires b.tokens > 0
  {
    Bucket(b.clock + 1, b.tokens - 1 + (if (b.clock + 1) % 5 == 0 then 1 else 0))
  }

  ghost function Spent(b: Bucket): int
  {
    b.clock / 5 - b.tokens
  }

  // A ring of three slots: write number n goes to slot p, which records n as its stamp; then p
  // moves round-robin and n counts up. Spin applies t steps.
  datatype Ring = Ring(n: nat, p: nat, stamp: seq<nat>)

  function StepRing(r: Ring): (r': Ring)
    requires |r.stamp| == 3 && r.p < 3
    ensures |r'.stamp| == 3 && r'.p < 3
  {
    Ring(r.n + 1, (r.p + 1) % 3, r.stamp[r.p := r.n])
  }

  function Spin(r: Ring, t: nat): (r': Ring)
    requires |r.stamp| == 3 && r.p < 3
    ensures |r'.stamp| == 3 && r'.p < 3
    decreases t
  {
    if t == 0 then r else Spin(StepRing(r), t - 1)
  }

  // ==== Part R ===============================================================================

  // R1 · `x / 5` and `x % 5` by a LITERAL divisor change the CONTEXT with no step: the verifier
  // knows 5 * (x / 5) <= x < 5 * (x / 5) + 5, how x / 5 moves when x goes up by one, and how a
  // round-robin pointer (k + 1) % 3 moves. With a SYMBOLIC divisor m it knows much less, which is
  // why the exercise's tREFI and ROWS are constants.
  lemma R1_divmod(x: nat, k: nat, m: nat)
    requires m > 0
  {
    // ? assert 5 * (x / 5) <= x < 5 * (x / 5) + 5;
    // ? assert (x + 1) / 5 == x / 5 + (if (x + 1) % 5 == 0 then 1 else 0);
    // ? assert (k + 1) % 3 == (k % 3 + 1) % 3;
    // ? assert (x + 5 * k) / 5 == x / 5 + k;
    // ? assert (x + 1) / m == x / m + (if (x + 1) % m == 0 then 1 else 0);
    // ? assert (x + m * k) / m == x / m + k;
  }

  // R2 · a derived count, a ghost function of the fields such as Spent, changes the CONTEXT of
  // every lemma that mentions it: it unfolds to its body, so a step's effect on it is known with
  // no step of yours. Take raises Spent by exactly one and Wait keeps it. And because Take needs
  // a token, the clock has already passed one multiple of 5 per token taken, this one included.
  lemma R2_spent(b: Bucket)
    requires b.tokens > 0
  {
    // ? assert Spent(WaitB(b)) == Spent(b);
    // ? assert Spent(TakeB(b)) == Spent(b) + 1;
    // ? assert Spent(b) + 1 <= b.clock / 5;
    // ? assert b.clock >= 5 * (Spent(b) + 1);
    // ? assert Spent(b) >= 0;
  }

  // R3 · a conjunct that ties a pointer to a count, `r.p == r.n % 3`, changes the CONTEXT of the
  // step lemma. The fact about the slots is stated per WRITE NUMBER k (write k went to slot
  // k % 3, whose stamp is at least k), not per slot. A step adds write number n at slot p; the
  // fact for k = n needs p == n % 3, which only the pointer conjunct says. The error points at
  // the per-write line, the one that breaks, not at the missing pointer line.
  ghost predicate Good(r: Ring)
  {
    && |r.stamp| == 3 && r.p < 3
    && r.p == r.n % 3                                                // ◀ R3
    && (forall k :: 0 <= k < r.n ==> r.stamp[k % 3] >= k)
  }

  lemma R3_step(r: Ring)
    requires Good(r)
    ensures Good(StepRing(r))
  {
  }

  // R4 · a witness index inside a forall statement changes the CONTEXT. The goal is per slot j;
  // the known fact is per write number k. The verifier instantiates the fact only at terms it
  // sees, and never invents k. Write k := the most recent write to slot j among the last three
  // (counting on from p), and mention it in an assert: then the fact at k is used. (k may be
  // negative, when slot j was never written; the goal still holds then, since stamps are >= 0.)
  lemma R4_recent(r: Ring)
    requires Good(r)
    ensures forall j :: 0 <= j < 3 ==> r.stamp[j] >= r.n - 3
  {
    forall j | 0 <= j < 3
      ensures r.stamp[j] >= r.n - 3
    {
      var k := r.n - 3 + (j - r.p) % 3;
      // ? assert r.stamp[j] >= r.n - 3;
      assert k % 3 == j;                                             // ◀ R4
    }
  }

  // R5 · an induction along a run that keeps an invariant (M197's R4) changes the CONTEXT: the
  // recursive call gives Good at the end of the shorter run from the NEXT state, so the lemma is
  // stated for every Good state, not just the start. `decreases t` is the measure: the default
  // starts with r, which a step does not make smaller. The R3_step call is not needed here (the
  // verifier reads Good's body and redoes R3's proof), but in a bigger proof it keeps the work
  // in one place.
  lemma {:induction false} R5_spin(r: Ring, t: nat)
    requires Good(r)
    ensures Good(Spin(r, t))
    decreases t                                                      // ◀ R5
  {
    if t > 0 {
      R3_step(r);
      R5_spin(StepRing(r), t - 1);                                   // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R5: from the start ring, after any number of steps, every slot was written within
  // the last three writes. Carry Good along the run (R5, called at the start), then turn it into
  // the per-slot claim at the end (R4).
  lemma W1_start(t: nat)
    ensures var e := Spin(Ring(0, 0, [0, 0, 0]), t); forall j :: 0 <= j < 3 ==> e.stamp[j] >= e.n - 3
  {
    R5_spin(Ring(0, 0, [0, 0, 0]), t);                               // ◀ W1
    R4_recent(Spin(Ring(0, 0, [0, 0, 0]), t));                        // ◀ W1
  }
}
