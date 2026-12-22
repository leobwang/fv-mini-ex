/* Guide for M205 (Single-bank DRAM timing).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. A step can be one line of a predicate or one `requires`:
    commenting it out removes that clause.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/17_memory_hierarchy/M205_dram_bank_timing/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M205` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a pump controller).
Assumed: Dafny basics (functions, lemmas, methods, `requires`/`ensures`, datatypes with update
syntax, sequences, `if` and `match` statements, ghost predicates).
*/
module M205Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A pump logs its events with a cycle stamp. Rule: a Start must come at least REST cycles after
  // EVERY earlier Stop, and every event comes after every earlier one (one event per cycle).
  // After(log, e): e may follow log. Good(log): every event may follow the events before it; like
  // most recursive predicates on sequences it peels off the LAST element.
  const REST := 3

  datatype Ev = Start | Stop
  datatype Stamp = Stamp(at: nat, ev: Ev)

  ghost predicate After(log: seq<Stamp>, e: Stamp)
  {
    && (forall i :: 0 <= i < |log| ==> log[i].at < e.at)
    && (forall i :: 0 <= i < |log| && log[i].ev == Stop && e.ev == Start ==> e.at >= log[i].at + REST)
  }

  ghost predicate Good(log: seq<Stamp>)
    decreases |log|
  {
    log == [] || (Good(log[..|log| - 1]) && After(log[..|log| - 1], log[|log| - 1]))
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive predicate on `log + [e]` changes the CONTEXT with no step: the verifier knows
  // (log + [e])[..|log|] == log, so Good(log + [e]) unfolds ONE level, to Good(log) && After(log, e).
  // To extend a good log you need Good(log) itself, and After for the new event. Two levels
  // (log + [e, e]) do not unfold by themselves.
  lemma R1_append(log: seq<Stamp>, e: Stamp)
  {
    // ? assert (log + [e])[..|log|] == log;
    // ? assert Good(log + [e]) == (Good(log) && After(log, e));
    // ? assert Good(log + [e, e]) ==> Good(log);
  }

  // R2 · a bound line `forall i :: … log[i].ev == Stop ==> log[i].at <= stop` changes the CONTEXT:
  // one comparison with the number stop now covers EVERY earlier Stop. After asks about every
  // earlier event; with a bound line per rule, t >= stop + REST answers for all of them at once.
  lemma R2_bound(log: seq<Stamp>, stop: nat, last: nat, t: nat)
    requires forall i :: 0 <= i < |log| ==> log[i].at <= last                        // ◀ R2
    requires forall i :: 0 <= i < |log| && log[i].ev == Stop ==> log[i].at <= stop    // ◀ R2
    requires t > last && t >= stop + REST
    ensures After(log, Stamp(t, Start))
  {
    // ? assert forall i :: 0 <= i < |log| && log[i].ev == Stop ==> t >= log[i].at + REST;
  }

  // R3 · a witness line `exists i :: 0 <= i < |log| && log[i] == Stamp(stop, Stop)` changes the
  // CONTEXT: a Stop at cycle stop IS in the log. That is what "no earlier cycle works" needs: a
  // cycle u < stop + REST breaks the rule against that one Stop. A bound line alone (R3_alone)
  // says every Stop is at or before stop, which allows no Stop at all.
  lemma R3_witness(log: seq<Stamp>, stop: nat, u: nat)
    requires exists i :: 0 <= i < |log| && log[i] == Stamp(stop, Stop)               // ◀ R3
    requires u < stop + REST
    ensures !After(log, Stamp(u, Start))
  {
  }

  lemma R3_alone(log: seq<Stamp>, stop: nat, u: nat)
    requires forall i :: 0 <= i < |log| && log[i].ev == Stop ==> log[i].at <= stop
    requires u < stop + REST
  {
    // ? assert !After(log, Stamp(u, Start));
  }

  // R4 · a `ghost` field in a datatype changes the GOAL LIST: compiled code may build and update
  // it (constructor, `d.(f := v)`), and the verifier tracks its value, but compiled code may not
  // READ it into a compiled value: that is rejected before verification ("a ghost field is allowed
  // only in specification contexts"). Pump keeps two registers and a ghost log of its events.
  datatype Pump = Pump(stop: nat, last: nat, ghost log: seq<Stamp>)

  method R4_record(p: Pump, t: nat) returns (q: Pump)
    ensures q.stop == t && q.log == p.log + [Stamp(t, Stop)]
  {
    q := p.(stop := t);
    q := q.(log := q.log + [Stamp(t, Stop)]);                                        // ◀ R4
    // ? q := q.(last := |p.log|);
  }

  // R5 · asserting the one-level unfolding changes the GOAL: a failing Good(log + [e]) names
  // only Good's body as the related location; `assert After(log, e);` fails instead with the
  // related location on the RULE of After that does not hold. Here nothing bounds the earlier
  // Stops, so the REST rule is the one that fails. (Probes only: both are meant to fail.)
  lemma R5_sharpen(log: seq<Stamp>, last: nat, t: nat)
    requires Good(log)
    requires forall i :: 0 <= i < |log| ==> log[i].at <= last
    requires t > last
  {
    // ? assert Good(log + [Stamp(t, Start)]);
    // ? assert After(log, Stamp(t, Start));
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: a pump controller. W1_Ok says the registers summarize the ghost log:
  // the log is good (R1: extending it needs that), two bound lines (R2: the new event fits every
  // earlier one), and a witness line (R3: no earlier cycle fits). W1_start issues a Start at the
  // first cycle after last that the rule allows (a running maximum, E128) and appends it to the
  // ghost log (R4). Its body has no proof steps: only W1_Ok makes it verify.
  ghost predicate W1_Ok(p: Pump)
  {
    && Good(p.log)                                                                     // ◀ W1
    && (forall i :: 0 <= i < |p.log| ==> p.log[i].at <= p.last)                        // ◀ W1
    && (forall i :: 0 <= i < |p.log| && p.log[i].ev == Stop ==> p.log[i].at <= p.stop) // ◀ W1
    && (exists i :: 0 <= i < |p.log| && p.log[i] == Stamp(p.stop, Stop))               // ◀ W1
  }

  method W1_start(p: Pump) returns (q: Pump, t: nat)
    requires W1_Ok(p)
    ensures q.log == p.log + [Stamp(t, Start)]
    ensures Good(q.log) && W1_Ok(q)
    ensures forall u: nat :: p.last < u < t ==> !Good(p.log + [Stamp(u, Start)])
  {
    t := p.last + 1;
    if t < p.stop + REST { t := p.stop + REST; }
    q := Pump(p.stop, t, p.log + [Stamp(t, Start)]);
  }
}
