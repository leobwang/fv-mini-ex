/* Guide for M196 (Limit up-limit down bands and pause).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/16_trading_systems_and_ledgers/M196_luld_price_bands/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M196` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a help-desk ticket log, not a
quote stream).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` and `while` loops with
invariants, datatypes with `d.C?` and fields, sequences).
*/
module M196Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A help desk logs its tickets in arrival order. A ticket Tk(t, urgent) arrived at minute t.
  // Mark is a "maybe an index": Unset, or At(pos) for a position in the log.
  // Hot(s, k, h): every ticket from position k to position h, BOTH ends included, is urgent (an
  // urgent streak). Alarm(s, h): some urgent streak ending at h has lasted at least D minutes,
  // measured from its first ticket. InOrder(s): the minutes never go down along the log, stated
  // for every pair of positions.
  datatype Tk = Tk(t: nat, urgent: bool)
  datatype Mark = Unset | At(pos: nat)
  const D: int := 10

  predicate Hot(s: seq<Tk>, k: int, h: int)
    requires 0 <= k <= h < |s|
  {
    forall j :: k <= j <= h ==> s[j].urgent
  }

  ghost predicate Alarm(s: seq<Tk>, h: int)
    requires 0 <= h < |s|
  {
    exists k :: 0 <= k <= h && Hot(s, k, h) && s[h].t - s[k].t >= D
  }

  predicate InOrder(s: seq<Tk>) {
    forall a, b :: 0 <= a < b < |s| ==> s[a].t <= s[b].t
  }

  // ==== Part R ===============================================================================

  // R1 · a LATCH, a Mark written once and then kept, changes the CONTEXT. Reading m.pos adds the
  // goal m.At? (the probe fails: the field exists only on At). Invariants about it are guarded,
  // `m.At? ==> …`. To keep the FIRST urgent position, the write is guarded by m.Unset?: without
  // the guard every later urgent ticket moves the mark, and "no urgent ticket before m.pos" is
  // not maintained. (The guard is on its own line so that you can comment it out.)
  method R1_first(s: seq<Tk>) returns (m: Mark)
    ensures m.At? ==> m.pos < |s| && s[m.pos].urgent
    ensures forall h :: 0 <= h < |s| && s[h].urgent ==> m.At? && m.pos <= h
  {
    m := Unset;
    for i := 0 to |s|
      invariant m.At? ==> m.pos < i && s[m.pos].urgent
      invariant forall h :: 0 <= h < i && s[h].urgent ==> m.At? && m.pos <= h
    {
      // ? assert m.pos < i;
      if s[i].urgent
        && m.Unset?     // ◀ R1
      {
        m := At(i);
      }
    }
  }

  // R2 · an output sequence built by `ok := ok + [b];` changes the CONTEXT: afterwards ok is one
  // longer and ends with b, and its earlier entries are unchanged. The invariant |ok| == i is what
  // makes ok[k] a legal index in the per-entry invariant, and it gives the length ensures.
  method R2_flags(s: seq<Tk>) returns (ok: seq<bool>)
    ensures |ok| == |s|
    ensures forall k :: 0 <= k < |s| ==> (ok[k] <==> s[k].urgent)
  {
    ok := [];
    for i := 0 to |s|
      invariant |ok| == i      // ◀ R2
      invariant forall k :: 0 <= k < i ==> (ok[k] <==> s[k].urgent)
    {
      ok := ok + [s[i].urgent];
      // ? assert ok[i] == s[i].urgent;
    }
  }

  // R3 · `{:trigger}` on a quantifier whose only term has arithmetic changes the CONTEXT. Dafny
  // never picks a trigger that contains arithmetic such as i - 1. In
  // `forall j :: 0 <= j < i ==> !Hot(s, j, i - 1)` the only candidate is Hot(s, j, i - 1), so
  // there is no trigger: a warning (the probe), which the checker counts as an error. Name it
  // yourself, `forall j {:trigger Hot(s, j, i - 1)} :: …`: the fact is then used at every j for
  // which a term Hot(s, j, i - 1) appears, here the one in the ensures. The probe IS the trigger
  // experiment: the same requires with only {:trigger …} taken out (the warning). Turning the
  // step off removes the whole fact, so it shows only that the proof uses it.
  lemma R3_prev(s: seq<Tk>, i: int, k: int)
    requires 0 <= k < i <= |s|
    requires forall j {:trigger Hot(s, j, i - 1)} :: 0 <= j < i ==> !Hot(s, j, i - 1)   // ◀ R3
    // ? requires forall j :: 0 <= j < i ==> !Hot(s, j, i - 1)
    ensures !Hot(s, k, i - 1)
  {
  }

  // R4 · `forall j | R(j) { L(j); }` (a forall statement with one lemma call) changes the CONTEXT:
  // it adds L's ensures for EVERY j in the range at once. Here L is R4_one, "a streak up to i is
  // a streak up to i - 1"; it needs no proof (both sides unfold). It is still needed: the known
  // fact is about Hot(s, j, i - 1), the goal is about Hot(s, j, i), and the verifier never
  // links the two for a j it has not been shown (the probe fails). The forall statement's
  // conclusion is triggered on Hot(s, j, i), so it fires on the goal's own term.
  lemma R4_one(s: seq<Tk>, j: int, i: int)
    requires 0 <= j < i < |s|
    ensures Hot(s, j, i) ==> Hot(s, j, i - 1)
  {
  }

  lemma R4_shrink(s: seq<Tk>, i: int)
    requires 0 < i < |s|
    requires forall j {:trigger Hot(s, j, i - 1)} :: 0 <= j < i ==> !Hot(s, j, i - 1)
    ensures forall j :: 0 <= j < i ==> !Hot(s, j, i)
  {
    // ? assert !Hot(s, 0, i);
    forall j | 0 <= j < i { R4_one(s, j, i); }   // ◀ R4
  }

  // R5 · an `exists` goal needs a WITNESS TERM in the proof. Alarm(s, h) is an exists over the
  // start k of a streak. The verifier never invents k: it tries only terms already present that
  // fit the body (a Hot(s, k, h) or an s[k]). Here the tickets m .. h are urgent and every one
  // before h arrived at least D minutes before ticket h, so k = m works; but no term names m
  // as a start, so the probe fails. Asserting Hot(s, m, h) puts the witness in, and the exists
  // follows. When an invariant or requires already mentions Hot(s, m, h) or s[m], no step is
  // needed.
  lemma R5_witness(s: seq<Tk>, m: int, h: int)
    requires 0 <= m < h < |s|
    requires forall j :: m <= j <= h ==> s[j].urgent
    requires forall j :: m <= j < h ==> s[j].t + D <= s[h].t
    ensures Alarm(s, h)
  {
    // ? assert Alarm(s, h);
    assert Hot(s, m, h);   // ◀ R5
  }

  // R6 · the all-pairs order on time changes the CONTEXT: for ANY two positions a < b whose terms
  // s[a], s[b] appear, s[a].t <= s[b].t is known with no step. That is the earliest-start
  // argument: if m is the first start of a streak ending at h, every other start k is at or
  // after m, so its streak is no longer than m's, and m's length decides the alarm.
  lemma R6_earliest(s: seq<Tk>, m: int, h: int)
    requires InOrder(s)        // ◀ R6
    requires 0 <= m <= h < |s|
    requires forall k :: 0 <= k < m ==> !Hot(s, k, h)
    requires s[h].t - s[m].t < D
    ensures !Alarm(s, h)
  {
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3 + R4: follow the start of the CURRENT urgent streak, one ticket at a time.
  // After position i - 1, m is At(the first position of the streak ending at i - 1), or Unset
  // when ticket i - 1 is not urgent. Two invariants: m starts a streak up to i - 1, and no
  // streak up to i - 1 starts before m (R3's trigger). Each pass first links the streaks up to
  // i with those up to i - 1 (R4); then a non-urgent ticket clears m and an urgent one sets m
  // only if m is Unset (R1's guard: the streak keeps its first ticket).
  method W1_streak(s: seq<Tk>) returns (m: Mark)
    requires |s| > 0
    ensures m.At? ==> m.pos < |s| && Hot(s, m.pos, |s| - 1)
    ensures forall k {:trigger Hot(s, k, |s| - 1)} :: 0 <= k < |s| && Hot(s, k, |s| - 1) ==> m.At? && m.pos <= k
  {
    m := Unset;
    var i := 0;
    while i < |s|
      invariant i <= |s|
      invariant m.At? ==> m.pos < i && Hot(s, m.pos, i - 1)       // ◀ W1
      invariant forall k {:trigger Hot(s, k, i - 1)} :: 0 <= k < i && Hot(s, k, i - 1) ==> m.At? && m.pos <= k   // ◀ W1
    {
      forall k | 0 <= k < i { R4_one(s, k, i); }   // ◀ W1
      if !s[i].urgent {
        m := Unset;
      } else if m.Unset? {
        m := At(i);
      }
      i := i + 1;
    }
  }

  // W2 · R5 + R6: what W1's two facts are good for. If m is the earliest start of a streak
  // ending at h, the alarm at h is exactly "m is set and its streak has lasted D". Here the
  // second requires mentions Hot(s, m.pos, h), which is R5's witness, so that direction needs
  // no step; the other direction is R6's argument.
  lemma W2_alarm(s: seq<Tk>, m: Mark, h: int)
    requires InOrder(s)      // ◀ W2
    requires 0 <= h < |s|
    requires m.At? ==> m.pos <= h && Hot(s, m.pos, h)
    requires forall k :: 0 <= k <= h && Hot(s, k, h) ==> m.At? && m.pos <= k
    ensures Alarm(s, h) <==> (m.At? && s[h].t - s[m.pos].t >= D)
  {
  }
}
