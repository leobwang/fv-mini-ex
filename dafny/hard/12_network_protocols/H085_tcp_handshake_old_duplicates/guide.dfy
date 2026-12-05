/* Guide for H085 (Handshake rejects old duplicate SYNs).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/12_network_protocols/H085_tcp_handshake_old_duplicates/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H085` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no hosts, no segments, no
network).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
sets, `exists`/`forall`), and the topic's state machines (Init, one predicate per step, Next as
their disjunction, IsTrace).
*/
module H085Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Three counters. Grow adds 1 to z; PassZ copies z into y; PassY copies y into x. The property we
  // want: x is never negative.
  datatype Tri = Tri(x: int, y: int, z: int)

  ghost predicate Grow(t: Tri, t': Tri)  { t' == t.(z := t.z + 1) }
  ghost predicate PassZ(t: Tri, t': Tri) { t' == t.(y := t.z) }
  ghost predicate PassY(t: Tri, t': Tri) { t' == t.(x := t.y) }

  ghost predicate TriNext(t: Tri, t': Tri)
  {
    Grow(t, t') || PassZ(t, t') || PassY(t, t')
  }

  // A run of the counters: starts at Tri(0, 0, 0), one TriNext step between neighbours.
  ghost predicate TriRun(r: seq<Tri>)
  {
    |r| >= 1 && r[0] == Tri(0, 0, 0) && forall k :: 0 <= k < |r| - 1 ==> TriNext(r[k], r[k + 1])
  }

  // A raffle drum. top is the highest ticket number drawn so far, used is the set of every number
  // drawn. Draw(n) draws a number above top.
  datatype Drum = Drum(top: int, used: set<int>)

  ghost predicate Draw(d: Drum, d': Drum, n: int)
  {
    n > d.top && d' == Drum(n, d.used + {n})
  }

  // A padlock with a generation number gen. Arm(n) moves it to a higher generation and arms it;
  // Disarm disarms it. While disarmed, Slip drops a spare key for the NEXT generation, gen + 1,
  // into the box keys.
  datatype Lock = Lock(gen: int, armed: bool, keys: set<int>)

  ghost predicate Arm(l: Lock, l': Lock, n: int) { !l.armed && n > l.gen && l' == Lock(n, true, l.keys) }
  ghost predicate Disarm(l: Lock, l': Lock)      { l.armed && l' == l.(armed := false) }
  ghost predicate Slip(l: Lock, l': Lock)        { !l.armed && l' == l.(keys := l.keys + {l.gen + 1}) }

  ghost predicate LockNext(l: Lock, l': Lock)
  {
    (exists n: int :: Arm(l, l', n)) || Disarm(l, l') || Slip(l, l')
  }

  // ==== Part R ===============================================================================

  // R1 · a strengthening conjunct changes the CONTEXT and the GOAL of the step lemma: the lemma
  // may assume it of the old state (context), and must prove it again of the new one (goal).
  // "x >= 0" alone holds on every run but is not inductive: from Tri(0, -1, 0), which no run
  // reaches, PassY makes x negative (the probe: a counterexample to induction). The error's
  // related location names the conjunct that broke. The fix is a fact about the OLD state that
  // rules the bad state out, here "y >= 0". That fact must itself be kept by every step, and it is
  // not: PassZ needs "z >= 0" too. A chain: each new conjunct can need one of its own.
  ghost predicate TriInv(t: Tri)
  {
    && t.x >= 0    // what we want
    && t.y >= 0    // ◀ R1
    && t.z >= 0    // ◀ R1
  }

  lemma R1_strengthen(t: Tri, t': Tri)
    requires TriInv(t) && TriNext(t, t')
    ensures TriInv(t')
  {
    // ? assert PassY(Tri(0, -1, 0), Tri(-1, -1, 0));
  }

  // R2 · a bound "every number in the set is at most the counter" changes the CONTEXT: a number
  // above the counter is then different from every number in the set, so a fresh draw cannot be
  // confused with an old one. The counter only grows and each new number becomes the counter, so
  // the bound is kept. Without it, the verifier knows n > top but nothing relates top to used.
  ghost predicate DrumInv(d: Drum)
  {
    && d.top >= 0
    && (forall k :: k in d.used ==> k <= d.top)   // ◀ R2
  }

  lemma R2_fresh(d: Drum, d': Drum, n: int)
    requires DrumInv(d) && Draw(d, d', n)
    ensures n !in d.used
    ensures DrumInv(d')
  {
    // ? assert n > d.top;
  }

  // R3 · a guard on a conjunct, `mode ==> fact`, changes the GOAL: the fact must be proved only in
  // that mode. Slip, allowed only while disarmed, breaks "every key is at most gen" (the probe), so
  // that fact is stated only while armed. Arming then has to re-establish it, which the unguarded,
  // weaker bound "every key is at most gen + 1" makes possible: Arm moves gen up by at least 1.
  ghost predicate LockInv(l: Lock)
  {
    && (forall k :: k in l.keys ==> k <= l.gen + 1)   // ◀ R3
    && (
      l.armed ==>                                     // ◀ R3
      forall k :: k in l.keys ==> k <= l.gen)
  }

  lemma R3_guard(l: Lock, l': Lock)
    requires LockInv(l) && LockNext(l, l')
    ensures LockInv(l')
  {
    // ? assert Slip(Lock(3, false, {}), Lock(3, false, {4}));
  }

  // R4 · a recursive lemma call on an index changes the CONTEXT: R4_at(b, k - 1) is the induction
  // hypothesis, the fact at k - 1, from which one more link (the requires at k - 1) gives the fact
  // at k. {:induction false} turns off Dafny's own induction, so the call is the whole proof.
  lemma {:induction false} R4_at(b: seq<int>, k: int)
    requires |b| >= 1 && b[0] >= 0
    requires forall j :: 0 <= j < |b| - 1 ==> b[j] <= b[j + 1]
    requires 0 <= k < |b|
    ensures b[k] >= 0
  {
    if k > 0 {
      // ? assert b[k - 1] <= b[k];
      R4_at(b, k - 1);   // ◀ R4
    }
  }

  // R5 · `forall k | 0 <= k < |b| ensures F(k) { … }` changes the CONTEXT: its body proves F(k)
  // for an arbitrary k in range (here by calling R4_at at k), and afterwards
  // `forall k :: 0 <= k < |b| ==> F(k)` is known. This is the shape of "every index of a run".
  lemma {:induction false} R5_all(b: seq<int>)
    requires |b| >= 1 && b[0] >= 0
    requires forall j :: 0 <= j < |b| - 1 ==> b[j] <= b[j + 1]
    ensures forall k :: 0 <= k < |b| ==> b[k] >= 0
  {
    forall k | 0 <= k < |b| ensures b[k] >= 0 {
      R4_at(b, k);   // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R4 + R5: every state of a run of the counters has x >= 0. W1_at is R4 over the
  // states of a run: the induction hypothesis at k - 1 gives TriInv(r[k - 1]), and TriRun links
  // r[k - 1] to r[k] by TriNext. The step lemma R1_strengthen at that pair would finish it, but
  // the call is not needed (the probe). Not because Dafny reads R1_strengthen's body (a call adds
  // only its ensures): without the call, the verifier proves TriInv(r[k]) from TriInv(r[k - 1])
  // and TriNext(r[k - 1], r[k]) on its own, the same proof that lets R1_strengthen verify with an
  // empty body. With a step lemma that needs a proof, the call is needed. W1_run is R5.
  lemma {:induction false} W1_at(r: seq<Tri>, k: int)
    requires TriRun(r) && 0 <= k < |r|
    ensures TriInv(r[k])
  {
    if k > 0 {
      W1_at(r, k - 1);              // ◀ W1
      // ? R1_strengthen(r[k - 1], r[k]);
    }
  }

  lemma {:induction false} W1_run(r: seq<Tri>)
    requires TriRun(r)
    ensures forall k :: 0 <= k < |r| ==> r[k].x >= 0
  {
    forall k | 0 <= k < |r| ensures r[k].x >= 0 {
      W1_at(r, k);                  // ◀ W1
    }
  }
}
