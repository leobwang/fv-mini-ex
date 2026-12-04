/* Guide for H077 (Chain replication refines a register).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/11_distributed_protocols/H077_chain_replication_register/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H077` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no servers, no messages, no
registers).
Assumed: M127 and M129 (a protocol as a ghost state machine, an invariant and its obligations, an
abstraction function with `requires Inv(s)` and a spec step as the goal), E108 (behaviors),
E109 (counterexamples to induction), and Dafny basics (lemmas, datatypes, sequences, slices).
*/
module H077Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Bookmarks in one long log: pos[i] is how far reader i has read. Desc(pos): every reader is at
  // most as far as the reader before it (each entry is at most the one before).
  ghost predicate Desc(pos: seq<nat>)
  {
    forall i :: 0 < i < |pos| ==> pos[i] <= pos[i - 1]
  }

  // A toy labelled machine, for W2 and W3: a meter M(lo, hi) with lo <= hi. An observer sees
  // only the gap hi - lo. Put(d) raises hi by d; Look(v) reads the gap; Shift raises both ends
  // by 1, which the observer cannot see. Its spec machine is one number g, the gap.
  datatype Act = Put(d: nat) | Look(v: int) | Shift
  datatype M = M(lo: int, hi: int)

  ghost predicate Start(m: M) { m == M(0, 0) }

  ghost predicate Move(m: M, m': M, a: Act)
  {
    match a
    case Put(d) => m' == m.(hi := m.hi + d)
    case Look(v) => v == m.hi - m.lo && m' == m
    case Shift => m' == M(m.lo + 1, m.hi + 1)
  }

  ghost predicate IsRun(r: seq<M>, acts: seq<Act>)
  {
    && |r| == |acts| + 1
    && Start(r[0])
    && (forall i :: 0 <= i < |acts| ==> Move(r[i], r[i + 1], acts[i]))
  }

  ghost predicate Ok(m: M) { m.lo <= m.hi }

  // Gap(m) counts the units from lo up to hi one at a time. It is recursive, so facts about it
  // need induction (GapIs), as facts about the exercise's chain do.
  ghost function Gap(m: M): nat
    requires Ok(m)
    decreases m.hi - m.lo
  {
    if m.lo == m.hi then 0 else 1 + Gap(m.(lo := m.lo + 1))
  }

  lemma {:induction false} GapIs(m: M)
    requires Ok(m)
    ensures Gap(m) == m.hi - m.lo
    decreases m.hi - m.lo
  {
    if m.lo < m.hi {
      GapIs(m.(lo := m.lo + 1));
    }
  }

  ghost predicate SpecMove(g: nat, g': nat, a: Act)
  {
    match a
    case Put(d) => g' == g + d
    case Look(v) => v == g && g' == g
    case Shift => g' == g
  }

  ghost predicate IsSpecRun(g: seq<nat>, acts: seq<Act>)
  {
    && |g| == |acts| + 1
    && g[0] == 0
    && (forall i :: 0 <= i < |acts| ==> SpecMove(g[i], g[i + 1], acts[i]))
  }

  // Given: a move keeps Ok and is a spec move with its label (the exercise's RefinesStep).
  lemma MoveOk(m: M, m': M, a: Act)
    requires Ok(m) && Move(m, m', a)
    ensures Ok(m') && SpecMove(Gap(m), Gap(m'), a)
  {
    GapIs(m);
    GapIs(m');
  }

  // ==== Part R ===============================================================================

  // R1 · `a <= b` on sequences (a is a prefix of b) changes the CONTEXT: |a| <= |b| and
  // a[k] == b[k] for every k < |a| are known, and prefix is transitive with no step. Extending a
  // prefix by one element, a + [x] <= b, needs exactly the next element of b to be x.
  lemma R1_prefix(a: seq<int>, b: seq<int>, c: seq<int>, k: nat)
    requires a <= b && b <= c && k < |a|
  {
    // ? assert |a| <= |c|;
    // ? assert a[k] == c[k];
    // ? assert a <= c;
    // ? assert b <= a;
  }

  lemma R1_extend(a: seq<int>, b: seq<int>, x: int)
    requires a <= b               // ◀ R1
    requires |a| < |b| && b[|a|] == x
    ensures a + [x] <= b
  {
  }

  // R2 · a recursive lemma call at j - 1 changes the CONTEXT: the lemma's ensures at j - 1 is
  // known (the induction hypothesis). Desc says each entry is at most its neighbour; that every
  // entry is at most the FIRST needs induction along the index. {:induction false} turns off
  // Dafny's own induction, so the call is the only source of the hypothesis.
  lemma {:induction false} R2_first(pos: seq<nat>, j: nat)
    requires Desc(pos) && j < |pos|
    ensures pos[j] <= pos[0]
  {
    if j > 0 {
      // ? assert pos[j] <= pos[j - 1];
      // ? assert pos[j - 1] <= pos[0];
      R2_first(pos, j - 1);       // ◀ R2
    }
  }

  // R3 · a lemma call inside a function body, `L(x); e`, changes the CONTEXT for e: L's ensures
  // is known while e is checked. An index or a slice in e must be in range, and when that needs
  // induction, a lemma supplies it. Here pos[0] < |log| is given; the index is the LAST reader's
  // position.
  ghost function R3_lastSeen(pos: seq<nat>, log: seq<int>): int
    requires Desc(pos) && |pos| > 0 && pos[0] < |log|
  {
    R2_first(pos, |pos| - 1);     // ◀ R3
    log[pos[|pos| - 1]]
  }

  // R4 · `forall j | R(j) ensures Q(j) { L(j); }` changes the CONTEXT: it proves Q(j) for an
  // arbitrary j, with the body's lemma call at that j, and afterwards forall j :: R(j) ==> Q(j)
  // is known. One lemma call becomes a fact about every index.
  lemma R4_all(pos: seq<nat>)
    requires Desc(pos) && |pos| > 0
    ensures forall j :: 0 <= j < |pos| ==> pos[j] <= pos[0]
  {
    // ? assert pos[|pos| - 1] <= pos[0];
    forall j | 0 <= j < |pos| ensures pos[j] <= pos[0] {
      R2_first(pos, j);           // ◀ R4
    }
  }

  // R5 · `seq(n, j requires 0 <= j < n => F(j))` changes the CONTEXT: afterwards the length n
  // and every element are known. The lambda's body is checked with the facts known before the
  // line, so a function with a requires (Room needs p <= top) can be used inside it when a
  // forall fact (R4) supplies that requires at every j.
  ghost function Room(top: nat, p: nat): nat
    requires p <= top
  {
    top - p
  }

  lemma R5_build(pos: seq<nat>) returns (room: seq<nat>)
    requires Desc(pos) && |pos| > 0
    ensures |room| == |pos| && room[0] == 0
  {
    R4_all(pos);                  // ◀ R5
    room := seq(|pos|, j requires 0 <= j < |pos| => Room(pos[0], pos[j]));
    // ? assert room[|pos| - 1] == pos[0] - pos[|pos| - 1];
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: a slice of an append. Unread(pos, log) is what the last reader has not read
  // yet: a slice, well-formed by R3's move. When the log grows by v, the unread part grows by
  // v. (log + [v])[p..] == log[p..] + [v] is automatic, but only when p <= |log| is known, and
  // the definition of Unread does not export that: call R2's lemma again.
  ghost function Unread(pos: seq<nat>, log: seq<int>): seq<int>
    requires Desc(pos) && |pos| > 0 && pos[0] <= |log|
  {
    R2_first(pos, |pos| - 1);
    log[pos[|pos| - 1]..]
  }

  lemma W1_append(pos: seq<nat>, log: seq<int>, v: int)
    requires Desc(pos) && |pos| > 0 && pos[0] <= |log|
    ensures Unread(pos, log + [v]) == Unread(pos, log) + [v]
  {
    // ? assert pos[|pos| - 1] <= |log|;
    R2_first(pos, |pos| - 1);     // ◀ W1
  }

  // W2 · R2 along a run: Ok holds at every state of a run of the meter. Induction on the index:
  // the recursive call gives Ok one state earlier, and the move from there keeps it with no
  // further step (the verifier unfolds Move by the label).
  lemma {:induction false} W2_runOk(r: seq<M>, acts: seq<Act>, i: nat)
    requires IsRun(r, acts) && i < |r|
    ensures Ok(r[i])
  {
    if i > 0 {
      W2_runOk(r, acts, i - 1);   // ◀ W2
    }
  }

  // W3 · R4 + R5 + W2: every run of the meter is a run of its spec with the same labels. The
  // spec run is Gap at every state: first Ok everywhere (R4 with W2), then the seq (R5), then
  // each spec step (R4 with the given MoveOk).
  lemma W3_refines(r: seq<M>, acts: seq<Act>) returns (g: seq<nat>)
    requires IsRun(r, acts)
    ensures IsSpecRun(g, acts)
  {
    forall i | 0 <= i < |r| ensures Ok(r[i]) { W2_runOk(r, acts, i); }   // ◀ W3
    g := seq(|r|, i requires 0 <= i < |r| => Gap(r[i]));
    forall i | 0 <= i < |acts| ensures SpecMove(g[i], g[i + 1], acts[i]) { MoveOk(r[i], r[i + 1], acts[i]); }   // ◀ W3
  }
}
