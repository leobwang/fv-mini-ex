/* Guide for M246 (Pipe: in order, EOF, EPIPE).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/20_processes_and_scheduling/M246_pipe_in_order_eof_epipe/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M246` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on a property of a different shape (a history that only grows, between
two points of a run, not an invariant at one point).
Assumed: Dafny basics (datatypes and update syntax `d.(f := v)`, ghost predicates, lemmas,
recursive lemma calls, sequences and slices `s[..k]`, `s[k..]`).
*/
module M246Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A tip jar as a state machine. coins is what the jar holds now. Three ghost fields are
  // bookkeeping for the proof only (code cannot read them): dropped and taken count every coin
  // ever put in and taken out, and slips lists the amount of every drop, oldest first. Two
  // steps: Drop(n) puts n > 0 coins in (and writes a slip); Take(n) takes 0 < n <= coins out.
  // JNext is "some step", and JTrace(t) is a run: t[0] satisfies JInit and every two neighbours
  // are one JNext step apart. The safety property is Fair: nobody has taken more than was put
  // in. JInv is Fair plus the history equation that ties the counters to the coins.
  datatype Jar = Jar(coins: nat, ghost dropped: nat, ghost taken: nat, ghost slips: seq<nat>)

  ghost predicate JInit(j: Jar) { j == Jar(0, 0, 0, []) }
  ghost predicate Drop(j: Jar, j': Jar, n: nat)
  {
    n > 0 && j' == j.(coins := j.coins + n, dropped := j.dropped + n, slips := j.slips + [n])
  }
  ghost predicate Take(j: Jar, j': Jar, n: nat)
  {
    0 < n <= j.coins && j' == j.(coins := j.coins - n, taken := j.taken + n)
  }
  ghost predicate JNext(j: Jar, j': Jar) { (exists n :: Drop(j, j', n)) || (exists n :: Take(j, j', n)) }
  ghost predicate JTrace(t: seq<Jar>)
  {
    |t| > 0 && JInit(t[0]) && forall i :: 0 <= i < |t| - 1 ==> JNext(t[i], t[i + 1])
  }
  ghost predicate Fair(j: Jar) { j.taken <= j.dropped }
  ghost predicate JInv(j: Jar) { Fair(j) && j.taken + j.coins == j.dropped }

  // ==== Part R ===============================================================================

  // R1 · a history equation changes the CONTEXT. Fair alone is not kept by a step: Take from a
  // jar whose coins were never dropped (coins 5, dropped 0) would take more than was put in. No
  // run reaches that state, but Fair does not say so. The ghost counters record the past; the
  // equation "taken + coins == dropped" says where every dropped coin is now (taken out, or
  // still in the jar), and then every step keeps Fair. Dafny splits JNext into its steps and
  // names the hidden n of each by itself. When the equation is missing, the error's related
  // location is Fair's body: the property a step BROKE, not the fact that is missing.
  lemma R1_strengthen(j: Jar, j': Jar)
    requires Fair(j) && JNext(j, j')
    requires j.taken + j.coins == j.dropped     // ◀ R1
    ensures Fair(j')
  {
    // ? assert j.coins <= j.dropped;
    // ? assert j'.taken + j'.coins == j'.dropped;
    // ? assert j.coins == 0;
  }

  // R2 · `a <= b` on sequences (a is a prefix of b) changes the GOAL: it means |a| <= |b| and
  // a == b[..|a|]. Prefix facts that follow from `+` and slices are automatic: a <= a + c, and a
  // buffer cut at m and glued back is the buffer. The other direction is not: from a <= b, Dafny
  // never invents the rest c with b == a + c. Name it: the rest is b[|a|..].
  lemma R2_rest(a: seq<int>, b: seq<int>, m: nat)
    requires a <= b && m <= |b|
    ensures exists c :: b == a + c
  {
    // ? assert a == b[..|a|];
    // ? assert a <= a + [7];
    // ? assert b[..m] + b[m..] == b;
    // ? assert (a + b[..m]) + b[m..] == a + b;
    assert b == a + b[|a|..];                   // ◀ R2
  }

  // R3 · a recursive call on k - 1 changes the CONTEXT: it is the induction hypothesis, JInv at
  // t[k - 1]. JTrace already links t[k - 1] to t[k] by JNext, so with the hypothesis Dafny checks
  // the last step by itself (R1's argument). At k == 0, JInit gives JInv with no step. Dafny does
  // not do this induction on its own: without the call, each conjunct of JInv fails.
  lemma R3_trace(t: seq<Jar>, k: nat)
    requires JTrace(t) && k < |t|
    ensures JInv(t[k])
  {
    if k > 0 {
      // ? assert JNext(t[k - 1], t[k]);
      R3_trace(t, k - 1);                       // ◀ R3
    }
  }

  // R4 · `forall k | R(k) { L(k); }` changes the CONTEXT: L's ensures at every k in R becomes
  // known, here JInv at every index, and JInv gives Fair. The body is a single lemma call, so the
  // statement needs no `ensures`.
  lemma R4_all(t: seq<Jar>)
    requires JTrace(t)
    ensures forall k :: 0 <= k < |t| ==> Fair(t[k])
  {
    forall k | 0 <= k < |t| {
      R3_trace(t, k);                           // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 for a history that only grows: along a run, the slips at an earlier index are
  // a prefix of the slips at a later one. Induction on the later index j (R3), stopping at i;
  // prefix is transitive and `s <= s + [n]` is automatic (R2), so the last step needs nothing.
  lemma W1_grows(t: seq<Jar>, i: nat, j: nat)
    requires JTrace(t) && i <= j < |t|
    ensures t[i].slips <= t[j].slips
  {
    if i < j {
      // ? assert t[j - 1].slips <= t[j].slips;
      W1_grows(t, i, j - 1);                    // ◀ W1
    }
  }
}
