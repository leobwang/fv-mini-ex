/* Guide for M140 (Alternating bit fails over a reordering network).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/12_network_protocols/M140_abp_reordering_counterexample/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M140` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a ping/log exchange).
Assumed: Dafny basics (methods with `ensures`, `assert`, datatypes, sequences, sets,
`ghost predicate`, `exists` and `forall`), and E111's trace mechanics (a step's witness assert,
states as literals, a trace as a sequence literal).
*/
module M140Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A client sends numbered pings; a server logs the number of every ping it serves, but drops a
  // ping whose number equals the LAST number it logged (a duplicate filter with a memory of one).
  // A G holds sent, the number of pings sent so far, the server's log, and net, the set of every
  // message ever sent: sending adds to net, receiving needs the message in net and never removes
  // it. Send has no parameter. Serve names the ping it receives and always answers Pong(n), so
  // GNext hides an `exists m` for it. GTrace(t): t starts at GInit and every two consecutive
  // states are one GNext step apart. NoDup(s): no number occurs twice in s.
  datatype Msg = Ping(n: nat) | Pong(n: nat)
  datatype G = G(sent: nat, log: seq<nat>, net: set<Msg>)

  ghost predicate GInit(g: G) { g == G(0, [], {}) }

  ghost predicate Send(g: G, g': G) {
    g' == g.(sent := g.sent + 1, net := g.net + {Ping(g.sent)})
  }

  ghost predicate Serve(g: G, g': G, m: Msg) {
    && m in g.net
    && m.Ping?
    && g' == g.(log := if |g.log| > 0 && g.log[|g.log| - 1] == m.n then g.log else g.log + [m.n],
                net := g.net + {Pong(m.n)})
  }

  ghost predicate GNext(g: G, g': G) {
    || Send(g, g')
    || (exists m: Msg :: Serve(g, g', m))
  }

  ghost predicate GTrace(t: seq<G>) {
    |t| >= 1 && GInit(t[0]) && forall i :: 0 <= i < |t| - 1 ==> GNext(t[i], t[i + 1])
  }

  ghost predicate NoDup(s: seq<nat>) {
    forall i, j :: 0 <= i < j < |s| ==> s[i] != s[j]
  }

  // ==== Part R ===============================================================================

  // R1 · `assert a[k] != b[k];` changes the CONTEXT. `a <= b` (a is a prefix of b) means
  // |a| <= |b| and a[k] == b[k] at every k < |a|: a `forall`. Refuting it needs one k where it
  // fails, and the verifier does not search for one, even when a and b are known literals. The
  // assert puts the index in, and `!(a <= b)` follows. One case needs no index: a longer than b,
  // where the length part already fails.
  lemma R1_not_prefix(a: seq<int>, b: seq<int>)
    requires a == [1, 2, 1] && b == [1, 2, 3]
    ensures !(a <= b)
  {
    // ? assert a[..2] == b[..2];
    // ? assert !(a <= [1, 2]);
    assert a[2] != b[2];                         // ◀ R1
  }

  // R2 · a message already used as a witness can be the witness again; asserting the step at it
  // changes the CONTEXT: `assert Serve(g, g', Ping(0));` proves the step, hence GNext. Here g has
  // already served Ping(0) once (its log starts with 0). Receiving never removes a message from
  // net, so Ping(0) can be served again at any later point (a duplicate that arrives out of
  // order). The verifier still never picks it for you.
  lemma R2_old_copy()
    ensures GNext(G(2, [0, 1], {Ping(0), Ping(1), Pong(0), Pong(1)}),
                  G(2, [0, 1, 0], {Ping(0), Ping(1), Pong(0), Pong(1)}))
  {
    var g := G(2, [0, 1], {Ping(0), Ping(1), Pong(0), Pong(1)});
    var g' := G(2, [0, 1, 0], {Ping(0), Ping(1), Pong(0), Pong(1)});
    // ? assert Ping(0) in g.net;
    // ? assert GNext(g, g');
    assert Serve(g, g', Ping(0));                // ◀ R2
  }

  // R3 · a step whose update is `if c then e1 else e2` changes the GOAL your literal must meet: on
  // literal states the verifier evaluates c by itself, so `g' == g.(…)` becomes an equality with
  // the one branch c selects, and YOUR literal g' must be that branch's result. There is no step
  // to toggle here: the probes are the experiment. A Serve of Ping(0) right after logging 0 drops
  // the number (g' keeps the log); after logging 0 then 1, the filter has forgotten the 0.
  lemma R3_branch()
  {
    var g := G(1, [0], {Ping(0), Pong(0)});
    var h := G(2, [0, 1], {Ping(0), Ping(1), Pong(0), Pong(1)});
    // ? assert Serve(g, g, Ping(0));
    // ? assert Serve(g, g.(log := [0, 0]), Ping(0));
    // ? assert Serve(h, h, Ping(0));
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R1: a counterexample. "The log never repeats a number" (NoDup) fails: a trace
  // from GInit whose last log has a repeat.
  //   plan the run: when does a filter that remembers one number accept Ping(0) again?
  //   name the states as literals, following Serve's branch (R3);
  //   assert each Serve step at its ping, Ping(0) twice (R2);
  //   refute NoDup at the two positions that hold the same number (R1's idea for a `forall`);
  //   return the states as a sequence literal.
  method W1_repeat() returns (t: seq<G>)
    ensures GTrace(t) && !NoDup(t[|t| - 1].log)
  {
    var g0 := G(0, [], {});
    var g1 := G(1, [], {Ping(0)});
    var g2 := G(2, [], {Ping(0), Ping(1)});
    var g3 := G(2, [0], {Ping(0), Ping(1), Pong(0)});
    var g4 := G(2, [0, 1], {Ping(0), Ping(1), Pong(0), Pong(1)});
    var g5 := G(2, [0, 1, 0], {Ping(0), Ping(1), Pong(0), Pong(1)});
    // ? assert GNext(g1, g2);
    assert Serve(g2, g3, Ping(0));               // ◀ W1
    assert Serve(g3, g4, Ping(1));               // ◀ W1
    assert Serve(g4, g5, Ping(0));               // ◀ W1
    assert g5.log[0] == g5.log[2];               // ◀ W1
    t := [g0, g1, g2, g3, g4, g5];
  }
}
