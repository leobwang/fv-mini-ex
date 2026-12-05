/* Guide for E111 (Three-way handshake trace).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E111_tcp_handshake_trace/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E111` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a ping/pong exchange).
Assumed: Dafny basics (methods with `ensures`, `assert`, datatypes, sequences, sets,
`ghost predicate`, `exists` and `forall`).
*/
module E111Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A ping/pong exchange over a set network. A client sends Ping(7); a server answers every Ping(n)
  // it receives with Pong(n) and counts the pings it served; the client is done once it hears a
  // Pong. A G holds the client's phase, the server's count and net, the set of every message ever
  // sent: sending adds to net, receiving needs the message in net and never removes it.
  // Send has no parameter. Serve and Hear name the message they receive, so GNext, "some step
  // leads from g to g'", hides an `exists m` for each of them. GTrace(t): t starts at GInit and
  // every two consecutive states are one GNext step apart.
  datatype Msg = Ping(n: nat) | Pong(n: nat)
  datatype Phase = Idle | Waiting | Done
  datatype G = G(cli: Phase, served: nat, net: set<Msg>)

  ghost predicate GInit(g: G) { g == G(Idle, 0, {}) }

  ghost predicate Send(g: G, g': G) {
    g.cli == Idle && g' == g.(cli := Waiting, net := g.net + {Ping(7)})
  }

  ghost predicate Serve(g: G, g': G, m: Msg) {
    m in g.net && m.Ping? && g' == g.(served := g.served + 1, net := g.net + {Pong(m.n)})
  }

  ghost predicate Hear(g: G, g': G, m: Msg) {
    m in g.net && m.Pong? && g.cli == Waiting && g' == g.(cli := Done)
  }

  ghost predicate GNext(g: G, g': G) {
    || Send(g, g')
    || (exists m :: Serve(g, g', m))
    || (exists m :: Hear(g, g', m))
  }

  ghost predicate GTrace(t: seq<G>) {
    |t| >= 1 && GInit(t[0]) && forall i :: 0 <= i < |t| - 1 ==> GNext(t[i], t[i + 1])
  }

  // ==== Part R ===============================================================================

  // R1 · `assert Step(g, g', m);` at the concrete message changes the CONTEXT. GNext(g, g') is
  // true here, but through `exists m :: Serve(g, g', m)`, and the verifier never invents a witness:
  // it tries only terms already in the proof. Asserting the step at m = Ping(7) proves
  // Serve(g, g', Ping(7)), and the `exists`, hence GNext, follows. The message must fit exactly:
  // Ping(8) was never sent.
  lemma R1_witness()
    ensures GNext(G(Waiting, 0, {Ping(7)}), G(Waiting, 1, {Ping(7), Pong(7)}))
  {
    var g, g' := G(Waiting, 0, {Ping(7)}), G(Waiting, 1, {Ping(7), Pong(7)});
    // ? assert GNext(g, g');
    // ? assert Serve(g, g', Ping(8));
    assert Serve(g, g', Ping(7));                // ◀ R1
  }

  // R2 · datatype and set literals change nothing: they are compared with no step. A literal
  // G(Waiting, 0, {Ping(7)}) equals the update g.(cli := Waiting, net := g.net + {Ping(7)})
  // field by field, and set literals are equal when they have the same members, whatever the
  // order. So a step WITHOUT a parameter, such as Send, needs no assert: the verifier checks it
  // on the literals by itself. The set network keeps what it delivered: a g' whose net lost the
  // Ping is not a Serve step.
  lemma R2_literals()
    ensures GNext(G(Idle, 0, {}), G(Waiting, 0, {Ping(7)}))
  {
    var g, g' := G(Idle, 0, {}), G(Waiting, 0, {Ping(7)});
    // ? assert g' == g.(cli := Waiting, net := g.net + {Ping(7)});
    // ? assert {Ping(7)} + {Pong(7)} == {Pong(7), Ping(7)};
    // ? assert Send(g, g');
    // ? assert Serve(g', G(Waiting, 1, {Pong(7)}), Ping(7));
  }

  // R3 · a trace as a sequence literal, `t := [g0, g1];`, changes the CONTEXT: the verifier knows
  // |t| and every t[i], so GTrace's `forall i` reduces to one GNext per consecutive pair, which it
  // checks by itself (R2 for a step without a parameter, R1 when a step names a message).
  // t[|t| - 1] is the last state.
  method R3_trace() returns (t: seq<G>)
    ensures GTrace(t) && t[|t| - 1].cli == Waiting
  {
    var g0 := G(Idle, 0, {});
    var g1 := G(Waiting, 0, {Ping(7)});
    // ? assert GTrace([g0, g1, g0]);
    t := [g0, g1];
    // ? assert t[|t| - 1] == g1;
    // ? assert GNext(t[0], t[1]);
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R2 + R1 + R1: a whole ping/pong run, from GInit to a done client.
  //   name the four states as literals (R2); the Send step needs no help (R2);
  //   assert the Serve step at Ping(7) and the Hear step at Pong(7) (R1);
  //   return the four states as a sequence literal (R3).
  method W1_ping_run() returns (t: seq<G>)
    ensures GTrace(t) && t[|t| - 1].cli == Done
  {
    var g0 := G(Idle, 0, {});
    var g1 := G(Waiting, 0, {Ping(7)});
    var g2 := G(Waiting, 1, {Ping(7), Pong(7)});
    var g3 := G(Done, 1, {Ping(7), Pong(7)});
    // ? assert GNext(g0, g1);
    // ? assert GNext(g1, g2);
    assert Serve(g1, g2, Ping(7));               // ◀ W1
    assert Hear(g2, g3, Pong(7));                // ◀ W1
    t := [g0, g1, g2, g3];
  }
}
