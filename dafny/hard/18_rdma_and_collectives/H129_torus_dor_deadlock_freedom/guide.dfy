/* Guide for H129 (Deadlock freedom on a 2D torus with dimension-order routing).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/18_rdma_and_collectives/H129_torus_dor_deadlock_freedom/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H129` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no links, lanes, routes or walks
of channels).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, sequences, datatypes, recursion).
*/
module H129Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A parking garage: two decks, each deck split into two halves, W slots per half.
  datatype Deck = Lower | Upper
  datatype Spot = Spot(deck: Deck, half: nat, slot: nat)

  // Key numbers the spots: deck first, then half, then slot, each level an `if`.
  function Key(p: Spot, W: int): int
  {
    (if p.deck == Upper then 2 * W else 0) + (if p.half == 1 then W else 0) + p.slot
  }

  // Ramp(x, n) = [x, x + 1, ..., x + n - 1], built one element at a time from the front.
  function Ramp(x: int, n: nat): seq<int>
    decreases n
  {
    if n == 0 then [] else [x] + Ramp(x + 1, n - 1)
  }

  // Two ramps one after the other.
  function Two(x: int, m: nat, z: int, n: nat): seq<int>
  {
    Ramp(x, m) + Ramp(z, n)
  }

  // Dial(x, n, top): n readings of a dial that counts up from x and goes back to 0 after top.
  function Dial(x: int, n: nat, top: int): seq<int>
    decreases n
  {
    if n == 0 then [] else [x] + Dial(if x == top then 0 else x + 1, n - 1, top)
  }

  // Then(s, a, b): somewhere in s, b comes right after a.
  ghost predicate Then(s: seq<int>, a: int, b: int)
  {
    exists j :: 0 <= j < |s| - 1 && s[j] == a && s[j + 1] == b
  }

  // ==== Part R ===============================================================================

  // R1 · a three-level key, each level an `if`, changes the CONTEXT: with half <= 1 and
  // 0 <= slot < W, every Upper spot beats every Lower spot, and inside a deck half 1 beats half 0.
  // Each `if` adds a constant, so the arithmetic is linear and the verifier compares keys of
  // symbolic spots with no help. The last probe: the order fails once a slot reaches W.
  method R1_key(W: int, p: Spot, q: Spot)
    requires 1 <= W && p.half <= 1 && q.half <= 1 && p.slot < W && q.slot < W
  {
    // ? assert Key(Spot(Upper, 0, 0), W) > Key(Spot(Lower, 1, W - 1), W);
    // ? assert p.deck == Lower && q.deck == Upper ==> Key(p, W) < Key(q, W);
    // ? assert p.deck == q.deck && p.half < q.half ==> Key(p, W) < Key(q, W);
    // ? assert Key(Spot(Lower, 1, W), W) < Key(Spot(Upper, 0, 0), W);
  }

  // R2 · `{:induction false}` plus a recursive lemma call changes the CONTEXT. Dafny would
  // otherwise induct by itself; with the attribute, the lemma's own ensures at n - 1 is known only
  // after the call. The call's arguments are those of Ramp's own recursive call, so the
  // hypothesis speaks about exactly the tail Ramp(x, n) is built from. The ensures speaks about
  // every index j at once, and about the length (an index needs it).
  lemma {:induction false} R2_ramp(x: int, n: nat)
    ensures |Ramp(x, n)| == n
    ensures forall j :: 0 <= j < n ==> Ramp(x, n)[j] == x + j
    decreases n
  {
    // ? assert n > 0 ==> Ramp(x, n)[0] == x;
    if n > 0 {
      R2_ramp(x + 1, n - 1);   // ◀ R2
    }
  }

  // R3 · a `requires` that rules out the reset changes the CONTEXT. Dial(x, n, top) counts
  // x, x + 1, ... only while it does not pass top. The requires says the run never gets there, and
  // it holds again at the recursive call (x + 1 with n - 1), so the induction goes through. Without
  // it the closed form is false (Dial(top, 2, top) is [top, 0]).
  lemma {:induction false} R3_no_reset(x: int, n: nat, top: int)
    requires 0 <= x
    requires x + n <= top + 1   // ◀ R3
    ensures |Dial(x, n, top)| == n
    ensures forall j :: 0 <= j < n ==> Dial(x, n, top)[j] == x + j
    decreases n
  {
    if n > 0 {
      R3_no_reset(if x == top then 0 else x + 1, n - 1, top);
    }
  }

  // R4 · facts about each part of a concatenation `s + t` change the CONTEXT. An index j into
  // s + t lands in s (j < |s|), in t, or at the seam (j = |s| - 1, j + 1 = |s|). The verifier
  // splits these cases by itself; what it lacks is a closed form for each part. One lemma call
  // per part gives it, and the seam then follows from the requires (the first ramp ends below
  // where the second starts).
  lemma R4_concat(x: int, m: nat, z: int, n: nat)
    requires x + m <= z
    ensures forall j :: 0 <= j < |Two(x, m, z, n)| - 1 ==> Two(x, m, z, n)[j] < Two(x, m, z, n)[j + 1]
  {
    // ? assert m > 0 && n > 0 ==> Two(x, m, z, n)[m - 1] < Two(x, m, z, n)[m];
    R2_ramp(x, m);   // ◀ R4
    R2_ramp(z, n);   // ◀ R4
  }

  // R5 · `x, m, z, n :| P(x, m, z, n);` changes the CONTEXT. From a known exists over four
  // variables it picks one tuple and names it; afterwards P is known at those names and nothing
  // else about them. Lemmas can then be called at them. Here the variables are declared first (as
  // 0) only so that the file still resolves with the step commented out; usually you write
  // `var x: int, m: nat, z: int, n: nat :| P(x, m, z, n);`.
  ghost predicate InTwo(v: int, top: int)
  {
    exists x: int, m: nat, z: int, n: nat :: x + m <= z && z + n <= top + 1 && v in Two(x, m, z, n)
  }

  lemma R5_name(v: int, top: int)
    requires InTwo(v, top)
    ensures v <= top
  {
    var x: int, m: nat, z: int, n: nat := 0, 0, 0, 0;
    x, m, z, n :| x + m <= z && z + n <= top + 1 && v in Two(x, m, z, n);   // ◀ R5
    // ? assert v in Two(x, m, z, n);
    R2_ramp(x, m);
    R2_ramp(z, n);
  }

  // R6 · induction on a sequence by its tail changes the CONTEXT. `R6_chain(s[1..])` adds the
  // lemma's ensures for s[1..]: its first element is s[1] and its last is s's last, which the
  // verifier sees by itself. Its requires (length, every adjacent pair) also hold for s[1..] with
  // no step. Together with the first pair, that is the whole chain.
  lemma {:induction false} R6_chain(s: seq<int>)
    requires |s| >= 2
    requires forall i :: 0 <= i < |s| - 1 ==> s[i] < s[i + 1]
    ensures s[0] < s[|s| - 1]
    decreases |s|
  {
    // ? assert |s| > 2 ==> s[1..][0] == s[1] && s[1..][|s| - 2] == s[|s| - 1];
    if |s| > 2 {
      R6_chain(s[1..]);   // ◀ R6
    }
  }

  // R7 · `assert P(s);` before an `exists s :: P(s)` goal changes the CONTEXT. The verifier never
  // invents a sequence: it tries only terms already in the proof, and binding `var s := …;` does
  // not mention P(s). The assert proves P at your s and puts the term in. The forall inside P
  // (over the indexes of a literal of known length) needs no step of its own.
  ghost predicate Up3(s: seq<int>)
  {
    |s| == 3 && forall i :: 0 <= i < |s| - 1 ==> s[i] < s[i + 1]
  }

  lemma R7_seq_witness()
    ensures exists s :: Up3(s)
  {
    var s := [1, 2, 3];
    // ? assert s[0] < s[1] && s[1] < s[2];
    assert Up3(s);   // ◀ R7
  }

  // R8 · `assert s[i] == a && s[i + 1] == b;` before a nested exists goal changes the CONTEXT.
  // Here the goal is an exists over a dial run with Then (an exists over an index) inside. The
  // indexed terms Dial(top, 2, top)[0] and [1] give both: the run and the index 0. Knowing the
  // whole sequence is not enough, and neither is asserting Then alone.
  ghost predicate DialStep(a: int, b: int, top: int)
  {
    exists x: int, n: nat :: 0 <= x <= top && Then(Dial(x, n, top), a, b)
  }

  lemma R8_witness(top: int)
    requires 1 <= top
    ensures DialStep(top, 0, top)
  {
    // ? assert Dial(top, 2, top) == [top, 0];
    // ? assert Then(Dial(top, 2, top), top, 0);
    assert Dial(top, 2, top)[0] == top && Dial(top, 2, top)[1] == 0;   // ◀ R8
  }

  // ==== Part W ===============================================================================

  // W1 · R5 + R4: on two ramps where the first ends below the second, a value right before
  // another is smaller. Name the four numbers with `:|`, then call R4's lemma on them: it covers
  // every index, so the index inside Then needs no name.
  ghost predicate Rises(a: int, b: int)
  {
    exists x: int, m: nat, z: int, n: nat :: x + m <= z && Then(Two(x, m, z, n), a, b)
  }

  lemma W1_rises(a: int, b: int)
    requires Rises(a, b)
    ensures a < b
  {
    var x: int, m: nat, z: int, n: nat :| x + m <= z && Then(Two(x, m, z, n), a, b);
    // ? assert a < b;
    R4_concat(x, m, z, n);   // ◀ W1
  }

  // W2 · R6 + W1: a chain whose every adjacent pair Rises goes up from its first value to its
  // last. W1 on the first pair, then the induction on the tail.
  lemma {:induction false} W2_chain(s: seq<int>)
    requires |s| >= 2
    requires forall i :: 0 <= i < |s| - 1 ==> Rises(s[i], s[i + 1])
    ensures s[0] < s[|s| - 1]
    decreases |s|
  {
    W1_rises(s[0], s[1]);   // ◀ W2
    if |s| > 2 {
      W2_chain(s[1..]);   // ◀ W2
    }
  }

  // W3 · R8 + R7: a dial with top 2 has a closed loop of DialStep facts, 0 -> 1 -> 2 -> 0. One
  // R8 assert per step, each naming a two-reading run that is exactly that step (the last one
  // wraps), then the R7 assert on the whole loop.
  ghost predicate Loop(s: seq<int>, top: int)
  {
    |s| >= 2 && s[0] == s[|s| - 1] && forall i :: 0 <= i < |s| - 1 ==> DialStep(s[i], s[i + 1], top)
  }

  lemma W3_loop()
    ensures exists s :: Loop(s, 2)
  {
    var s := [0, 1, 2, 0];
    assert Dial(0, 2, 2)[0] == s[0] && Dial(0, 2, 2)[1] == s[1];   // ◀ W3
    assert Dial(1, 2, 2)[0] == s[1] && Dial(1, 2, 2)[1] == s[2];   // ◀ W3
    assert Dial(2, 2, 2)[0] == s[2] && Dial(2, 2, 2)[1] == s[3];   // ◀ W3
    // ? assert exists t :: Loop(t, 2);
    assert Loop(s, 2);   // ◀ W3
  }
}
