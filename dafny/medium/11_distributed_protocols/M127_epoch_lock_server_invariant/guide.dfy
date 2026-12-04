/* Guide for M127 (Epoch lock server).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/11_distributed_protocols/M127_epoch_lock_server_invariant/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M127` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no locks, no epochs, no network).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
`exists`/`forall`).
*/
module M127Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A tiny state machine on a pair of counters. Half(p, k): x is exactly 2k and y is at least k
  // (two conjuncts, one per line, so an error can point at the one that fails). EvenInv(p) says
  // such a k exists: an invariant that is an `exists`, like the exercise's Inv. A step either adds
  // 2d to x and d to y for some d (the step's parameter), or resets x to 0.
  datatype Pair = Pair(x: int, y: int)

  ghost predicate Half(p: Pair, k: nat)
  {
    && p.x == 2 * k
    && p.y >= k
  }

  ghost predicate EvenInv(p: Pair)
  {
    exists k: nat :: Half(p, k)
  }

  ghost predicate Add(p: Pair, p': Pair, d: nat)
  {
    p' == Pair(p.x + 2 * d, p.y + d)
  }

  ghost predicate Reset(p: Pair, p': Pair)
  {
    p' == p.(x := 0)
  }

  ghost predicate Step(p: Pair, p': Pair)
  {
    || (exists d: nat :: Add(p, p', d))
    || Reset(p, p')
  }

  // ==== Part R ===============================================================================

  // R1 · `assert P(t);` before an `exists x :: P(x)` goal changes the CONTEXT: the verifier never
  // invents a witness, it only tries terms already in the proof. Asserting P at a concrete t puts
  // the term P(t) in, and the `exists` follows. A wrong witness fails, and the error's related
  // location is the conjunct of P that fails at t.
  lemma R1_witness(p: Pair)
    requires p.x == 6 && p.y == 5
    ensures EvenInv(p)
  {
    // ? assert EvenInv(p);
    // ? assert Half(p, 2);
    assert Half(p, 3);   // ◀ R1
  }

  // R2 · `var k: nat :| Half(p, k);` changes the CONTEXT: from a known `exists` (here the requires
  // EvenInv(p)) it takes a name k with Half(p, k) known, and nothing else about k. The name is
  // what you build the next witness from (the line after the step, an R1 step). Write the type:
  // the second probe leaves it out and then uses j + 1 as a nat, so j becomes an int. Usually you declare and choose at once,
  // `var k: nat :| Half(p, k);`. Here k is declared first (as 0) only so that the file still
  // resolves when the step is commented out.
  lemma R2_name(p: Pair)
    requires EvenInv(p)
    ensures EvenInv(p.(x := p.x + 2, y := p.y + 1))
  {
    var k: nat := 0;
    // ? assert p.x == 2 * k;
    // ? var j :| Half(p, j); assert Half(p.(x := p.x + 2, y := p.y + 1), j + 1);
    k :| Half(p, k);   // ◀ R2
    // ? assert k == p.x / 2;
    assert Half(p.(x := p.x + 2, y := p.y + 1), k + 1);
  }

  // R3 · `if exists d: nat :: Add(p, p', d) { var d: nat :| Add(p, p', d); … } else { … }`
  // changes the GOAL LIST: one goal per step of the machine. In the first branch the if condition
  // is a known `exists`, so `:|` can name the step's parameter d. Before the `if`, Step(p, p') is
  // only a disjunction, and the same `:|` fails (the first probe). In the else branch the first
  // disjunct of Step is false, so the other one is known. The lemma returns the parameter of an
  // Add step; d starts at 0 only so that the file still resolves when the step is commented out.
  lemma R3_split(p: Pair, p': Pair) returns (d: nat)
    requires Step(p, p')
    ensures Reset(p, p') || Add(p, p', d)
  {
    d := 0;
    // ? var d0: nat :| Add(p, p', d0);
    if exists d1: nat :: Add(p, p', d1) {
      // ? assert Add(p, p', d);
      d :| Add(p, p', d);   // ◀ R3
    } else {
      // ? assert Reset(p, p');
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R1: Step keeps EvenInv. Name Inv's witness k (R2), split on the step (R3), and
  // in each branch give the new witness (R1): Add moves it to k + d, Reset to 0.
  lemma W1_step(p: Pair, p': Pair)
    requires EvenInv(p) && Step(p, p')
    ensures EvenInv(p')
  {
    var k: nat :| Half(p, k);
    if exists d: nat :: Add(p, p', d) {
      var d: nat :| Add(p, p', d);
      // ? assert Half(p', k);
      assert Half(p', k + d);   // ◀ W1
    } else {
      assert Half(p', 0);       // ◀ W1
    }
  }
}
