/* Guide for M106 (A timer over a replaceable clock).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). Some probes are a
    piece of a wrong body or an extra loop line instead: uncommented, they break the code on
    purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/09_refinement_modules_coinduction/M106_replaceable_clock_timer/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M106` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a relay switch, no clock).
Assumed: E101 (abstract module, `refines`, bodiless functions with `ensures`, same parameter
names), M105 (modules, `import X = A`) and Dafny basics (functions, `while`/`for` loops with
invariants, `requires`/`ensures`).
*/
module M106Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A relay switch with an operation counter (relays are rated for a number of operations).
  // SwitchSpec is a REPLACEABLE module: a placeholder, given only by contracts. Wired(s) is the
  // switch's invariant, On(s) whether it is on, Flips(s) how many times it has been flipped, Off()
  // a switch that is off and never flipped, Flip(s) the switch flipped once. TallySwitch replaces
  // SwitchSpec: it stores only the flip count, as an int. Lamp is a client of SwitchSpec.

  // ==== Part R ===============================================================================

  // R1 · `replaceable module SwitchSpec { … }`, imported by name (`import SW = SwitchSpec`),
  // changes the CONTEXT of the client: like an abstract module, it gives types, functions and
  // contracts, and the client knows the contracts and nothing else. Unlike an abstract module, the
  // client imports it directly, by name: the replacement (R2) is plugged in for the whole program,
  // and the client never sees its bodies. The lemma R1_contracts is in Lamp below.
  replaceable module SwitchSpec {
    type S

    ghost predicate Wired(s: S)

    function On(s: S): bool
      requires Wired(s)

    function Flips(s: S): nat
      requires Wired(s)

    function Off(): S
      ensures Wired(Off())
      ensures !On(Off())                            // ◀ R1
      ensures Flips(Off()) == 0

    function Flip(s: S): S
      requires Wired(s)
      ensures Wired(Flip(s))
      ensures On(Flip(s)) == !On(s)
      ensures Flips(Flip(s)) == Flips(s) + 1        // ◀ R4
  }

  // R2 · `module TallySwitch replaces SwitchSpec` changes the GOAL LIST: as with `refines`, each
  // declaration is repeated with SwitchSpec's signature and parameter names, and each ensures it
  // has in SwitchSpec becomes a goal for its body, checked here. Each requires it has there is
  // known in its body. `type S` may become any type: here int, in the exercise a datatype. A
  // program may replace a module only once.
  module TallySwitch replaces SwitchSpec {
    type S = int

    ghost predicate Wired(s: S) { s >= 0 }

    function On(s: S): bool { s % 2 == 1 }

    function Flips(s: S): nat
    {
      // ? assert s >= 0;
      s
    }

    function Off(): S { 0 }

    function Flip(s: S): S
    {
      // ? 1 +
      s + 1
    }
  }

  module Lamp {
    import SW = SwitchSpec

    // R1 (continued). The client proves facts from SwitchSpec's contracts alone. The second probe
    // is true of TallySwitch (a switch is on exactly when its flip count is odd), but no contract
    // says it, so the client does not know it.
    lemma R1_contracts(s: SW.S)
      requires SW.Wired(s)
      ensures SW.On(SW.Flip(SW.Off()))
    {
      // ? assert SW.Flips(SW.Flip(SW.Off())) == 1;
      // ? assert SW.On(s) == (SW.Flips(s) % 2 == 1);
    }

    // R3 · `invariant SW.Wired(s)`, written BEFORE every invariant that applies On or Flips to s,
    // changes the GOAL LIST. On and Flips require Wired(s), and every application of them, in an
    // invariant or in the loop guard, must prove it. Each invariant is checked assuming only the
    // invariants above it, so Wired must come first; the call SW.Flip(s) needs it too. The probe
    // is an extra invariant above Wired.
    method R3_alternate(s0: SW.S, n: nat) returns (s: SW.S)
      requires SW.Wired(s0)
      ensures SW.Wired(s)
      ensures SW.On(s) == (if n % 2 == 0 then SW.On(s0) else !SW.On(s0))
    {
      s := s0;
      for i := 0 to n
        // ? invariant SW.On(s) || !SW.On(s)
        invariant SW.Wired(s)                                                // ◀ R3
        invariant SW.On(s) == (if i % 2 == 0 then SW.On(s0) else !SW.On(s0))
      {
        s := SW.Flip(s);
      }
    }

    // R4 · a contract that moves a reading (`ensures Flips(Flip(s)) == Flips(s) + 1`) changes the
    // GOAL LIST of a loop over it: from the guard `SW.Flips(s) < k` Dafny guesses the measure
    // `k - SW.Flips(s)` by itself, and each pass must make it smaller. The body is hidden, so only
    // that ensures shows it does. The step is the ensures in SwitchSpec above. The probe shows a
    // fact Dafny adds by itself: the measure never exceeds its value on entry, k - Flips(s0), so
    // the count never drops below its start.
    method R4_reach(s0: SW.S, k: nat) returns (s: SW.S)
      requires SW.Wired(s0)
      ensures SW.Wired(s) && SW.Flips(s) >= k
    {
      s := s0;
      while SW.Flips(s) < k
        invariant SW.Wired(s)
      {
        // ? assert SW.Flips(s0) <= SW.Flips(s);
        s := SW.Flip(s);
      }
    }

    // R6 · a ghost function that applies an operation n times, `Flipped(s, n)`, and the
    // invariant `s == Flipped(s0, i)` change the GOAL LIST. A contract on the count alone says
    // nothing about the state: with a hidden type S, two states with the same Flips may differ.
    // The ghost function names the exact state "s0 flipped i times", and the invariant keeps s
    // equal to it. Flip and Flips require Wired, so Flipped needs its own ensures
    // `Wired(Flipped(s, n))`: its second ensures applies Flips to Flipped(s, n), and its body
    // applies Flip to the recursive call, which is known only through its ensures.
    ghost function Flipped(s: SW.S, n: nat): SW.S
      requires SW.Wired(s)
      ensures SW.Wired(Flipped(s, n))                                         // ◀ R6
      ensures SW.Flips(Flipped(s, n)) == SW.Flips(s) + n
    {
      if n == 0 then s else SW.Flip(Flipped(s, n - 1))
    }

    method R6_iterate(s0: SW.S, n: nat) returns (s: SW.S)
      requires SW.Wired(s0)
      ensures s == Flipped(s0, n)
    {
      s := s0;
      for i := 0 to n
        invariant s == Flipped(s0, i)                                         // ◀ R6
      {
        s := SW.Flip(s);
      }
    }

    // ==== Part W =============================================================================

    // W1 · R3 + R4 + R6: flip until the count reaches exactly k, starting from at most k, and
    // say which state that is. Wired first (R3), then the bound the target sets; the negated
    // guard gives Flips(s) >= k, the bound gives Flips(s) <= k. The loop ends because Flip moves
    // the count up (R4). The last invariant names the state by the number of flips so far,
    // Flips(s) - Flips(s0): that difference is a nat because of R4's probe.
    method W1_flip_to(s0: SW.S, k: nat) returns (s: SW.S)
      requires SW.Wired(s0) && SW.Flips(s0) <= k
      ensures SW.Wired(s)
      ensures SW.Flips(s) == k
      ensures s == Flipped(s0, k - SW.Flips(s0))
    {
      s := s0;
      while SW.Flips(s) < k
        invariant SW.Wired(s)                                                 // ◀ W1
        invariant SW.Flips(s) <= k                                            // ◀ W1
        invariant s == Flipped(s0, SW.Flips(s) - SW.Flips(s0))                // ◀ W1
      {
        s := SW.Flip(s);
      }
    }
  }

  // R5 · `bv8` arithmetic and `b as int` change the CONTEXT. A bv8 holds 0 .. 255 and `+` wraps
  // modulo 256: (255 as bv8) + 1 == 0. `b as int` is the same number as an int (a widening, with
  // no goal), and bv8 and int do not mix in one `+` without it. So `(b + 1) as int` is
  // `b as int + 1` only when b < 255; at 255 it is 0.
  lemma R5_wrap(b: bv8)
    requires b < 255                                // ◀ R5
    ensures (b + 1) as int == b as int + 1
  {
    // ? assert (255 as bv8) + 1 == 0;
    // ? assert 0 <= b as int < 256;
  }
}
