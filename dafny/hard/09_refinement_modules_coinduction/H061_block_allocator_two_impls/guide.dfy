/* Guide for H061 (Block allocator: one spec, two implementations).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/09_refinement_modules_coinduction/H061_block_allocator_two_impls/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H061` runs every experiment and prints what it says.
    To try your own variant, copy the file outside the repository and run
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>` on the copy.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (two bytes, no allocator).
Assumed: E102 (abstract module, refines, bodiless functions), M108 (an Inv the implementation
designs, recursion in a helper over the concrete type, an induction lemma on a sequence, a lemma
call inside a function body) and Dafny basics (methods, `for` loops, sets, sequences).
*/
module H061Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // SwitchSpec: the interface of a light switch. S (how a switch is stored) is abstract, On(s)
  // (ghost) is the abstraction function, Off() a switch that is off. Flip is a METHOD with two
  // results: the new switch s' and whether the old one was on. FlipTwice is a generic method
  // written inside SwitchSpec from Flip's contract alone. BoolSwitch refines it with S = bool.
  //
  // R1 · a method WITH a body inside the abstract module (FlipTwice below) changes the GOAL LIST
  // of the abstract module: its body is verified there, once, against the contracts of Flip (no
  // body of Flip exists at that point). Each call `var s1, w1 := Flip(s);` adds Flip's ensures
  // about s, s1 and w1 to the context (the probe). Every refinement inherits FlipTwice already
  // proved. The step is the ensures on Flip that FlipTwice relies on.
  abstract module SwitchSpec {
    type S

    ghost function On(s: S): bool

    function Off(): S
      ensures !On(Off())

    method Flip(s: S) returns (s': S, was: bool)
      ensures On(s') == !On(s)                          // ◀ R1
      ensures was == On(s)

    method FlipTwice(s: S) returns (s2: S)
      ensures On(s2) == On(s)
    {
      var s1, w1 := Flip(s);
      // ? assert On(s1) == !On(s);
      var w2;
      s2, w2 := Flip(s1);
    }
  }

  // R3 · a refining module giving a body to a bodiless METHOD changes the GOAL LIST of that body:
  // it must meet the method's inherited ensures, exactly as a refined function's body does (E102).
  // The redeclaration repeats the whole signature, the out-parameter names (s', was) included,
  // and adds nothing to it. Inside BoolSwitch every body is visible (the probe).
  module BoolSwitch refines SwitchSpec {
    type S = bool

    ghost function On(s: S): bool { s }

    function Off(): S { false }

    method Flip(s: S) returns (s': S, was: bool)
    {
      // ? assert On(s) == s;
      s', was := s, s;
      s' := !s';                                        // ◀ R3
    }
  }

  // Bits of a byte. Bit(b, i): bit i of the bv8 word b is 1 (bit 0 is the lowest). Ones(b): the
  // set of positions of b's 1 bits.
  predicate Bit(b: bv8, i: nat)
    requires i < 8
  {
    (b >> i) & 1 == 1
  }

  ghost function Ones(b: bv8): set<nat>
  {
    set j: nat | j < 8 && Bit(b, j)
  }

  // ==== Part R ===============================================================================

  // R2 · set sizes. `|F - {x}| == |F| - 1` for x in F, and `|A + {x}| == |A| + 1` for x !in A,
  // are known (the probes), but the verifier draws no further conclusion from a size by itself:
  // that F - {x} is nonempty when |F| >= 2 needs its size mentioned. The step is that assert.
  lemma R2_left(F: set<int>, x: int)
    requires x in F && |F| >= 2
    ensures F - {x} != {}
  {
    // ? assert |F - {x}| == |F| - 1;
    assert |F - {x}| >= 1;                              // ◀ R2
  }

  lemma R2_add(A: set<int>, x: int)
    requires x !in A
  {
    // ? assert |A + {x}| == |A| + 1;
  }

  // R4 · a fact about one bit of a bv8 changes nothing to write: the verifier decides it bit by
  // bit, so R4_bit has an empty body. A fact about the SET of positions (Ones) is a different
  // matter: asked directly, the verifier bit-blasts inside the set comprehension and runs out of
  // resources. So prove the set equation by a forall statement over the positions whose body
  // calls the one-bit lemma: that changes the CONTEXT to "for every j < 8, Bit(b ^ c, j) ==
  // (Bit(b, j) != Bit(c, j))", and the sets then agree element by element.
  lemma R4_bit(b: bv8, c: bv8, j: nat)
    requires j < 8
    ensures Bit(b ^ c, j) == (Bit(b, j) != Bit(c, j))
  {
  }

  lemma R4_xor(b: bv8, c: bv8)
    ensures Ones(b ^ c) == (Ones(b) - Ones(c)) + (Ones(c) - Ones(b))
  {
    forall j: nat | j < 8 {
      R4_bit(b, c, j);                                  // ◀ R4
    }
  }

  lemma R4_shift(b: bv8, i: nat)
    requires i < 8
  {
    // ? assert Bit(b | (1 << i), i);
    // ? assert !Bit(b & !(1 << i), i);
  }

  // R5 · a count is the size of a set: an induction. Count3(i, n) counts the multiples of 3 in
  // i .. n - 1 one number at a time (a recursive function going UP, given with its own
  // decreases), and Mult3(i, n) is the set of them. Count3Size proves they agree. Two steps
  // change its GOAL LIST. The recursion goes UP (i + 1), so the default measure (the parameters
  // i, n) does not shrink: `decreases n - i` gives the measure. And the size of Mult3(i, n)
  // unfolds only after the set is split into its first element and the rest: assert the split
  // (set extensionality), and `|A + {x}| == |A| + 1` (R2) does the rest.
  ghost function Mult3(i: nat, n: nat): set<nat>
  {
    set j: nat | i <= j < n && j % 3 == 0
  }

  function Count3(i: nat, n: nat): nat
    requires i <= n
    decreases n - i
  {
    if i == n then 0 else Count3(i + 1, n) + (if i % 3 == 0 then 1 else 0)
  }

  lemma Count3Size(i: nat, n: nat)
    requires i <= n
    ensures Count3(i, n) == |Mult3(i, n)|
    decreases n - i                                     // ◀ R5
  {
    if i < n {
      assert Mult3(i, n) == Mult3(i + 1, n) + (if i % 3 == 0 then {i} else {});   // ◀ R5
      Count3Size(i + 1, n);
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R2: the positions where b and c differ are at most the 1 bits of b plus those of
  // c. R4_xor turns Ones(b ^ c) into set operations on Ones(b) and Ones(c); the sizes of a
  // difference and a union are then known (R2), with no bit in sight.
  lemma W1_differ(b: bv8, c: bv8)
    ensures |Ones(b ^ c)| <= |Ones(b)| + |Ones(c)|
  {
    // ? assert Ones(b ^ c) == (Ones(b) - Ones(c)) + (Ones(c) - Ones(b));
    R4_xor(b, c);                                       // ◀ W1
  }
}
