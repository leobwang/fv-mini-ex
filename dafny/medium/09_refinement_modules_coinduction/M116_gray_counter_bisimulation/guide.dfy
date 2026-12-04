/* Guide for M116 (Gray-code counter matches a binary counter).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole declaration or a call shows an alternative on purpose, broken or not.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/09_refinement_modules_coinduction/M116_gray_counter_bisimulation/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M116` runs every experiment and prints what it says.
    To try an idea on a scratch copy outside the repo:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a 2-bit counter with a carry
flag, no Gray code, no decoder).
Assumed: E104 (a codatatype stream, a corecursive function driven by a state, a greatest lemma
that proves two streams equal, `{:induction false}`), M112 (a greatest predicate, a greatest
lemma that proves one with a call at the next state, a `requires` on a greatest lemma) and Dafny
basics (functions, lemmas, `requires`/`ensures`).
*/
module M116Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // IStream<T>: an infinite sequence of T values, SCons(hd, tl). Up(n) is n, n + 1, n + 2, ….
  // Cache(x, y) is a register x with a stored copy y of the value it moves to next: it outputs x,
  // and its next state is (y, y + 1). It counts up only when y really is x + 1.
  // Rising(s): every element is smaller than the next one, forever.
  codatatype IStream<T> = SCons(hd: T, tl: IStream<T>)

  function Up(n: int): IStream<int> { SCons(n, Up(n + 1)) }

  function Cache(x: int, y: int): IStream<int> { SCons(x, Cache(y, y + 1)) }

  greatest predicate Rising(s: IStream<int>) { s.hd < s.tl.hd && Rising(s.tl) }

  // Low(x) is bit 0 of a 3-bit value, as a number.
  function Low(x: bv3): nat { if x & 1 == 0 then 0 else 1 }

  // ==== Part R ===============================================================================

  // R1 · `bvN` values and their operators change the GOAL: a goal about bit-vectors is decided bit
  // by bit, so a true fact needs no proof steps. `x: bv3` is a 3-bit value 0..7; `^` is bitwise
  // xor, `&` bitwise and, `>>` shift right, and `+` wraps modulo 8 (7 + 1 == 0). A function whose
  // body tests bits (Low) unfolds and is decided the same way. What the verifier cannot do is
  // prove a fact that is false for some x: then it needs a `requires` that rules those x out.
  // Here x ^ 1 == x + 1 holds exactly when bit 0 of x is clear (no carry).
  lemma R1_bits(x: bv3)
    requires x & 1 == 0                           // ◀ R1
    ensures x ^ 1 == x + 1
  {
    // ? assert (x ^ 4) ^ 4 == x;
    // ? assert (7 as bv3) + 1 == 0;
    // ? assert (x >> 1) & 4 == 0;
    // ? assert Low(x ^ 1) + Low(x) == 1;
    // ? assert x ^ 2 == x + 2;
  }

  // R2 · a plain lemma about ONE start state changes the GOAL LIST only through a call: it cannot
  // be proved by unfolding (Rising(Up(0)) is an infinite claim), and a greatest lemma with no
  // parameter has nothing to change in its recursive call (the probe: a call at the same, only,
  // state). So prove a greatest lemma about EVERY state, R2_from(n), whose call moves to the next
  // state (M112), and make the start lemma one call of it at the start state.
  greatest lemma {:induction false} R2_from(n: int)
    ensures Rising(Up(n))
  {
    R2_from(n + 1);                               // ◀ R2
  }

  lemma R2_start()
    ensures Rising(Up(0))
  {
    R2_from(0);                                   // ◀ R2
  }
  // ? greatest lemma {:induction false} R2_fixed() ensures Rising(Up(0)) { R2_fixed(); }

  // R3 · a simulation relation in the `requires` of a greatest lemma changes the CONTEXT and the
  // GOAL LIST. To prove that two machines give the same stream, give the greatest lemma one
  // parameter per machine state: (x, y) for Cache and n for Up. "Same stream from every pair of
  // states" is false (Cache(0, 5) is not Up(0)), so a `requires R(states)` restricts it to the
  // related pairs. The recursive call is at the NEXT states of both machines, and there the
  // verifier must prove R again: R must hold at the start pair and be kept by one step of both.
  // Here R is the coupling x == n (the outputs agree) and y == n + 1 (the stored copy is right).
  // With the coupling only, the next pair is (y, y + 1) and n + 1, and nothing says y == n + 1:
  // the call's precondition fails (first probe). At the start, the call's precondition is R at
  // the start pair, so a wrong start pair fails there (second probe).
  greatest lemma {:induction false} R3_sim(x: int, y: int, n: int)
    requires x == n && y == n + 1                 // ◀ R3
    ensures Cache(x, y) == Up(n)
  {
    R3_sim(y, y + 1, n + 1);                      // ◀ R3
  }
  // ? greatest lemma {:induction false} R3_weak(x: int, y: int, n: int) requires x == n ensures Cache(x, y) == Up(n) { R3_weak(y, y + 1, n + 1); }

  lemma R3_start()
    ensures Cache(0, 1) == Up(0)
  {
    R3_sim(0, 1, 0);                              // ◀ R3
    // ? R3_sim(0, 2, 0);
  }

  // ==== Part W ===============================================================================

  // The objects of Part W. Car(v, c) is a 2-bit counter v with a flip-flop c that caches "bit 0
  // of v is set", that is, "the next increment carries". It does not add: it xors, with 3
  // (flip both bits) when c says there is a carry and 1 (flip bit 0) otherwise, and c toggles
  // every cycle. Wrap4(b) is the plain counter b, b + 1, … modulo 4. Changes(s): every element
  // differs from the next one, forever.
  function Car(v: bv2, c: bool): IStream<bv2> { SCons(v, Car(v ^ (if c then 3 else 1), !c)) }

  function Wrap4(b: bv2): IStream<bv2> { SCons(b, Wrap4(b + 1)) }

  greatest predicate Changes(s: IStream<bv2>) { s.hd != s.tl.hd && Changes(s.tl) }

  // W1 · R1 + R2: from reset, the output changes every cycle. The property holds from EVERY state,
  // even a state whose c is wrong: v is xored with 1 or 3, never 0, so the head part
  // v != v ^ (…) is a bit-vector fact (R1) whatever c is. So the helper over every state needs no
  // `requires`; its call is at the next state, and the reset lemma calls it once (R2).
  greatest lemma {:induction false} W1_from(v: bv2, c: bool)
    ensures Changes(Car(v, c))
  {
    W1_from(v ^ (if c then 3 else 1), !c);        // ◀ W1
  }

  lemma W1_start()
    ensures Changes(Car(0, false))
  {
    W1_from(0, false);                            // ◀ W1
  }

  // W2 · R1 + R2 + R3: from reset, Car IS the plain counter. The equality is false from a state
  // whose c is wrong (Car(0, true) jumps from 0 to 3), so the helper over a pair of states
  // (v, c) and b needs a simulation relation (R3): the coupling v == b, and the cached flag is
  // right, c == (v & 1 == 1): it is a copy of the register's own bit 0. With the coupling only,
  // the step can xor with the wrong mask, and the call's precondition v ^ (…) == b + 1 fails (the
  // probe). Keeping R is a bit-vector fact (R1): xor with 3 when bit 0 is set, or with 1 when it
  // is clear, is + 1, and bit 0 of the next v is the opposite of bit 0 of v.
  greatest lemma {:induction false} W2_from(v: bv2, c: bool, b: bv2)
    requires v == b && c == (v & 1 == 1)          // ◀ W2
    ensures Car(v, c) == Wrap4(b)
  {
    W2_from(v ^ (if c then 3 else 1), !c, b + 1); // ◀ W2
  }
  // ? greatest lemma {:induction false} W2_weak(v: bv2, c: bool, b: bv2) requires v == b ensures Car(v, c) == Wrap4(b) { W2_weak(v ^ (if c then 3 else 1), !c, b + 1); }

  lemma W2_start()
    ensures Car(0, false) == Wrap4(0)
  {
    W2_from(0, false, 0);                         // ◀ W2
  }
}
