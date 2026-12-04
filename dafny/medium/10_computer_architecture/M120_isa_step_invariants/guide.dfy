/* Guide for M120 (ISA invariants: x0, PC alignment, traps).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/10_computer_architecture/M120_isa_step_invariants/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M120` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a saturating byte
counter, a table with a padding slot, multiples of 8).
Part W: entries combined, on objects that are not the exercise's (no wrapping, no instructions).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes, `match`, sequences).
*/
module M120Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Sat(v) is v clamped into a byte, 0..255: where the exercise's Wrap wraps around, Sat sticks at
  // the ends (saturating arithmetic, as in DSP and SIMD instructions). It is opaque, like Wrap.
  opaque function Sat(v: int): int { if v < 0 then 0 else if v > 255 then 255 else v }

  // A byte counter with three operations; Tick is one step, Repeat applies one operation n times.
  datatype Op = Inc(k: nat) | Dec(k: nat) | Hold

  function Tick(acc: int, op: Op): int {
    match op
    case Inc(k) => Sat(acc + k)
    case Dec(k) => Sat(acc - k)
    case Hold => acc
  }

  function Repeat(acc: int, op: Op, n: nat): int
    decreases n
  {
    if n == 0 then acc else Repeat(Tick(acc, op), op, n - 1)
  }

  // Put(t, k, v) writes v into slot k of table t, except that slot 0 is padding: a write to it is
  // dropped and t comes back unchanged.
  function Put(t: seq<int>, k: nat, v: int): seq<int>
    requires k < |t|
  {
    if k == 0 then t else t[k := v]
  }

  // Hop(a, n) adds 8 to a, n times.
  function Hop(a: int, n: nat): int
    decreases n
  {
    if n == 0 then a else Hop(a + 8, n - 1)
  }

  // ==== Part R ===============================================================================

  // R1 · `opaque function` and `reveal Sat();` change the CONTEXT. Outside a reveal, the verifier
  // knows only an opaque function's signature and ensures, not its body, not even on a literal
  // like Sat(300). `reveal Sat();` adds the body from that line on, in this lemma only. Callers of
  // R1_SatByte learn its ensures, never the body.
  lemma R1_SatByte(v: int)
    ensures 0 <= Sat(v) <= 255
  {
    // ? assert Sat(300) == 255;
    reveal Sat();                                // ◀ R1
  }

  // R2 · an arithmetic `assert` changes the CONTEXT: it puts a term into the proof that the
  // verifier would not invent. Facts about a product of two variables are nonlinear and mostly out
  // of its reach; rewritten with a literal factor showing, `8 * (…)`, the same product is a
  // multiple of 8 by linear arithmetic.
  lemma R2_Factor(q: int, m: int)
    requires m % 8 == 0
    ensures (q * m) % 8 == 0
  {
    // ? assert m == 8 * (m / 8);
    assert q * m == 8 * (q * (m / 8));           // ◀ R2
  }

  // R3 · a lemma call `L(e);` changes the CONTEXT by L's ensures at e, and nowhere else. The
  // verifier does not apply a lemma by itself, and a call at a + 1 says nothing about a.
  lemma R3_Call(a: int)
    ensures 0 <= Sat(a + 1) <= 255
  {
    R1_SatByte(a + 1);                           // ◀ R3
    // ? assert 0 <= Sat(a) <= 255;
  }

  // R4 · `match op` in a lemma changes the GOAL LIST: one goal per constructor. In each case the
  // verifier knows which constructor op is, with its fields named, so Tick unfolds to that arm,
  // and the case needs only the lemma calls for the terms of that arm.
  lemma R4_TickByte(acc: int, op: Op)
    requires 0 <= acc <= 255
    ensures 0 <= Tick(acc, op) <= 255
  {
    match op
    case Inc(k) =>
      R1_SatByte(acc + k);                       // ◀ R4
    case Dec(k) =>
      // ? assert op == Dec(k);
      R1_SatByte(acc - k);                       // ◀ R4
    case Hold =>
  }

  // R5 · a function body that is a sequence update changes the CONTEXT where it unfolds:
  // t[k := v] has t's length, v at k and every other slot unchanged. So "every slot holds a byte"
  // survives Put exactly when the written value is a byte: a fact the caller must supply, here as a
  // requires. The dropped write to padding slot 0 returns t itself.
  lemma R5_PutBytes(t: seq<int>, k: nat, v: int)
    requires k < |t|
    requires forall j :: 0 <= j < |t| ==> 0 <= t[j] <= 255
    requires 0 <= v <= 255                       // ◀ R5
    ensures forall j :: 0 <= j < |t| ==> 0 <= Put(t, k, v)[j] <= 255
  {
    // ? assert Put(t, 0, v) == t;
    // ? assert |Put(t, k, v)| == |t|;
  }

  // R6 · `{:induction false}` and a recursive call change the CONTEXT: the lemma's own ensures at
  // a smaller argument is known only after the call. `decreases n` changes the GOAL LIST: the call
  // must lower n. Without it Dafny compares the parameters in order, a first, and a + 8 is not
  // smaller than a.
  lemma {:induction false} R6_HopAligned(a: int, n: nat)
    requires a % 8 == 0
    ensures Hop(a, n) % 8 == 0
    decreases n                                  // ◀ R6
  {
    if n > 0 {
      // ? assert Hop(a + 8, n - 1) % 8 == 0;
      R6_HopAligned(a + 8, n - 1);               // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 twice: the part that `% m` takes away from v is a multiple of 8 when m is. Naming
  // q := v / m and splitting v into q * m plus the remainder puts q * m into the proof; the second
  // assert shows the factor 8 in it (R2).
  lemma W1_TakenAway(v: int, m: int)
    requires m > 0 && m % 8 == 0
    ensures (v - v % m) % 8 == 0
  {
    var q := v / m;
    assert v == q * m + v % m;                   // ◀ W1
    assert q * m == 8 * (q * (m / 8));           // ◀ W1
  }

  // W2 · R4 + R6: a byte counter stays a byte however many times it ticks. One step by R4's lemma,
  // the rest by the recursive call, whose requires (the next value is a byte) is what the step
  // lemma provides.
  lemma {:induction false} W2_RepeatByte(acc: int, op: Op, n: nat)
    requires 0 <= acc <= 255
    ensures 0 <= Repeat(acc, op, n) <= 255
    decreases n
  {
    if n > 0 {
      R4_TickByte(acc, op);                      // ◀ W2
      W2_RepeatByte(Tick(acc, op), op, n - 1);   // ◀ W2
    }
  }
}
