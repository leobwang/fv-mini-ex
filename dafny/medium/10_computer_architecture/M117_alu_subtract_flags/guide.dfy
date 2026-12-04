/* Guide for M117 (ALU subtract flags and signed branches).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that assigns
    a variable (`// ? v := …;`) tries a wrong formula on purpose: the error shows which ensures
    it breaks.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/10_computer_architecture/M117_alu_subtract_flags/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M117` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a 4-bit ALU).
Part W: entries combined, on objects that are not the exercise's (flags of +, a sign test).
Assumed: Dafny basics (methods, functions, `requires`/`ensures`, datatypes, `match`).
`as` is banned in the exercise and so in this file too, except inside probes (comments). So the
guide's value functions add up bit weights instead of converting with `as int`.
*/
module M117Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A 4-bit ALU: bv4 values 0x0..0xF. U4(x) is x's unsigned value: bits 3..0 weigh 8, 4, 2, 1.
  // S4(x) is x's two's-complement value: the same, except that the top bit (bit 3) weighs -8.
  // So S4 runs over -8..7, and S4(x) == U4(x) - 16 when the top bit is 1. Both are ghost: specs,
  // asserts and lemmas may use them, code may not. The exercise's Signed is the same idea for bv8
  // (bit 7 weighs -128), written as `x as int - 256` when bit 7 is 1.
  ghost function U4(x: bv4): int {
    (if x & 8 != 0 then 8 else 0) + (if x & 4 != 0 then 4 else 0)
      + (if x & 2 != 0 then 2 else 0) + (if x & 1 != 0 then 1 else 0)
  }

  ghost function S4(x: bv4): int {
    (if x & 8 != 0 then -8 else 0) + (if x & 4 != 0 then 4 else 0)
      + (if x & 2 != 0 then 2 else 0) + (if x & 1 != 0 then 1 else 0)
  }

  // ==== Part R ===============================================================================

  // R1 · `x - y` on bitvectors wraps around, and `requires y <= x` changes the CONTEXT. Bitvector
  // arithmetic is modular: x - y is never an error, it is the true difference plus 16 when y > x
  // (a borrow). With the requires (no borrow), the verifier knows the bv4 difference IS the
  // integer difference of the unsigned values. Comparisons on bitvectors (`y <= x`) compare
  // unsigned values; U4(x) is what `x as int` gives.
  lemma R1_no_borrow(x: bv4, y: bv4)
    requires y <= x                          // ◀ R1
    ensures U4(x - y) == U4(x) - U4(y)
  {
    // ? assert U4(x) == x as int;
  }

  // R2 · `x >> 3 == 1` reads the top bit, and as a requires it changes the CONTEXT. Shifting
  // right by 3 moves bit 3 down to bit 0 and fills with zeros, so x >> 3 is 0 or 1; `x & 8 != 0`
  // says the same. With the top bit known to be 1, the verifier knows the signed value is the
  // unsigned value minus 16, and in particular negative.
  lemma R2_top_bit(x: bv4)
    requires x >> 3 == 1                     // ◀ R2
    ensures S4(x) == U4(x) - 16
  {
    // ? assert (x >> 3 == 1) == (x & 8 != 0);
    // ? assert S4(x) < 0;
  }

  // R3 · `<` on bitvectors is UNSIGNED order. Signed order agrees with it exactly when the two
  // top bits are equal: `requires a >> 3 == b >> 3` changes the CONTEXT so that the verifier can
  // prove the two orders agree. With different top bits they disagree: 0xF < 0x1 is false, but
  // S4(0xF) = -1 < 1 = S4(0x1).
  lemma R3_orders(a: bv4, b: bv4)
    requires a >> 3 == b >> 3                // ◀ R3
    ensures (a < b) == (S4(a) < S4(b))
  {
    // ? assert (a < b) == (U4(a) < U4(b));
  }

  // R4 · signed overflow. a + b on bv4 is S4(a) + S4(b) only when that sum fits in -8..7;
  // otherwise the result is off by 16 and its top bit (its sign) is wrong. Adding two values of
  // DIFFERENT signs always fits: `requires a >> 3 != b >> 3` changes the CONTEXT so that the
  // verifier knows there is no overflow.
  lemma R4_no_overflow(a: bv4, b: bv4)
    requires a >> 3 != b >> 3                // ◀ R4
    ensures S4(a + b) == S4(a) + S4(b)
  {
    // ? assert -8 <= S4(a) + S4(b) <= 7;
  }

  // R5 · a method call changes the CONTEXT by the callee's ensures, and by nothing else: the
  // caller never sees the callee's body. A function call is different: the verifier may unfold
  // the function's body. So R5_Caller proves r != x only through R5_Inc's ensures.
  method R5_Inc(x: bv4) returns (y: bv4)
    ensures y == x + 1                       // ◀ R5
  {
    y := x + 1;
  }

  function R5_IncF(x: bv4): bv4 { x + 1 }

  method R5_Caller(x: bv4) returns (r: bv4)
    ensures r != x
  {
    r := R5_Inc(x);
    // ? assert r == x + 1;
    // ? assert R5_IncF(x) != x;
  }

  // ==== Part W ===============================================================================

  // W1 · R1–R4: the flags of a 4-bit ADD. C is the carry out of bit 3: the unsigned sum needs
  // 5 bits exactly when the wrapped sum is smaller than a (R1, R3). V is signed overflow (R4):
  // it needs a and b of the SAME sign, and shows as an s whose sign differs from both. The bits
  // where two values differ are their xor, so "s differs in sign from a and from b" is the top
  // bit of (a ^ s) & (b ^ s) (R2). The probes try formulas that are wrong.
  method W1_AddFlags(a: bv4, b: bv4) returns (s: bv4, c: bool, v: bool)
    ensures s == a + b
    ensures c == (U4(a) + U4(b) >= 16)
    ensures v == (S4(a) + S4(b) != S4(s))
  {
    s := a + b;
    c := s < a;
    v := ((a ^ s) & (b ^ s)) >> 3 == 1;
    // ? c := s <= a;
    // ? v := (a ^ s) >> 3 == 1;
  }

  // W2 · R5 + `match` on a datatype: test the sign of x from two flags, as a branch unit does
  // after comparing x with 0. W2_IsSign knows only W2_Test's ensures (R5); it unfolds the
  // function W2_Pick. Pos needs BOTH flags: "positive" is "not negative AND not zero".
  datatype Sign = Neg | Zero | Pos

  ghost predicate W2_Means(t: Sign, x: bv4) {
    match t
    case Neg => S4(x) < 0
    case Zero => S4(x) == 0
    case Pos => S4(x) > 0
  }

  method W2_Test(x: bv4) returns (n: bool, z: bool)
    ensures n == (x >> 3 == 1)
    ensures z == (x == 0)                    // ◀ W2
  {
    n := x >> 3 == 1;
    z := x == 0;
  }

  function W2_Pick(t: Sign, n: bool, z: bool): bool {
    match t
    case Neg => n
    case Zero => z
    case Pos => !n && !z
  }

  method W2_IsSign(t: Sign, x: bv4) returns (r: bool)
    ensures r == W2_Means(t, x)
  {
    var n, z := W2_Test(x);
    r := W2_Pick(t, n, z);
    // ? assert t == Pos ==> r == !n;
  }
}
