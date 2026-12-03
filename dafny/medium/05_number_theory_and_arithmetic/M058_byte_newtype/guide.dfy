/* Guide for M058 (Byte newtype).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). Some probes are a
    broken alternative on purpose (a value that may leave the newtype's range).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/05_number_theory_and_arithmetic/M058_byte_newtype/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M058` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no bytes, no sums).
Assumed: Dafny basics (methods, functions, `requires`/`ensures`, `if`, `for` loops, sequences).
*/
module M058Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Pct is a percentage: a NEW numeric type whose values are the integers 0 .. 100. It is not int:
  // a Pct and an int do not mix without a conversion (`p as int`, `n as Pct`).
  newtype Pct = x: int | 0 <= x <= 100

  // MinPct(p, q) = the smaller of two percentages.
  function MinPct(p: Pct, q: Pct): Pct { if p < q then p else q }

  // ==== Part R ===============================================================================

  // R1 · `newtype Pct = x: int | 0 <= x <= 100` changes the CONTEXT: for every value p of type Pct
  // the verifier knows the constraint, 0 <= p as int <= 100, wherever p appears; for a plain int x
  // it knows nothing. Literals such as 100 can be Pct values, and Pct values compare with < and <=
  // directly. But a Pct is not an int: to use one as an int, write `p as int`.
  method R1_bounded(p: Pct, x: int) returns (n: int)
    ensures 0 <= n <= 100
  {
    n := x;
    // ? assert x <= 100;
    // ? assert p <= 100;
    // ? var k: int := p;
    n := p as int;              // ◀ R1
  }

  // R2 · arithmetic on Pct values (`p + q`, `p - q`) changes the GOAL LIST: the result must satisfy
  // the constraint again (there is no wrap-around), reported as "result of operation might violate
  // newtype constraint". Inside a branch the verifier knows the branch condition, so a test written
  // in int can supply that goal. The test itself must not compute an out-of-range Pct:
  // `p + p <= 100` already fails.
  method R2_double_if_fits(p: Pct) returns (r: Pct)
    ensures r as int == if p as int * 2 <= 100 then p as int * 2 else p as int
  {
    r := p;
    // ? var bad := p + p;
    // ? var fits := p + p <= 100;
    if p as int * 2 <= 100 {
      // ? assert p as int + p as int <= 100;
      r := p + p;                              // ◀ R2
    }
  }

  // R3 · widen, compute, narrow. `p as int` (widening) always succeeds. `e as Pct` (narrowing)
  // changes the GOAL LIST: it adds the goal "e satisfies Pct's constraint", reported as "result of
  // operation might violate newtype constraint". So compute an intermediate value that may leave
  // the range (here p * q, up to 10000) in int, and narrow only the final result.
  method R3_percent_of(p: Pct, q: Pct) returns (r: Pct)
    ensures r as int == p as int * q as int / 100
  {
    r := 0;
    // ? var bad := p * q / 100;
    // ? var early := (p as int * q as int) as Pct;
    r := (p as int * q as int / 100) as Pct;   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + a loop: the minimum m of a sequence of percentages, by a running minimum.
  //   start: m := 100, the largest Pct (R1);
  //   invariant: every element already scanned is >= m (the postcondition with |s| replaced by i);
  //   in the body: m := MinPct(m, s[i]). m only moves DOWN, so the elements scanned before stay
  //   >= m, and the new m is <= s[i].
  method W1_running_min(s: seq<Pct>) returns (m: Pct)
    ensures forall k :: 0 <= k < |s| ==> m <= s[k]
  {
    m := 100;
    for i := 0 to |s|
      invariant forall k :: 0 <= k < i ==> m <= s[k]   // ◀ W1
    {
      m := MinPct(m, s[i]);
      // ? assert m <= s[i];
    }
  }
}
