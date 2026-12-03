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

  // High(s) = how many entries of s are at least 50, counted from the END of s: the last entry
  // is split off. It is ghost: usable in contracts, invariants and asserts, not in running code.
  ghost function High(s: seq<Pct>): int
  {
    if |s| == 0 then 0 else High(s[..|s| - 1]) + (if s[|s| - 1] >= 50 then 1 else 0)
  }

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

  // R4 · `assert s[..k + 1][..k] == s[..k];` changes the CONTEXT. High splits off the LAST entry,
  // so High(s[..k + 1]) unfolds to High(s[..k + 1][..k]) + (one more if s[k] >= 50). To connect
  // that to High(s[..k]), the verifier needs "s[..k + 1] without its last entry is s[..k]". It does
  // not see that by itself: the assert makes it compare the two sequences entry by entry
  // (extensionality).
  lemma R4_unfold(s: seq<Pct>, k: nat)
    requires k < |s|
    ensures High(s[..k + 1]) == High(s[..k]) + (if s[k] >= 50 then 1 else 0)
  {
    // ? assert High(s[..k + 1]) == High(s[..k + 1][..k]) + (if s[k] >= 50 then 1 else 0);
    assert s[..k + 1][..k] == s[..k];     // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R4 + a loop: High(s), capped at 100, as a Pct (a count above 100 is not a Pct).
  //   start: c := 0 (R1);
  //   invariant: c is the capped count of the entries scanned so far (the postcondition with s
  //   replaced by the prefix s[..i]);
  //   in the body: unfold High one entry (R4), then count s[i] only while c < 100, which also makes
  //   c + 1 safe (R2). Once the true count passes 100, c stays 100;
  //   after the loop: the invariant speaks of s[..|s|]; assert that it is s.
  // High is ghost, so computing c straight from the postcondition is not running code (probe 1).
  method W1_capped_high(s: seq<Pct>) returns (c: Pct)
    ensures c as int == if High(s) > 100 then 100 else High(s)
  {
    c := 0;
    // ? c := (if High(s) > 100 then 100 else High(s)) as Pct;
    for i := 0 to |s|
      invariant c as int == if High(s[..i]) > 100 then 100 else High(s[..i])   // ◀ W1
    {
      assert s[..i + 1][..i] == s[..i];                                         // ◀ W1
      if s[i] >= 50 && c < 100 {
        c := c + 1;
      }
    }
    // ? assert c as int == if High(s[..|s|]) > 100 then 100 else High(s[..|s|]);
    // ? assert High(s[..|s|]) == High(s);
    assert s[..|s|] == s;                                                       // ◀ W1
  }
}
