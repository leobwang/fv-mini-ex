/* Guide for M142 (Selective-repeat receive ring).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/12_network_protocols/M142_sr_ring_buffer_receiver/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M142` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no packets, no ring, no window).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `while` loops with invariants,
datatypes and datatype update `d.(f := v)`, sequences and slices, `%`).
*/
module M142Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Count(s, x) = how many times x occurs in s. Like most recursive spec functions on sequences, it
  // peels off the LAST element.
  ghost function Count(s: seq<int>, x: int): nat
  {
    if |s| == 0 then 0 else Count(s[..|s| - 1], x) + (if s[|s| - 1] == x then 1 else 0)
  }

  // CountFront: what taking the FIRST element off s does to Count, for every x at once. Count
  // peels the last element, so this takes an induction; the lemma does it once, and every use
  // below is a call. (A given fact of the guide: read it, nothing to toggle here.)
  lemma {:induction false} CountFront(s: seq<int>)
    requires |s| > 0
    ensures forall x :: Count(s, x) == Count(s[1..], x) + (if s[0] == x then 1 else 0)
  {
    if |s| > 1 {
      var t := s[..|s| - 1];
      CountFront(t);
      assert s[1..][..|s| - 2] == t[1..];
    }
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases e` on a loop changes the GOAL LIST: every pass must make e smaller, and e must
  // stay at or above 0. Dafny guesses a measure only from a comparison guard (`i < n`); for a guard
  // such as `s[i] != 0` it guesses none, so the loop needs one. The measure may mention ghost
  // values (here m, the position of a 0 the caller knows about): a measure is never compiled.
  method R1_measure(s: seq<int>, ghost m: nat) returns (i: nat)
    requires m < |s| && s[m] == 0
    ensures i < |s| && s[i] == 0
  {
    i := 0;
    while s[i] != 0
      invariant i <= m
      decreases m - i   // ◀ R1
    {
      i := i + 1;
    }
  }

  // R2 · a bound invariant `i <= m` changes the GOAL LIST: it must be kept by every pass, so the
  // pass that starts at i == m must not exist. It does not, because the cell at the bound stops
  // the guard (s[m] == 0). The invariant is then known after the loop (`i <= m`, a bound on how
  // far the loop went), and it keeps the index s[i] and the measure m - i in range.
  method R2_bound(s: seq<int>, ghost m: nat) returns (i: nat)
    requires m < |s| && s[m] == 0
    ensures i <= m
  {
    i := 0;
    while s[i] != 0
      invariant i <= m   // ◀ R2
      decreases m - i
    {
      // ? assert i < m;
      i := i + 1;
    }
  }

  // R3 · `x % 4` with a literal modulus changes the CONTEXT: Dafny knows the remainder is in
  // 0..3, and that two numbers less than 4 apart have different remainders, with no step. So
  // writing entry a % 4 of a 4-entry sequence leaves entry b % 4 alone. With a variable modulus n
  // the same fact is not found.
  lemma R3_mod(a: int, b: int, t: seq<int>)
    requires a < b < a + 4 && |t| == 4
  {
    // ? assert a % 4 != b % 4;
    // ? assert t[a % 4 := 7][b % 4] == t[b % 4];
  }

  lemma R3_var(a: int, b: int, n: int)
    requires 0 < n && a < b < a + n
  {
    // ? assert a % n != b % n;
  }

  // R4 · a lemma call `CountFront(t);` before an update changes the CONTEXT: its `ensures` at the
  // current t become known, here for every x at once. Placed just before `t := t[1..]`, it tells
  // the verifier what one pass does to Count, which it cannot work out by itself, and the loop
  // invariant "nothing counted is lost" is kept.
  method R4_drain(s: seq<int>, x: int) returns (c: nat)
    ensures c == Count(s, x)
  {
    var t := s;
    c := 0;
    while t != []
      invariant c + Count(t, x) == Count(s, x)
      decreases |t|
    {
      // ? assert Count(t, x) == Count(t[1..], x) + (if t[0] == x then 1 else 0);
      CountFront(t);   // ◀ R4
      if t[0] == x { c := c + 1; }
      t := t[1..];
    }
  }

  // R5 · `assert Lit(s, k);` (mentioning a term) changes the CONTEXT. A `forall` fact in the
  // context, here `forall j :: b <= j ==> !Lit(s, j)`, is used only at terms Lit(s, t) already in
  // the proof. The `requires` says s[k], which is what Lit(s, k) unfolds to, but never the term
  // Lit(s, k) itself, so the fact is not used at k. The assert proves Lit(s, k) and puts the
  // term in; then the fact rules out b <= k.
  ghost predicate Lit(s: seq<bool>, j: int)
  {
    0 <= j < |s| && s[j]
  }

  method R5_mention(s: seq<bool>, k: nat, b: nat)
    requires k < |s| && s[k]
    requires forall j :: b <= j ==> !Lit(s, j)
    ensures k < b
  {
    // ? assert k < b;
    assert Lit(s, k);   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R4 on a datatype value. A Tray holds a row of numbers and a hit counter. Take
  // moves the front number out of the row and counts it if it equals x; it needs a nonempty row.
  // W1_until_zero takes until the front is 0, which the caller knows sits at position m.
  //   invariant 1: the 0 is still ahead (the rest of the row is a suffix that still contains
  //                position m). It makes the guard's p.row[0] and Take's `requires` provable,
  //                and it is the bound that stops the loop (R2);
  //   invariant 2: nothing counted is lost: hits plus what is still in the row (R4 keeps it);
  //   measure: the row gets shorter (R1).
  datatype Tray = Tray(row: seq<int>, hits: nat)

  function Take(p: Tray, x: int): Tray
    requires p.row != []
  {
    Tray(p.row[1..], p.hits + (if p.row[0] == x then 1 else 0))
  }

  method W1_until_zero(p0: Tray, x: int, ghost m: nat) returns (p: Tray)
    requires m < |p0.row| && p0.row[m] == 0
    ensures p.row != [] && p.row[0] == 0
    ensures p.hits + Count(p.row, x) == p0.hits + Count(p0.row, x)
  {
    p := p0;
    while p.row[0] != 0
      invariant |p0.row| - |p.row| <= m && p.row == p0.row[|p0.row| - |p.row|..]   // ◀ W1
      invariant p.hits + Count(p.row, x) == p0.hits + Count(p0.row, x)               // ◀ W1
      decreases |p.row|
    {
      CountFront(p.row);   // ◀ W1
      p := Take(p, x);
    }
  }
}
