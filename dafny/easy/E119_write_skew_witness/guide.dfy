/* Guide for E119 (Write skew under snapshot isolation).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole lemma shows an alternative proof on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E119_write_skew_witness/guide.dfy` verifies the
    file as it stands; `tools/guide_sync.py -v dafny E119` runs every experiment and prints what
    it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a two-register swap (no doctors, no transactions).
Assumed: Dafny basics (lemmas with `requires` and `ensures`, `assert`, `predicate`/`function`,
`if … then … else`), maps `map<K, V>` with literals `map[k := v]`, lookup `m[k]` and `.Keys`, and
subset types `type T = x: X | P(x)`.
*/
module E119Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Reg = a store with one register, key 0, always present. Pos says the register is positive;
  // Dec lowers it by one. Halve, used in R2, writes half the register back when it is at least 2.
  type Reg = m: map<nat, int> | 0 in m witness map[0 := 0]
  predicate Pos(r: Reg) { r[0] > 0 }
  function Dec(r: Reg): Reg { r[0 := r[0] - 1] }
  function Halve(r: Reg): map<nat, int> { if r[0] >= 2 then map[0 := r[0] / 2] else map[] }

  // Pair = a store with registers 0 and 1. Both computes the two writes "0 := old 1" and
  // "1 := old 0" from the same state p and merges them (a swap). OneThenOther applies the first
  // write, then computes the second from the result.
  type Pair = m: map<nat, int> | 0 in m && 1 in m witness map[0 := 0, 1 := 0]
  function Both(p: Pair): Pair { p + map[0 := p[1]] + map[1 := p[0]] }
  function OneThenOther(p: Pair): Pair { var q := p + map[0 := p[1]]; q + map[1 := q[0]] }

  // ==== Part R ===============================================================================

  // R1 · `assert P(t);` before an `exists x :: P(x)` goal changes the CONTEXT. The verifier never
  // invents a witness: it tries only values that already occur in the proof, inside the function
  // applications it watches for that exists. Asserting the whole body at a concrete r puts r there,
  // and the exists follows. Naming r alone, or asserting only one conjunct, may not be enough:
  // here Pos(r) is not watched (it would also match Pos(Dec(r)) and loop), so `assert Pos(r);`
  // does not count. A wrong witness makes the assert itself fail.
  lemma R1_witness()
    ensures exists r: Reg :: Pos(r) && !Pos(Dec(r))
  {
    // ? var bad: Reg := map[1 := 1];
    var r: Reg := map[0 := 1];
    // ? assert Pos(map[0 := 5]) && !Pos(Dec(map[0 := 5]));
    assert Pos(r) && !Pos(Dec(r));                  // ◀ R1
  }
  // ? lemma R1_name_only() ensures exists r: Reg :: Pos(r) && !Pos(Dec(r)) { var r: Reg := map[0 := 1]; }
  // ? lemma R1_one_conjunct() ensures exists r: Reg :: Pos(r) && !Pos(Dec(r)) { var r: Reg := map[0 := 1]; assert Pos(r); }

  // R2 · map merge `a + b` and disjoint key sets `a.Keys !! b.Keys` change nothing by themselves:
  // the CONTEXT already knows them. In `a + b` the keys of both are present, and on a shared key
  // the right map wins. `A !! B` says the sets A and B have no common member. On literals, and on
  // functions applied to literals (an `if` included), the verifier works the values out with no
  // step. (This entry has no step: every probe is either known or false.)
  lemma R2_merge(r: Reg)
  {
    // ? assert (r + map[0 := 7])[0] == 7;
    // ? assert (map[0 := 7] + r)[0] == 7;
    // ? assert (r + map[])[0] == r[0];
    // ? assert map[0 := 1].Keys !! map[1 := 1].Keys;
    // ? assert map[0 := 1].Keys !! map[0 := 2].Keys;
    // ? assert Halve(map[0 := 6]) == map[0 := 3];
    // ? assert Halve(map[0 := 1]).Keys == {};
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: computing both writes from one state differs from running them one after the
  // other. On p = {0: 1, 1: 2}, Both swaps the registers and OneThenOther copies register 1 into
  // both. The values are worked out by themselves (R2); the witness needs the assert (R1). A
  // state with equal registers is no witness: both runs leave it unchanged.
  lemma W1_both_vs_sequential()
    ensures exists p: Pair :: Both(p) != OneThenOther(p)
  {
    var p: Pair := map[0 := 1, 1 := 2];
    // ? assert Both(p) == map[0 := 2, 1 := 1];
    // ? assert OneThenOther(p) == map[0 := 2, 1 := 2];
    assert Both(p) != OneThenOther(p);              // ◀ W1
  }
  // ? lemma W1_equal_registers() ensures exists p: Pair :: Both(p) != OneThenOther(p) { var p: Pair := map[0 := 3, 1 := 3]; assert Both(p) != OneThenOther(p); }
}
