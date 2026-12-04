/* Guide for M192 (ERC-20 supply conservation).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/16_trading_systems_and_ledgers/M192_erc20_supply_conservation/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M192` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (lockers, storage bins).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, sequences `s[1..]` and updates
`s[i := v]`) and classes: fields, `modifies this`, `old(field)`, a `ghost predicate Valid()
reads this` class invariant (E065, E067); the induction lemma for one updated entry of a
head-first sum (M043), which R1 repeats on lockers.
*/
module M192Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A row of lockers is a seq<bool>: true means rented. Rented(s) counts the rented lockers,
  // peeling off the FIRST element (head-first), like the exercise's Sum. Bit(b) is 1 for true.
  // A LockerBank object keeps the count in a field next to the row, with the class invariant
  // Inv(): the stored count is the real count.
  // A car park is a map from (level, bay) to the plate number parked there; an absent key is an
  // empty bay, and Plate reads it as 0.
  function Bit(b: bool): nat { if b then 1 else 0 }

  function Rented(s: seq<bool>): nat {
    if |s| == 0 then 0 else Bit(s[0]) + Rented(s[1..])
  }

  function Plate(m: map<(nat, nat), nat>, lv: nat, bay: nat): nat {
    if (lv, bay) in m then m[(lv, bay)] else 0
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call `R1_set(s[1..], i - 1, b);` changes the CONTEXT: the lemma's own
  // ensures for the tail becomes known (the induction hypothesis). With a head-first function,
  // changing entry i > 0 of s is changing entry i - 1 of the tail s[1..], and Dafny knows that
  // `s[i := b][1..] == s[1..][i - 1 := b]` by itself (the probe). At i == 0 the tail is
  // untouched and one unfolding of Rented on each side is enough, so that case needs no step.
  // `{:induction false}` turns off Dafny's own induction, so the call is the only hypothesis.
  lemma {:induction false} R1_set(s: seq<bool>, i: nat, b: bool)
    requires i < |s|
    ensures Rented(s[i := b]) == Rented(s) - Bit(s[i]) + Bit(b)
  {
    if i > 0 {
      // ? assert s[i := b][1..] == s[1..][i - 1 := b];
      R1_set(s[1..], i - 1, b);   // ◀ R1
    }
  }

  class LockerBank {
    var row: seq<bool>
    var count: nat

    ghost predicate Inv()
      reads this
    {
      count == Rented(row)
    }

    // R2 · a lemma call about a field changes the CONTEXT: its ensures at the value the field
    // has AT THE CALL. Call it before the assignment, while `row` still names the old row; it
    // then says what Rented of the updated row is, and Inv() for the new fields follows. After
    // `row := …`, `row` names the new row, and the same call would describe a further change.
    method R2_rent(i: nat)
      requires Inv() && i < |row| && !row[i]
      modifies this
      ensures Inv() && row == old(row)[i := true]
    {
      // ? assert Rented(row[i := true]) == count + 1;
      R1_set(row, i, true);       // ◀ R2
      row := row[i := true];
      count := count + 1;
    }

    // R3 · the same lemma call changes the CONTEXT with a lower bound. Rented returns a nat, so
    // the equation Rented(row[i := false]) == count - 1 also says count - 1 >= 0. That is the
    // fact a nat subtraction `count := count - 1` needs; nothing else gives it, since one
    // unfolding of Rented does not reach locker i.
    method R3_floor(i: nat)
      requires Inv() && i < |row| && row[i]
      ensures count >= 1
    {
      // ? assert count >= 1;
      R1_set(row, i, false);      // ◀ R3
    }
  }

  // R4 · a map update `m[(lv, bay) := p]` with a tuple key changes the CONTEXT: the key (lv, bay)
  // is present with value p, and every other key keeps its membership and value. A READ m[k]
  // is allowed only where k in m is known; for a key that may be absent, read through a guarded
  // function such as Plate (`if (lv, bay) in m then … else 0`). The first probe is the bare read:
  // it fails with "element might not be in domain". m2 starts as a copy of m and is then updated
  // in place, the way a map field is (`allow := allow[k := v]`). The second probe asks what the
  // update made known.
  method R4_repark(m: map<(nat, nat), nat>, lv: nat, bay: nat, p: nat)
    returns (m2: map<(nat, nat), nat>, was: nat)
    ensures was == Plate(m, lv, bay)
    ensures m2 == m[(lv, bay) := p]
  {
    was := Plate(m, lv, bay);
    // ? was := m[(lv, bay)];
    m2 := m;
    m2 := m2[(lv, bay) := p];     // ◀ R4
    // ? assert (lv, bay) in m2 && m2[(lv, bay)] == p;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2, twice: move a renter from locker i to locker j of a bank b. Two single-entry
  // updates, one after the other, each with its own lemma call just before it (on the row as it
  // is at that moment). The count does not change. (A method outside the class writes b's
  // fields, so it says `modifies b`; inside the class that is `modifies this`.)
  method W1_move(b: LockerBank, i: nat, j: nat)
    requires b.Inv() && i < |b.row| && j < |b.row| && b.row[i] && !b.row[j]
    modifies b
    ensures b.Inv() && b.count == old(b.count)
  {
    R1_set(b.row, i, false);      // ◀ W1
    b.row := b.row[i := false];
    R1_set(b.row, j, true);       // ◀ W1
    b.row := b.row[j := true];
  }

  // W2 · one item moves from storage bin i to bin j (i == j allowed: then nothing changes).
  // A value read before an update is stale after it. The method reads bin j's count up front;
  // the step re-reads it AFTER the first update, so the second write is right for every i and j.
  // Without the step, i = j = 0 and s = [5] give [6]: the write used the count from before the
  // item left. The probe makes the same mistake in one expression: s[j] is read before s[i] drops.
  method W2_bins(s: seq<int>, i: nat, j: nat) returns (r: seq<int>)
    requires i < |s| && j < |s|
    ensures |r| == |s|
    ensures forall k :: 0 <= k < |s| ==> r[k] == s[k] - (if k == i then 1 else 0) + (if k == j then 1 else 0)
  {
    var dst := s[j];
    r := s[i := s[i] - 1];
    dst := r[j];                  // ◀ W2
    r := r[j := dst + 1];
    // ? r := s[i := s[i] - 1][j := s[j] + 1];
  }
}
