/* Guide for H145 (fsck: clone multiply-claimed blocks).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/21_file_systems/H145_fsck_clone_duplicate_blocks/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H145` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no inodes, no blocks, no pool).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences and
slices, `x in s` on sequences and sets, datatypes).
*/
module H145Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A mailroom. bags[r] is the list of parcels in mail bag r; a parcel is a number (its weight,
  // or its tracking number). Parcels are handled in a fixed order: bag by bag, and front to back
  // within a bag. Earlier(r1, s1, r, s): parcel (r1, s1) is handled before parcel (r, s).
  predicate Earlier(r1: nat, s1: nat, r: nat, s: nat)
  {
    r1 < r || (r1 == r && s1 < s)
  }

  // A scale error shows up as a negative weight; clamping turns it into 0.
  function Clamp(w: int): int { if w < 0 then 0 else w }

  // Clamped(bags, out, r, s): out has the shape of bags, every parcel handled before (r, s) holds
  // its clamped weight, and every later parcel is untouched.
  ghost predicate Clamped(bags: seq<seq<int>>, out: seq<seq<int>>, r: nat, s: nat)
  {
    && |out| == |bags| && (forall r1: nat :: r1 < |bags| ==> |out[r1]| == |bags[r1]|)
    && (forall r1: nat, s1: nat :: r1 < |bags| && s1 < |bags[r1]| ==>
          out[r1][s1] == if Earlier(r1, s1, r, s) then Clamp(bags[r1][s1]) else bags[r1][s1])
  }

  // Met(bags, x, r, s): some parcel handled before (r, s) has number x.
  ghost predicate Met(bags: seq<seq<int>>, x: int, r: nat, s: nat)
  {
    exists r1: nat, s1: nat :: r1 < |bags| && s1 < |bags[r1]| && Earlier(r1, s1, r, s) && bags[r1][s1] == x
  }

  // Size(bags): the number of parcels, counted from the FRONT bag.
  ghost function Size(bags: seq<seq<int>>): nat
  {
    if |bags| == 0 then 0 else |bags[0]| + Size(bags[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · ONE predicate as the invariant of BOTH nested loops changes the GOAL LIST. The predicate
  // takes the position (r, s) of the next parcel; the outer loop keeps it at (r, 0), the inner
  // loop at (r, s). The inner loop's first state, (r, 0), is the outer invariant itself; its last
  // state, (r, |bags[r]|), is the outer invariant at r + 1 (the probe), because Earlier(r1, s1,
  // r, |bags[r]|) and Earlier(r1, s1, r + 1, 0) hold for the same parcels. So the row change
  // needs no step.
  method R1_clamp(bags: seq<seq<int>>) returns (out: seq<seq<int>>)
    ensures Clamped(bags, out, |bags|, 0)
  {
    out := bags;
    for r := 0 to |bags|
      invariant Clamped(bags, out, r, 0)         // ◀ R1
    {
      for s := 0 to |bags[r]|
        invariant Clamped(bags, out, r, s)       // ◀ R1
      {
        if out[r][s] < 0 { out := out[r := out[r][s := 0]]; }
      }
      // ? assert Clamped(bags, out, r + 1, 0);
    }
  }

  // R2 · a method call changes the CONTEXT: at `out2 := R2_step(…);` the caller learns R2_step's
  // ensures and nothing about its body. So the call is a proof boundary: the step is proved once,
  // inside R2_step, and the loop's proof sees only one fact. Large proofs stay within the
  // verifier's resource limit this way, one method per loop level. Without the ensures, the
  // caller knows nothing about out2, and its invariant breaks.
  method R2_step(bags: seq<seq<int>>, out: seq<seq<int>>, r: nat, s: nat) returns (out2: seq<seq<int>>)
    requires r < |bags| && s < |bags[r]| && Clamped(bags, out, r, s)
    ensures Clamped(bags, out2, r, s + 1)      // ◀ R2
  {
    out2 := if out[r][s] < 0 then out[r := out[r][s := 0]] else out;
  }

  method R2_row(bags: seq<seq<int>>, out: seq<seq<int>>, r: nat) returns (out2: seq<seq<int>>)
    requires r < |bags| && Clamped(bags, out, r, 0)
    ensures Clamped(bags, out2, r + 1, 0)
  {
    out2 := out;
    for s := 0 to |bags[r]|
      invariant Clamped(bags, out2, r, s)
    {
      out2 := R2_step(bags, out2, r, s);
      // ? assert out2[r][s] == Clamp(bags[r][s]);
    }
  }

  // R3 · a compiled set as the record of an exists changes the CONTEXT. The invariant
  // `forall x: int :: x in seen <==> Met(bags, x, r, s)` lets code ask `bags[r][s] in seen` (a
  // compiled test) where the spec means "some earlier parcel has this number" (a ghost exists).
  // Adding the current number keeps it: for the new position (r, s + 1) the verifier finds the
  // witness (r, s) by itself (the first probe). A witness from before (r, s) still works for
  // (r, s + 1), and the verifier sees that by itself too.
  method R3_numbers(bags: seq<seq<int>>) returns (seen: set<int>)
    ensures forall x: int :: x in seen <==> Met(bags, x, |bags|, 0)
  {
    seen := {};
    for r := 0 to |bags|
      invariant forall x: int :: x in seen <==> Met(bags, x, r, 0)         // ◀ R3
    {
      for s := 0 to |bags[r]|
        invariant forall x: int :: x in seen <==> Met(bags, x, r, s)       // ◀ R3
      {
        // ? assert Met(bags, bags[r][s], r, s + 1);
        // ? assert bags[r][s] in seen <==> Met(bags, bags[r][s], r, s);
        seen := seen + {bags[r][s]};
      }
    }
  }

  // R4 · a budget that counts what is LEFT changes the GOAL LIST. Size recurses on the front, so
  // the verifier unfolds Size(bags[r..]) one bag by itself (the probe): it is |bags[r]| plus
  // Size(bags[r + 1..]). The cursor p plus what is left never exceeds the roll, with s parcels of
  // the current bag already done:  p + Size(bags[r..]) <= |roll| + s. Every parcel may take a
  // ticket, so roll[p] is in range whenever one is taken (s < |bags[r]| <= Size(bags[r..])).
  method R4_tickets(bags: seq<seq<int>>, roll: seq<int>) returns (p: nat)
    requires Size(bags) <= |roll|
    ensures p <= |roll|
  {
    p := 0;
    for r := 0 to |bags|
      invariant p + Size(bags[r..]) <= |roll|          // ◀ R4
    {
      for s := 0 to |bags[r]|
        invariant p + Size(bags[r..]) <= |roll| + s    // ◀ R4
      {
        // ? assert Size(bags[r..]) == |bags[r]| + Size(bags[r + 1..]);
        if bags[r][s] < 0 {
          var ticket := roll[p];
          p := p + 1;
        }
      }
    }
  }

  // R5 · a nested update `t[r := t[r][s := v]]` changes the CONTEXT: cell (r, s) is now v, and
  // every other row, every other cell of row r, and all the lengths keep their values. No step is
  // needed; the probes show what the verifier knows right after it.
  method R5_update(t: seq<seq<int>>, r: nat, s: nat, v: int) returns (u: seq<seq<int>>)
    requires r < |t| && s < |t[r]|
  {
    u := t[r := t[r][s := v]];
    // ? assert u[r][s] == v;
    // ? assert |u| == |t| && |u[r]| == |t[r]|;
    // ? assert forall r1: nat :: r1 < |t| && r1 != r ==> u[r1] == t[r1];
    // ? assert forall s1: nat :: s1 < |t[r]| && s1 != s ==> u[r][s1] == t[r][s1];
  }

  // R6 · "pairwise distinct so far" changes the GOAL LIST, and needs a partner. The invariant
  // `forall a: nat, b: nat :: a < b < |out| ==> out[a] != out[b]` is kept by appending a value v
  // only if v differs from EVERY element already in out. The loop learns that from a record:
  // seen holds exactly the elements of out, so `v !in seen` says v is new. Without the record
  // the distinctness invariant is not maintained.
  method R6_distinct(xs: seq<int>) returns (out: seq<int>)
    ensures forall a: nat, b: nat :: a < b < |out| ==> out[a] != out[b]
  {
    out := [];
    var seen: set<int> := {};
    for j := 0 to |xs|
      invariant forall x: int :: x in seen <==> x in out                          // ◀ R6
      invariant forall a: nat, b: nat :: a < b < |out| ==> out[a] != out[b]       // ◀ R6
    {
      if xs[j] !in seen {
        out := out + [xs[j]];
        seen := seen + {xs[j]};
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3 + R6: the list of parcel numbers in the order they first appear, each once.
  // One predicate Firsts serves both loops (R1). It says: seen records the numbers met so far
  // (R3), out holds exactly the numbers in seen, and out is pairwise distinct (R6). The result is
  // a NEW list, not the bags rewritten in place, and nothing is ever replaced.
  ghost predicate Firsts(bags: seq<seq<int>>, out: seq<int>, seen: set<int>, r: nat, s: nat)
  {
    && (forall x: int :: x in seen <==> Met(bags, x, r, s))
    && (forall x: int :: x in seen <==> x in out)
    && (forall a: nat, b: nat :: a < b < |out| ==> out[a] != out[b])
  }

  method W1_firsts(bags: seq<seq<int>>) returns (out: seq<int>)
    ensures forall a: nat, b: nat :: a < b < |out| ==> out[a] != out[b]
    ensures forall x: int :: x in out <==> Met(bags, x, |bags|, 0)
  {
    out := [];
    var seen: set<int> := {};
    for r := 0 to |bags|
      invariant Firsts(bags, out, seen, r, 0)            // ◀ W1
    {
      for s := 0 to |bags[r]|
        invariant Firsts(bags, out, seen, r, s)          // ◀ W1
      {
        if bags[r][s] !in seen {
          out := out + [bags[r][s]];
          seen := seen + {bags[r][s]};
        }
      }
    }
  }
}
