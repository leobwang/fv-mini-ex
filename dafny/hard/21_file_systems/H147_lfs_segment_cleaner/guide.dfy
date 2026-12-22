/* Guide for H147 (LFS segment cleaner).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/21_file_systems/H147_lfs_segment_cleaner/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H147` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a parcel belt and a parcel rack (no segments, no summary, no
pointers into a disk).
Assumed: Dafny basics (methods and lemmas with `requires`/`ensures`, `for` loops with invariants,
sequences, sets and set comprehensions `set x | R(x)`, the size `|S|` of a finite set).
*/
module H147Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A parcel sorter. belt[x] is the destination code of the parcel at position x on the belt.
  // To(belt, d): the positions of the parcels bound for d. Bound(belt, d, n): those among the
  // first n positions. A rack is a seq of shelves; rack[r][c] is the code of the parcel at place
  // c of shelf r.
  ghost function To(belt: seq<nat>, d: nat): set<nat> {
    set x: nat | x < |belt| && belt[x] == d
  }

  ghost function Bound(belt: seq<nat>, d: nat, n: nat): set<nat> {
    set x: nat | x < |belt| && x < n && belt[x] == d
  }

  // ==== Part R ===============================================================================

  // R1 · `assert x in S;` (a witness) changes the CONTEXT. From S == {} the verifier knows only
  // that S has no members; to use it at one x it must see the term `x in S`, and it never invents
  // that term. Inside a forall statement, suppose the opposite and assert the membership: the
  // case becomes impossible, and the forall statement concludes the fact for every x.
  lemma R1_witness(belt: seq<nat>, d: nat)
    requires To(belt, d) == {}
    ensures forall x: nat :: x < |belt| ==> belt[x] != d
  {
    forall x: nat | x < |belt| ensures belt[x] != d {
      if belt[x] == d {
        assert x in To(belt, d);   // ◀ R1
      }
    }
  }

  // R2 · `assert A == B + {v};` on set comprehensions changes the CONTEXT. The verifier knows
  // each comprehension's members, but it never relates two different comprehensions by itself,
  // so it cannot compare their sizes. After the assert (checked member by member), |A| is
  // |B| + 1 with no further step, because it also sees that v is not in B.
  lemma R2_one_more(belt: seq<nat>, d: nat, j: nat)
    requires j < |belt| && belt[j] == d
    ensures |Bound(belt, d, j + 1)| == |Bound(belt, d, j)| + 1
  {
    // ? assert j !in Bound(belt, d, j);
    // ? assert |Bound(belt, d, j)| < |Bound(belt, d, j + 1)|;
    assert Bound(belt, d, j + 1) == Bound(belt, d, j) + {j};   // ◀ R2
  }

  // R3 · `assert A == B;` for two descriptions of one set changes the CONTEXT. Bound(belt, d, n)
  // for n >= |belt| has exactly the members of To(belt, d) (the extra bound x < n cuts nothing),
  // but they are different comprehensions to the verifier until it is told they are equal.
  // Afterwards their sizes are equal.
  lemma R3_same_members(belt: seq<nat>, d: nat, n: nat)
    requires n >= |belt|
    ensures |Bound(belt, d, n)| == |To(belt, d)|
  {
    // ? assert forall x: nat :: x in Bound(belt, d, n) <==> x in To(belt, d);
    assert Bound(belt, d, n) == To(belt, d);   // ◀ R3
  }

  // R4 · a second cursor `w` with `invariant w <= j` changes the CONTEXT. The `for` loop bounds
  // its own counter j, but nothing bounds a variable the body only sometimes increments. With
  // w <= j (and j < |belt| in the body), writing at w is in range. Here w is where the next
  // parcel for d goes in the tray.
  method R4_two_cursors(belt: seq<nat>, d: nat) returns (tray: seq<nat>, w: nat)
    ensures |tray| == |belt| && w <= |belt|
  {
    tray := seq(|belt|, _ => 0);
    w := 0;
    for j := 0 to |belt|
      invariant |tray| == |belt|
      invariant w <= j          // ◀ R4
    {
      if belt[j] == d {
        tray := tray[w := j];
        w := w + 1;
      }
    }
  }

  // R5 · a case-split invariant changes the GOAL LIST: `forall x :: if <already handled> then
  // <new value> else <old value>`. A loop that changes some entries and leaves the others must
  // say, for every entry, which of the two it is so far. At j = 0 nothing is handled, so every
  // entry is old; after the loop "handled" covers every position it should.
  method R5_relabel(belt: seq<nat>, d: nat, e: nat) returns (belt2: seq<nat>)
    ensures |belt2| == |belt|
    ensures forall x: nat :: x < |belt| ==> if belt[x] == d then belt2[x] == e else belt2[x] == belt[x]
  {
    belt2 := belt;
    for j := 0 to |belt|
      invariant |belt2| == |belt|
      invariant forall x: nat :: x < |belt| ==> if x < j && belt[x] == d then belt2[x] == e else belt2[x] == belt[x]   // ◀ R5
    {
      if belt[j] == d {
        belt2 := belt2[j := e];
      }
    }
  }

  // R6 · a nested update, the shelf first (`var row: seq<nat> := g[r][c := v];`), then the rack
  // (`g2 := g[r := row];`), changes the CONTEXT: g2[r][c] is v, every other place of every shelf
  // keeps its value, and all lengths stay. The shelf g2[r] as a whole is NOT g[r] (one place
  // differs). No step: the probes show what is known. (The type on row is needed when the new
  // value is a parameter, like v here, or a call: written in one line, g[r := g[r][c := v]] is a
  // type error, see the cheatsheet's Traps.)
  method R6_nested(g: seq<seq<nat>>, r: nat, c: nat, v: nat) returns (g2: seq<seq<nat>>)
    requires r < |g| && c < |g[r]|
  {
    var row: seq<nat> := g[r][c := v];
    g2 := g[r := row];
    // ? assert |g2| == |g| && |g2[r]| == |g[r]|;
    // ? assert g2[r][c] == v;
    // ? assert forall i: nat, k: nat :: i < |g| && k < |g[i]| && (i, k) != (r, c) ==> g2[i][k] == g[i][k];
    // ? assert g2[r] == g[r];
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R2 + R3: load the tray. Copy the position of every parcel for d into the tray,
  // packed from the front, and count them. The count is a set size, kept with one set equality
  // per pass (R2 when the parcel is for d, R3 when not) and one after the loop (R3).
  method W1_load(belt: seq<nat>, d: nat) returns (tray: seq<nat>, w: nat)
    ensures |tray| == |belt| && w <= |belt| && w == |To(belt, d)|
    ensures forall y: nat :: y < w ==> tray[y] < |belt| && belt[tray[y]] == d
  {
    tray := seq(|belt|, _ => 0);
    w := 0;
    for j := 0 to |belt|
      invariant |tray| == |belt| && w <= j
      invariant w == |Bound(belt, d, j)|                                            // ◀ W1
      invariant forall y: nat :: y < w ==> tray[y] < |belt| && belt[tray[y]] == d   // ◀ W1
    {
      if belt[j] == d {
        assert Bound(belt, d, j + 1) == Bound(belt, d, j) + {j};   // ◀ W1
        tray := tray[w := j];
        w := w + 1;
      } else {
        assert Bound(belt, d, j + 1) == Bound(belt, d, j);         // ◀ W1
      }
    }
    assert Bound(belt, d, |belt|) == To(belt, d);                   // ◀ W1
  }

  // W2 · R5 + R6: re-route one shelf. Every parcel for d on shelf r gets code e; every other
  // place of the rack keeps its code. The loop walks the shelf; each change is a nested update,
  // and the invariants keep the shape and say, place by place, changed or untouched.
  method W2_reroute(rack: seq<seq<nat>>, r: nat, d: nat, e: nat) returns (rack2: seq<seq<nat>>)
    requires r < |rack|
    ensures |rack2| == |rack| && forall i: nat :: i < |rack| ==> |rack2[i]| == |rack[i]|
    ensures forall i: nat, k: nat :: i < |rack| && k < |rack[i]| ==>
              if i == r && rack[i][k] == d then rack2[i][k] == e else rack2[i][k] == rack[i][k]
  {
    rack2 := rack;
    for c := 0 to |rack[r]|
      invariant |rack2| == |rack| && forall i: nat :: i < |rack| ==> |rack2[i]| == |rack[i]|   // ◀ W2
      invariant forall i: nat, k: nat :: i < |rack| && k < |rack[i]| ==> if i == r && k < c && rack[i][k] == d then rack2[i][k] == e else rack2[i][k] == rack[i][k]   // ◀ W2
    {
      if rack[r][c] == d {
        var shelf: seq<nat> := rack2[r][c := e];
        rack2 := rack2[r := shelf];
      }
    }
  }
}
