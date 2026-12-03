/* Guide for M018 (Elements to set).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M018_elements_to_set/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M018` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no arrays: squares of indices).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sets `{}`, `in`).
*/
module M018Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Sq(k) = k * k. The sets below collect the values Sq(k) for k in an index range 0 .. n - 1.
  function Sq(k: int): int { k * k }

  // ==== Part R ===============================================================================

  // R1 · `set k | 0 <= k < n :: F(k)` is the set of the values F(k) for the indices k in the range.
  // What the verifier knows about it is membership: x is in it exactly when some k in the range
  // has F(k) == x. To show a value is a member it needs that k (a witness). A goal that names
  // F(2) is not enough (the probe); a known fact that names F(k), such as `assert F(3) == 9;`,
  // changes the CONTEXT and gives it the witness k = 3.
  lemma R1_witness(n: nat)
    requires n > 3
    ensures 9 in (set k | 0 <= k < n :: Sq(k))
  {
    // ? assert Sq(2) in (set k | 0 <= k < n :: Sq(k));
    assert Sq(3) == 9;                  // ◀ R1
  }

  // R2 · `invariant t == set k | 0 <= k < i :: F(k)` with `t := t + {F(i)}` in the body changes
  // the GOAL LIST (the loop's three goals). The invariant is the comprehension with the bound n
  // replaced by i. Sets are compared by their members automatically, so the verifier sees by
  // itself that adding F(i) turns the range 0 .. i - 1 into 0 .. i: the body needs no step.
  method R2_collect(n: nat) returns (t: set<int>)
    ensures t == set k | 0 <= k < n :: Sq(k)
  {
    t := {};
    // ? assert t == set k | 0 <= k < 0 :: Sq(k);
    for i := 0 to n
      invariant t == set k | 0 <= k < i :: Sq(k)      // ◀ R2
    {
      // ? assert t + {Sq(i)} == set k | 0 <= k < i + 1 :: Sq(k);
      t := t + {Sq(i)};
    }
  }

  // R3 · `|t|` (cardinality) with `invariant |t| <= i` changes the GOAL LIST. The verifier knows
  // |{}| == 0 and |t + {x}| <= |t| + 1 (equal only when x is new). It does NOT know the size of a
  // comprehension: |set k | … :: F(k)| is just a number to it. So a size bound is built up by a
  // loop: `invariant |t| <= i` holds at i = 0, and each pass adds at most one element.
  method R3_card(n: nat) returns (t: set<int>)
    ensures |t| <= n
  {
    // ? assert |set k | 0 <= k < n :: Sq(k)| <= n;
    t := {};
    // ? assert |t| == 0;
    for i := 0 to n
      invariant |t| <= i                            // ◀ R3
    {
      // ? assert |t + {Sq(i)}| <= |t| + 1;
      // ? assert |t + {Sq(i)}| == |t| + 1;
      t := t + {Sq(i)};
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: collect the squares of the EVEN indices only, and bound the set's size.
  //   invariant 1: t is the comprehension (with the filter) over 0 .. i - 1 (R2);
  //   invariant 2: |t| is at most the number of passes that added something (R3).
  method W1_even_squares(n: nat) returns (t: set<int>)
    ensures t == set k | 0 <= k < n && k % 2 == 0 :: Sq(k)
    ensures |t| <= (n + 1) / 2
  {
    t := {};
    for i := 0 to n
      invariant t == set k | 0 <= k < i && k % 2 == 0 :: Sq(k)   // ◀ W1
      invariant |t| <= (i + 1) / 2                               // ◀ W1
    {
      if i % 2 == 0 {
        t := t + {Sq(i)};
      }
    }
  }
}
