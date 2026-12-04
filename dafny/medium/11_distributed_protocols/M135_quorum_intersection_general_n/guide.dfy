/* Guide for M135 (Quorums intersect for any n).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole lemma shows an alternative on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/11_distributed_protocols/M135_quorum_intersection_general_n/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M135` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on sets of odd numbers (no nodes, no quorums).
Assumed: Dafny basics (lemmas with `requires` and `ensures`, `if`, recursive functions, sets
`set<T>` with `in`, `+`, `*`, `-`, `<=` and size `|s|`), and E110 (calling a lemma).
*/
module M135Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Odds(k) = the first k odd numbers {1, 3, …, 2k - 1}, built recursively: each step adds the
  // next odd number, 2k - 1.
  ghost function Odds(k: nat): set<int>
  {
    if k == 0 then {} else Odds(k - 1) + {2 * k - 1}
  }

  // OddsBound: every member of Odds(k) lies strictly between 0 and 2k. It has no attribute, so
  // Dafny proves it by induction on k by itself: the empty body verifies.
  lemma OddsBound(k: nat)
    ensures forall x :: x in Odds(k) ==> 0 < x < 2 * k
  {
  }

  // ==== Part R ===============================================================================

  // R1 · `{:induction false}` and a recursive call `R1_odd(k - 1);` change the CONTEXT. With the
  // attribute, the lemma's own ensures at k - 1 (the induction hypothesis) is known only after
  // a call that you write; termination is checked at the call (k - 1 < k). Without the
  // attribute Dafny inducts by itself, and the same lemma verifies with an empty body.
  lemma {:induction false} R1_odd(k: nat)
    ensures forall x :: x in Odds(k) ==> x % 2 == 1
  {
    if k > 0 {
      R1_odd(k - 1);                                  // ◀ R1
    }
  }
  // ? lemma R1_auto(k: nat) ensures forall x :: x in Odds(k) ==> x % 2 == 1 { }

  // R2 · `requires x !in a` changes the CONTEXT: the size of `a + {x}` is known exactly only
  // when x is known to be new. With x !in a, |a + {x}| == |a| + 1 is known with no step.
  // Without it the verifier knows only |a + {x}| <= |a| + 1; even x in a does not give
  // |a + {x}| == |a| (the two probe lemmas below).
  lemma R2_add(a: set<int>, x: int)
    requires x !in a                                  // ◀ R2
    ensures |a + {x}| == |a| + 1
  {
  }
  // ? lemma R2_le(a: set<int>, x: int) ensures |a + {x}| <= |a| + 1 { }
  // ? lemma R2_old(a: set<int>, x: int) requires x in a ensures |a + {x}| == |a| { }

  // R3 · a disjoint split `assert a == (a * b) + (a - b);` changes the CONTEXT. The verifier
  // proves a set equation member by member, and it knows the size of a union of two disjoint
  // sets: |c + d| == |c| + |d| when c * d is empty. So the split gives |a| == |a * b| + |a - b|.
  // What it never does is count: a * b <= a is known, |a * b| <= |a| is not (the probe lemma).
  lemma R3_split<T>(a: set<T>, b: set<T>)
    ensures |a * b| <= |a|
  {
    // ? assert a * b <= a;
    assert a == (a * b) + (a - b);                    // ◀ R3
  }
  // ? lemma R3_sub<T>(a: set<T>, b: set<T>) ensures |a * b| <= |a| { assert a * b <= a; }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: Odds(k) has k members. The recursive call gives |Odds(k - 1)| == k - 1, but
  // Odds(k) == Odds(k - 1) + {2k - 1} grows by one only if 2k - 1 is new (R2), and the verifier
  // cannot see that by itself: it needs the bound on every member, which is its own induction
  // (OddsBound, called at k - 1).
  lemma {:induction false} W1_card(k: nat)
    ensures |Odds(k)| == k
  {
    if k > 0 {
      W1_card(k - 1);                                 // ◀ W1
      // ? assert 2 * k - 1 !in Odds(k - 1);
      OddsBound(k - 1);                               // ◀ W1
    }
  }

  // W2 · R3 + W1: two picks a, b from Odds(k) overlap in at least |a| + |b| - k numbers. Their
  // union lies inside Odds(k), which has k members (W1), and a disjoint split of Odds(k) (R3)
  // bounds the union by k. The union/intersection identity |a + b| + |a * b| == |a| + |b| is
  // known with no step.
  lemma W2_overlap(k: nat, a: set<int>, b: set<int>)
    requires a <= Odds(k) && b <= Odds(k)
    ensures |a * b| >= |a| + |b| - k
  {
    // ? assert |a + b| <= k;
    W1_card(k);                                       // ◀ W2
    assert Odds(k) == (a + b) + (Odds(k) - (a + b));  // ◀ W2
  }
}
