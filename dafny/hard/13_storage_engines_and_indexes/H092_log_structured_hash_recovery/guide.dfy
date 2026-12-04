/* Guide for H092 (Log-structured hash store: keydir, recovery, compaction).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/13_storage_engines_and_indexes/H092_log_structured_hash_recovery/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H092` runs every experiment and
    prints what it says. `tools/check-file` only takes files inside a problem folder; for a
    scratch copy elsewhere run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1
    <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a shelf, a door, lockers; no
log records, no keydir).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, loops with invariants, sequences and
slices, maps and sets).
*/
module H092Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A shelf's movements: s is a seq<int> of deliveries (+) and withdrawals (-). Tally(a, s) is the
  // stock after s, starting from a, applying the movements FIRST TO LAST with an accumulator,
  // the same shape as the exercise's Fold. Stock(s) starts from 0, as LogMap starts from map[].
  ghost function Tally(a: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then a else Tally(a + s[0], s[1..])
  }

  ghost function Stock(s: seq<int>): int { Tally(0, s) }

  // A door's badge log: s is the seq of badge numbers swiped, oldest first. Latest(s, x) is the
  // position of x's last swipe, or -1. It peels off the LAST element, like the exercise's
  // LastIndex. Indexed(m, s): the map m has exactly the badges that swiped, each mapped to its
  // latest swipe.
  ghost function Latest(s: seq<int>, x: int): int
    decreases |s|
  {
    if |s| == 0 then -1 else if s[|s| - 1] == x then |s| - 1 else Latest(s[..|s| - 1], x)
  }

  ghost predicate Indexed(m: map<int, int>, s: seq<int>)
  {
    && (forall x :: x in m <==> x in s)
    && (forall x :: x in m ==> m[x] == Latest(s, x))
  }

  // ==== Part R ===============================================================================

  // R1 · `assert (s + [x])[1..] == s[1..] + [x];` changes the CONTEXT. Tally peels off the FIRST
  // element, so on s + [x] it unfolds to Tally(a + s[0], (s + [x])[1..]). That tail is not
  // written s[1..] + [x], and the verifier does not see that the two are equal until the assert
  // compares them element by element. A function that peels off the LAST element (Latest)
  // needs no step on an append.
  lemma R1_unfold(a: int, s: seq<int>, x: int)
    requires |s| > 0
    ensures Tally(a, s + [x]) == Tally(a + s[0], s[1..] + [x])
  {
    // ? assert Tally(a, s + [x]) == Tally(a + s[0], (s + [x])[1..]);
    // ? assert forall y :: y != x ==> Latest(s + [x], y) == Latest(s, y);
    assert (s + [x])[1..] == s[1..] + [x];   // ◀ R1
  }

  // R2 · a recursive call at a MOVED accumulator changes the CONTEXT: it is the induction
  // hypothesis at the start value the recursion really uses, a + s[0]. That is why the lemma
  // is stated for EVERY start a: stated only for 0 (as Stock), its own hypothesis would be at
  // 0 again, which Tally's recursion never reaches. {:induction false} turns off Dafny's own
  // induction, so the hypothesis is exactly the call you write.
  lemma {:induction false} R2_snoc(a: int, s: seq<int>, x: int)
    ensures Tally(a, s + [x]) == Tally(a, s) + x
    decreases |s|
  {
    if |s| > 0 {
      assert (s + [x])[1..] == s[1..] + [x];
      R2_snoc(a + s[0], s[1..], x);          // ◀ R2
      // ? assert Tally(a + s[0], s[1..] + [x]) == Tally(a + s[0], s[1..]) + x;
    }
  }

  // R3 · `assert s[..i + 1] == s[..i] + [s[i]];` changes the CONTEXT. In a loop over a prefix,
  // the invariant mentions s[..i + 1] after a pass, while an append lemma (R2) speaks of
  // s[..i] + [s[i]]. The assert makes the two the same term, so the lemma's fact becomes a fact
  // about the next prefix.
  method R3_replay(s: seq<int>) returns (t: int)
    ensures t == Tally(0, s[..|s|])
  {
    t := 0;
    for i := 0 to |s|
      invariant t == Tally(0, s[..i])
    {
      R2_snoc(0, s[..i], s[i]);
      // ? assert Tally(0, s[..i + 1]) == Tally(0, s[..i]) + s[i];
      assert s[..i + 1] == s[..i] + [s[i]];  // ◀ R3
      t := t + s[i];
    }
  }

  // R4 · `assert s[..|s|] == s;` changes the CONTEXT. After a loop to |s| the invariant speaks of
  // s[..|s|], the whole sequence as a slice; the ensures speaks of s. They are equal, but a
  // function applied to one is a different term from the function applied to the other until
  // the assert says so.
  lemma R4_whole(s: seq<int>, t: int)
    requires t == Tally(0, s[..|s|])
    ensures t == Tally(0, s)
  {
    // ? assert t == Tally(0, s);
    assert s[..|s|] == s;                    // ◀ R4
  }

  // R5 · `assert forall x :: x in m1 ==> m1[x] == m2[x];` changes the CONTEXT. Two maps are
  // equal when they have the same keys AND the same value at every key. The keys follow here
  // with no step; the values the verifier does not compare until the assert asks for them key
  // by key (each is Latest(s, x)).
  lemma R5_same(m1: map<int, int>, m2: map<int, int>, s: seq<int>)
    requires Indexed(m1, s) && Indexed(m2, s)
    ensures m1 == m2
  {
    // ? assert m1.Keys == m2.Keys;
    assert forall x :: x in m1 ==> m1[x] == m2[x];   // ◀ R5
  }

  // R6 · `forall y | P(y) { L(y); }` changes the CONTEXT. It proves L's ensures for every y
  // with P(y) at once: Dafny runs the body for an arbitrary such y, and since the body is one
  // lemma call it takes L's ensures as the conclusion. A quantified ensures
  // (`forall y :: P(y) ==> Q(y)`) is proved this way when each instance needs a lemma.
  lemma R6_all(m: map<int, int>, s: seq<int>)
    requires Indexed(m, s)
    ensures forall m2 :: Indexed(m2, s) ==> m2 == m
  {
    forall m2 | Indexed(m2, s) { R5_same(m, m2, s); }   // ◀ R6
  }

  // R7 · draining a set changes the GOAL LIST: `var k :| k in rest;` needs `rest != {}` (the loop
  // guard gives it), then k is some element and nothing else is known about it. A ghost set
  // done of the elements already handled, with the invariant that rest and done split the
  // whole set, is what lets the verifier count: k is not in done, so |done + {k}| is
  // |done| + 1. Without the split, done might already hold k.
  method R7_drain(lockers: set<int>) returns (out: seq<int>)
    ensures |out| == |lockers|
  {
    var rest := lockers;
    out := [];
    ghost var done: set<int> := {};
    while rest != {}
      invariant rest !! done && rest + done == lockers     // ◀ R7
      invariant |out| == |done|                             // ◀ R7
    {
      var k :| k in rest;
      // ? assert k !in done;
      out := out + [k];
      rest := rest - {k};
      done := done + {k};
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 at start 0: the fact for Stock is one call of the general lemma. This is the shape
  // of the exercise's milestone LogMapSnoc and its helper.
  lemma W1_stock(s: seq<int>, x: int)
    ensures Stock(s + [x]) == Stock(s) + x
  {
    R2_snoc(0, s, x);                        // ◀ W1
  }

  // W2 · R3 + R4 + W1: replay the movements in one loop. Invariant: t is the stock of the part
  // already scanned. Body: W1 at the prefix and the next movement, then R3's step. After the
  // loop: R4's step. This is the shape of the exercise's Recover.
  method W2_count(s: seq<int>) returns (t: int)
    ensures t == Stock(s)
  {
    t := 0;
    for i := 0 to |s|
      invariant t == Stock(s[..i])            // ◀ W2
    {
      W1_stock(s[..i], s[i]);
      assert s[..i + 1] == s[..i] + [s[i]];  // ◀ W2
      t := t + s[i];
    }
    assert s[..|s|] == s;                    // ◀ W2
  }

  // W3 · R7 + a map comprehension: copy a locker map (locker -> badge) key by key. Invariant:
  // the copy so far is m restricted to the lockers done, `map q | q in done :: m[q]`. R7's
  // split invariant makes m[q] well-defined there (done lies inside m's keys; without it:
  // "element might not be in domain") and, after the loop, makes done all of m's keys; the map
  // equation then needs no step.
  method W3_copy(m: map<int, int>) returns (n: map<int, int>)
    ensures n == m
  {
    var rest := m.Keys;
    n := map[];
    ghost var done: set<int> := {};
    while rest != {}
      invariant rest !! done && rest + done == m.Keys
      invariant n == map q | q in done :: m[q]             // ◀ W3
    {
      var k :| k in rest;
      n := n[k := m[k]];
      rest := rest - {k};
      done := done + {k};
    }
    // ? assert done == m.Keys;
  }
}
