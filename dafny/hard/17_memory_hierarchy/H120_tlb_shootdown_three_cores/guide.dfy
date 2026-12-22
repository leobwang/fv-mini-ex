/* Guide for H120 (TLB shootdown on three cores).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe can also be
    one line of a predicate: uncommenting it adds that clause.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/17_memory_hierarchy/H120_tlb_shootdown_three_cores/guide.dfy` verifies the file
    as it stands; `tools/guide_sync.py -v dafny H120` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (desks with speed-dial lists,
a growing map).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes, maps, sets and
sequences, ghost predicates), M202's inductive invariant with frozen step lemmas (a line there
only so that a step keeps another line), and M197's induction over a run.
*/
module H120Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Three desks share a phone directory dir (person -> extension). Each desk keeps its own
  // speed-dial list memo[i] (person -> extension), copied from dir at some earlier time.
  type Desk = i: int | 0 <= i < 3

  // ==== Part R ===============================================================================

  // R1 · `forall i: Desk :: P(memo[i])` over a sequence with one entry per desk changes the GOAL
  // LIST: every memo[i] in the line adds the goal 0 <= i < |memo|. The subset type gives
  // 0 <= i < 3, so the line needs |memo| == 3 known (a requires). An untyped binder (the probe)
  // ranges over every int, and its index fails whatever the requires says. Updating one entry,
  // memo[j := m], keeps the others with no step (the lemma's probes).
  ghost predicate AllListed(memo: seq<map<int, int>>, who: int)
    requires |memo| == 3                                             // ◀ R1
  {
    && (forall i: Desk :: who in memo[i])
    // ? && (forall i :: who in memo[i])
  }

  lemma R1_update(memo: seq<map<int, int>>, who: int, j: Desk, m: map<int, int>)
    requires |memo| == 3 && AllListed(memo, who) && who in m
    ensures AllListed(memo[j := m], who)
  {
    // ? assert memo[j := m][j] == m;
    // ? assert forall i: Desk :: i != j ==> memo[j := m][i] == memo[i];
  }

  // R2 · an injectivity line `forall a, b :: a in m && b in m && m[a] == m[b] ==> a == b` changes
  // the CONTEXT: removing one key k then removes its value m[k] from the map's values, because
  // no other key had it. Without the line, another key may share m[k], and m - {k} still maps
  // it. Removing k itself is known with no step (the probe).
  ghost predicate OneToOne(m: map<int, int>)
  {
    forall a, b :: a in m && b in m && m[a] == m[b] ==> a == b
  }

  lemma R2_remove(m: map<int, int>, k: int)
    requires k in m
    requires OneToOne(m)                                             // ◀ R2
    ensures forall a :: a in m - {k} ==> (m - {k})[a] != m[k]
  {
    // ? assert forall a :: a in m - {k} ==> a != k;
  }

  // R3 · a disjunctive line "A || B" changes the CONTEXT where it is known: each entry is fine
  // for one of two reasons. A step that breaks A for some entries (here: k leaves dir, so every
  // copy of k's entry is no longer Fresh) keeps the line only if it makes B true for exactly
  // those entries (B: the entry is k's old one). The probe asks for A alone after the step: it
  // fails, and that gap is what B is for.
  ghost predicate Fresh(dir: map<int, int>, who: int, x: int)
  {
    who in dir && dir[who] == x
  }

  lemma R3_unlist(dir: map<int, int>, memo: seq<map<int, int>>, k: int)
    requires |memo| == 3 && k in dir
    requires forall i: Desk, who :: who in memo[i] ==> Fresh(dir, who, memo[i][who])   // ◀ R3
    ensures forall i: Desk, who :: who in memo[i] ==>
              Fresh(dir - {k}, who, memo[i][who]) || (who == k && memo[i][who] == dir[k])
  {
    // ? assert forall i: Desk, who :: who in memo[i] ==> Fresh(dir - {k}, who, memo[i][who]);
  }

  // R4 · induction over a run from ANY good state changes the CONTEXT: the recursive call at the
  // state after the first step is the induction hypothesis for the rest of the run. With
  // {:induction false} that call is the only hypothesis; `decreases |ds|` is the measure (the
  // default starts with x, and a step does not make x smaller). A run from one fixed start is
  // then one call of the general lemma (R4_from_zero).
  function Push(x: int, d: int): int { x + d }

  ghost predicate Goes(x: int, ds: seq<int>)
    decreases |ds|
  {
    ds == [] || (ds[0] >= 0 && Goes(Push(x, ds[0]), ds[1..]))
  }

  ghost function Ends(x: int, ds: seq<int>): int
    requires Goes(x, ds)
    decreases |ds|
  {
    if ds == [] then x else Ends(Push(x, ds[0]), ds[1..])
  }

  lemma {:induction false} R4_run(x: int, ds: seq<int>)
    requires x >= 0 && Goes(x, ds)
    ensures Ends(x, ds) >= 0
    decreases |ds|                                                   // ◀ R4
  {
    if ds != [] {
      R4_run(Push(x, ds[0]), ds[1..]);                               // ◀ R4
    }
  }

  lemma R4_from_zero(ds: seq<int>)
    requires Goes(0, ds)
    ensures Ends(0, ds) >= 0
  {
    R4_run(0, ds);                                                   // ◀ R4
  }

  // R5 · a witness for a negated forall changes the CONTEXT. !AllSmall(m) means some key breaks
  // the line: an exists in disguise, and the verifier never invents the key. Asserting the bad
  // key's facts (it is a key, its value is too big) puts the term in, and the negation follows.
  ghost predicate AllSmall(m: map<int, int>)
  {
    forall k :: k in m ==> m[k] < 10
  }

  function Grow(m: map<int, int>, k: int): map<int, int> { m[k := 12] }

  lemma R5_counter(m: map<int, int>)
    ensures !AllSmall(Grow(Grow(m, 3), 4))
  {
    assert 4 in Grow(Grow(m, 3), 4) && Grow(Grow(m, 3), 4)[4] >= 10;  // ◀ R5
  }

  // R6 · a stepping-stone assert changes the CONTEXT for a recursive predicate along a written
  // run. From the goal Goes(x, ds) the verifier unfolds about two levels by itself; a run of
  // five needs one assert at a suffix further on (here ds[3..], the state after three steps).
  // The slice of a written sequence is known with no step (the probe).
  lemma R6_climb(x: int, k: int)
    requires k > 0
    ensures Goes(x, [k, k, k, k, k])
  {
    var ds := [k, k, k, k, k];
    // ? assert ds[3..] == [k, k];
    assert Goes(Push(Push(Push(x, k), k), k), ds[3..]);             // ◀ R6
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: a recall of person k's old extension x is in progress, and w is the set of
  // desks that have not confirmed yet. Every speed-dial entry is Fresh, or is k's old entry on
  // a desk still in w. Desk j confirms: it deletes k from its list and leaves w. The line is
  // kept because the deletion removes exactly the entries whose only reason was "j in w". The
  // probe confirms WITHOUT deleting: it fails, since j's old entry has lost its reason.
  ghost predicate FreshOrWaiting(dir: map<int, int>, memo: seq<map<int, int>>, k: int, x: int,
                                 w: set<Desk>)
    requires |memo| == 3
  {
    forall i: Desk, a :: a in memo[i] ==> Fresh(dir, a, memo[i][a]) || (i in w && a == k && memo[i][a] == x)
  }

  lemma W1_confirm(dir: map<int, int>, memo: seq<map<int, int>>, k: int, x: int, w: set<Desk>,
                   j: Desk)
    requires |memo| == 3
    requires FreshOrWaiting(dir, memo, k, x, w)                       // ◀ W1
    ensures FreshOrWaiting(dir, memo[j := memo[j] - {k}], k, x, w - {j})
  {
    // ? assert FreshOrWaiting(dir, memo, k, x, w - {j});
  }

  // W2 · R5 + R6: some run of Adds from the empty map ends with a value of 10 or more. The
  // witness is a written sequence ks of five keys from a > 0. Name the state after each step
  // (m1 … m5). The bad key of the end state comes first (R5): it is a fact about m5 alone.
  // Then work from the end of the run back to its start: stones for Adds (a suffix, then the
  // whole run), then for Final (two suffixes, then the whole run), each equal to m5. Final
  // requires Adds, so Adds must be known on a suffix before Final is asserted there. Which
  // stones are needed is the verifier's choice: here each of these is.
  function Put(m: map<int, int>, k: int): map<int, int> { m[k := 5 * k] }

  ghost predicate Adds(m: map<int, int>, ks: seq<int>)
    decreases |ks|
  {
    ks == [] || (ks[0] !in m && Adds(Put(m, ks[0]), ks[1..]))
  }

  ghost function Final(m: map<int, int>, ks: seq<int>): map<int, int>
    requires Adds(m, ks)
    decreases |ks|
  {
    if ks == [] then m else Final(Put(m, ks[0]), ks[1..])
  }

  lemma W2_big(a: int)
    requires a > 0
    ensures exists ks :: Adds(map[], ks) && !AllSmall(Final(map[], ks))
  {
    var ks := [a, a + 1, a + 2, a + 3, a + 4];
    var m0: map<int, int> := map[];
    var m1 := Put(m0, ks[0]);
    var m2 := Put(m1, ks[1]);
    var m3 := Put(m2, ks[2]);
    var m4 := Put(m3, ks[3]);
    var m5 := Put(m4, ks[4]);
    assert a + 4 in m5 && m5[a + 4] >= 10;                           // ◀ W2
    assert Adds(m3, ks[3..]);                                        // ◀ W2
    assert Adds(m0, ks);                                             // ◀ W2
    assert Final(m4, ks[4..]) == m5;                                 // ◀ W2
    assert Final(m2, ks[2..]) == m5;                                 // ◀ W2
    assert Final(m0, ks) == m5;                                      // ◀ W2
  }
}
