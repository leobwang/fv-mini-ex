/* Guide for M074 (Critical path in a task DAG).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    piece of code rather than an `assert` shows an alternative on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/06_graphs_and_dynamic_programming/M074_critical_path_dag/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M074` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (prefix maxima of a list: no
graphs, no durations, no chains).
Assumed: Dafny basics (methods, lemmas, `for` loops with invariants, sequences and slices, ghost
functions and predicates), induction on a sequence by dropping its last element (E093), and
`forall x | R(x) { L(x); }` / `ensures` forall statements.
*/
module M074Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Sequences of ints and an edge set E of pairs:
  //   Linked(E, p) = each pair of neighbours (p[i], p[i + 1]) is an edge in E;
  //   Head(s)      = the sum of all elements of s except the LAST one (0 for |s| <= 1). Like most
  //                  recursive spec functions on sequences it peels off the last element;
  //   Got(E, y, t) = some nonempty Linked sequence ending at y has Head equal to t (an `exists`
  //                  with a name, as the exercise's Achieved);
  //   Seen(a, i, y) = y is one of a[0], ..., a[i].
  ghost predicate Linked(E: set<(int, int)>, p: seq<int>) {
    forall i :: 0 <= i < |p| - 1 ==> (p[i], p[i + 1]) in E
  }

  ghost function Head(s: seq<int>): int {
    if |s| <= 1 then 0 else Head(s[..|s| - 1]) + s[|s| - 2]
  }

  ghost predicate Got(E: set<(int, int)>, y: int, t: int) {
    exists p :: |p| >= 1 && Linked(E, p) && p[|p| - 1] == y && Head(p) == t
  }

  ghost predicate Seen(a: seq<int>, i: int, y: int) {
    exists k :: 0 <= k <= i && k < |a| && a[k] == y
  }

  // ==== Part R ===============================================================================

  // R1 · a ghost table `ghost var K: seq<nat> := [];` grown by `K := K + [w];` changes the
  // CONTEXT: (K + [w])[|K|] == w, and every old entry K[j] is unchanged. So a fact about the
  // entries written so far survives the append, and the new entry is exactly w. `ghost` means
  // the table exists only for the verifier: specs, invariants and asserts may read it, code may not.
  // What the loop keeps across iterations is only what an invariant says: here only |K| == i, so
  // the contents of earlier entries are not known at the top of the body (the first probe).
  method R1_table(a: seq<int>) returns (b: seq<int>)
    ensures |b| == |a|
  {
    b := [];
    ghost var K: seq<nat> := [];
    for i := 0 to |a|
      invariant |b| == i && |K| == i
    {
      b := b + [a[i]];
      // ? assert forall j :: 0 <= j < |K| ==> K[j] == j;
      // ? assert (K + [i])[|K|] == i;
      // ? assert forall j :: 0 <= j < |K| ==> (K + [i])[j] == K[j];
      K := K + [i];
    }
  }

  // R2 · a maximum WITH A WITNESS changes the GOAL LIST: the loop keeps two invariants, "the
  // witness reaches best" (k < |a| && a[k] == best) and "best beats every candidate seen"
  // (forall j :: 0 <= j < i ==> a[j] <= best). Whenever best changes, the witness changes with
  // it, in the same branch. `ghost k` is an out-parameter only the verifier sees.
  method R2_max(a: seq<int>) returns (best: int, ghost k: nat)
    requires |a| > 0
    ensures k < |a| && a[k] == best
    ensures forall j :: 0 <= j < |a| ==> a[j] <= best
  {
    best, k := a[0], 0;
    for i := 1 to |a|
      invariant k < |a| && a[k] == best                     // ◀ R2
      invariant forall j :: 0 <= j < i ==> a[j] <= best     // ◀ R2
    {
      if a[i] > best { best, k := a[i], i; }
    }
  }

  // R3 · a last-element recursive function applied to an APPEND `s + [x]` changes the CONTEXT
  // with no step: the verifier knows (s + [x])[..|s|] == s by itself, so Head(s + [x]) unfolds to
  // Head(s) plus s's last element. Compare a slice of a slice (M020's R3): Head(s[..k + 1]) unfolds
  // to Head(s[..k + 1][..k]), and the verifier does not know that this is s[..k] without an
  // extensionality assert (the last probe fails). An append needs no such step.
  lemma R3_append(s: seq<int>, x: int, k: nat)
    requires 1 <= k < |s|
  {
    // ? assert Head(s + [x]) == Head(s) + s[|s| - 1];
    // ? assert (s + [x])[..|s|] == s;
    // ? assert Head(s[..k + 1]) == Head(s[..k]) + s[k - 1];
  }

  // R4 · `{:trigger P[y]}` on a witness table, plus a line that MENTIONS P[y], change the
  // CONTEXT. The trigger says: use this fact at y only where a term P[y] occurs in the proof.
  // Without it Dafny would also fire it at every h[y] (its own choice of triggers), which in the
  // exercise sets off an endless chain of instances. With it, an `exists` such as Got(E, y, h[y])
  // needs a line that names the witness P[y]; then the verifier knows P[y]'s facts and Got holds.
  // The `forall y | … ensures … { … }` statement does this for every y at once.
  lemma R4_mention(E: set<(int, int)>, h: seq<int>, P: seq<seq<int>>)
    requires |P| == |h|
    requires forall y {:trigger P[y]} :: 0 <= y < |h| ==>
      |P[y]| >= 1 && Linked(E, P[y]) && P[y][|P[y]| - 1] == y && Head(P[y]) == h[y]
    ensures forall y :: 0 <= y < |h| ==> Got(E, y, h[y])
  {
    forall y | 0 <= y < |h|
      ensures Got(E, y, h[y])
    {
      // ? assert Got(E, y, h[y]);
      assert Linked(E, P[y]);                               // ◀ R4
    }
  }
  // The same lemma with Dafny's own triggers ({h[y]} and {P[y]}) and an empty body:
  // ? lemma R4_default(E: set<(int, int)>, h: seq<int>, P: seq<seq<int>>) requires |P| == |h| requires forall y :: 0 <= y < |h| ==> |P[y]| >= 1 && Linked(E, P[y]) && P[y][|P[y]| - 1] == y && Head(P[y]) == h[y] ensures forall y :: 0 <= y < |h| ==> Got(E, y, h[y]) { }

  // R5 · a bound along a sequence, by induction (E093's shape) changes the CONTEXT: the call on
  // the prefix p[..|p| - 1] gives the bound at the element before the last. One edge fact then
  // carries it to the last element: here each edge (a, b) has a + a <= b, so
  // Head(p) = Head(prefix) + p[|p| - 2] <= p[|p| - 2] + p[|p| - 2] <= p[|p| - 1].
  lemma {:induction false} R5_climb(E: set<(int, int)>, p: seq<int>)
    requires forall a, b :: (a, b) in E ==> 0 <= a && a + a <= b
    requires |p| >= 1 && p[0] >= 0 && Linked(E, p)
    ensures Head(p) <= p[|p| - 1]
    decreases |p|
  {
    if |p| > 1 {
      // ? assert Head(p) == Head(p[..|p| - 1]) + p[|p| - 2];
      R5_climb(E, p[..|p| - 1]);                            // ◀ R5
    }
  }

  // R6 · `forall p | R(p) { L(p); }` changes the CONTEXT: the lemma's `ensures` becomes known for
  // EVERY p with R(p), a `forall` fact. That is how a lemma about one sequence proves a
  // postcondition about all of them.
  lemma R6_all(E: set<(int, int)>)
    requires forall a, b :: (a, b) in E ==> 0 <= a && a + a <= b
    ensures forall p :: |p| >= 1 && p[0] >= 0 && Linked(E, p) ==> Head(p) <= p[|p| - 1]
  {
    forall p | |p| >= 1 && p[0] >= 0 && Linked(E, p)
      ensures Head(p) <= p[|p| - 1]
    {
      R5_climb(E, p);                                       // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R4: prefix maxima. m[i] is the largest of a[0..i], computed by an inner scan,
  // with a ghost table K of witnesses: a[K[x]] == m[x]. Outer invariants: the lengths, the
  // witness table (with {:trigger K[x]}, R4) and "every entry seen is at most its maximum". The
  // inner loop is R2 with best and its witness w. It assigns neither m nor K, so the outer facts
  // about them hold inside it (the probe). After the loop, R4's forall statement names K[i].
  method W1_prefix_max(a: seq<int>) returns (m: seq<int>)
    ensures |m| == |a|
    ensures forall i :: 0 <= i < |a| ==> Seen(a, i, m[i])
    ensures forall i, k :: 0 <= k <= i < |a| ==> a[k] <= m[i]
  {
    m := [];
    ghost var K: seq<nat> := [];
    for i := 0 to |a|
      invariant |m| == i && |K| == i
      invariant forall x {:trigger K[x]} :: 0 <= x < i ==> K[x] <= x && a[K[x]] == m[x]   // ◀ W1
      invariant forall x, k :: 0 <= k <= x < i ==> a[k] <= m[x]                          // ◀ W1
    {
      var best := a[i];
      ghost var w := i;
      for k := 0 to i + 1
        invariant w <= i && a[w] == best                                                 // ◀ W1
        invariant forall j :: 0 <= j < k ==> a[j] <= best                                // ◀ W1
      {
        // ? assert |m| == i && |K| == i;
        if a[k] > best { best, w := a[k], k; }
      }
      m := m + [best];
      K := K + [w];
    }
    forall i | 0 <= i < |a|
      ensures Seen(a, i, m[i])
    {
      assert a[K[i]] == m[i];                                                            // ◀ W1
    }
  }
}
