/* Guide for M071 (Simple walks suffice).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    piece of code rather than an `assert` shows a broken alternative on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/06_graphs_and_dynamic_programming/M071_simple_walks_suffice/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M071` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (no graphs, no adjacency
lists, no repeated vertices).
Assumed: Dafny basics (lemmas with `requires` and `ensures`, sequences and slices `s[..k]`), and
induction with `{:induction false}` and `decreases` (E030, E093).
*/
module M071Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Sequences of ints, with properties stated by a `forall`:
  //   Rising(p)      = every element is < every LATER element (all pairs a < b are compared);
  //   Linked(E, p)   = each pair of neighbours (p[i], p[i + 1]) is an edge in the edge set E.
  ghost predicate Rising(p: seq<int>) {
    forall a, b :: 0 <= a < b < |p| ==> p[a] < p[b]
  }

  ghost predicate Linked(E: set<(int, int)>, p: seq<int>) {
    forall i :: 0 <= i < |p| - 1 ==> (p[i], p[i + 1]) in E
  }

  // ==== Part R ===============================================================================

  // R1 · `var a, b :| P(a, b);` after a failed `forall` changes the CONTEXT. In the branch where
  // `Rising(p)` is false, the verifier knows the negated forall, which is an exists: some a < b
  // with p[a] >= p[b]. `:|` (assign such that) first proves that exists, then names two such
  // positions; afterwards P(a, b) is known and nothing else about a and b. Before the test, the
  // exists is not known, so the same line fails ("cannot establish the existence of LHS values").
  // Two names in one `:|` are fine when P is a conjunction.
  lemma R1_pick(p: seq<int>) returns (a: nat, b: nat)
    ensures Rising(p) || (a < b < |p| && p[a] >= p[b])
  {
    // ? a, b :| a < b < |p| && p[a] >= p[b];
    if Rising(p) { return 0, 0; }
    // ? assert exists x, y :: 0 <= x < y < |p| && p[x] >= p[y];
    a, b :| a < b < |p| && p[a] >= p[b];
    // ? assert p[a] >= p[b];
    // ? assert a == 0;
  }

  // R2 · `q := L(smaller);` inside lemma L with an out-parameter q changes the CONTEXT: it is the
  // induction hypothesis, so L's `ensures` hold of the returned q at the smaller argument. With
  // `decreases |p|` the argument may be ANY shorter sequence, here p with its second element cut
  // out: that is strong induction on the length. The base case is `q := p;` before the recursive
  // branch, so q is assigned on every path. (Without a written `decreases`, Dafny's default
  // measure accepts a cut written with slices, `p[..1] + p[2..]`, but not the same sequence
  // written `[p[0]] + p[2..]`: the two one-line probes below.)
  lemma {:induction false} R2_first(p: seq<int>) returns (q: seq<int>)
    requires |p| >= 1
    ensures q == [p[0]]
    decreases |p|
  {
    q := p;
    if |p| > 1 {
      // ? assert |p[..1] + p[2..]| < |p|;
      // ? q := R2_first(p);
      q := R2_first(p[..1] + p[2..]);            // ◀ R2
      // ? q := R2_first([p[0]] + p[2..]);
      // ? assert q == [(p[..1] + p[2..])[0]];
    }
  }
  // ? lemma R2_default_cut(p: seq<int>) returns (q: seq<int>) requires |p| >= 1 ensures q == [p[0]] { q := p; if |p| > 1 { q := R2_default_cut(p[..1] + p[2..]); } }
  // ? lemma R2_default_lit(p: seq<int>) returns (q: seq<int>) requires |p| >= 1 ensures q == [p[0]] { q := p; if |p| > 1 { q := R2_default_lit([p[0]] + p[2..]); } }

  // R3 · a cut `p[..a] + p[b..]` (positions a .. b - 1 removed) changes the CONTEXT with no step:
  // the verifier knows its length |p| - (b - a), that its first part is p's prefix and that its
  // tail is p's suffix from b. So a property defined by a `forall` over neighbours (Linked) holds
  // for the cut by itself, provided the one new neighbour pair is fine: (p[a - 1], p[b]) is the
  // edge (p[a - 1], p[a]) of p when p[a] == p[b]. Cut one position too far, and the new pair
  // (p[a - 1], p[b + 1]) is not known to be an edge.
  lemma R3_cut(E: set<(int, int)>, p: seq<int>, a: nat, b: nat)
    requires Linked(E, p) && a < b < |p|
    requires p[a] == p[b]                        // ◀ R3
    ensures Linked(E, p[..a] + p[b..])
  {
    // ? assert |p[..a] + p[b..]| == |p| - (b - a);
    // ? assert (p[..a] + p[b..])[0] == p[0];
    // ? assert (p[..a] + p[b..])[|p| - (b - a) - 1] == p[|p| - 1];
    // ? assert b + 1 < |p| ==> Linked(E, p[..a] + p[b + 1..]);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2, with R3's endpoint fact: every nonempty sequence can be thinned to a Rising one
  // with the same first element and no more elements. Start from p itself (R2's base case). If p
  // is not Rising, name a pair a < b out of order (R1), cut out the later element p[b], and call
  // the lemma on the shorter sequence (R2). The verifier knows the cut's first element by itself,
  // as in R3's probes (b >= 1, so the first element stays). There is no neighbour property to
  // keep here, so W1 does not use R3's condition on the one new neighbour pair.
  lemma {:induction false} W1_thin(p: seq<int>) returns (q: seq<int>)
    requires |p| >= 1
    ensures |q| >= 1 && q[0] == p[0] && Rising(q) && |q| <= |p|
    decreases |p|
  {
    q := p;
    if !Rising(p) {
      var a, b :| 0 <= a < b < |p| && p[a] >= p[b];
      // ? assert (p[..b] + p[b + 1..])[0] == p[0];
      q := W1_thin(p[..b] + p[b + 1..]);         // ◀ W1
      // ? q := W1_thin(p[..a] + p[a + 1..]);
    }
  }
}
