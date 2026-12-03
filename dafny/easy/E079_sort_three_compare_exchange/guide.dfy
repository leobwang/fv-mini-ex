/* Guide for E079 (Sort three by compare-exchange).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E079_sort_three_compare_exchange/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E079` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (largest first, never sorting).
Assumed: Dafny basics (methods, `requires`/`ensures`/`modifies`, `old`, arrays and the slice
`b[..]`), parallel assignment, `multiset` and calling a method (E014).
*/
module E079Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Desc(s): s is in DESCENDING order, stated for every pair of positions x < y (not only
  // neighbours).
  predicate Desc(s: seq<int>) { forall x, y :: 0 <= x < y < |s| ==> s[x] >= s[y] }

  // MaxFirst(b, p, q) puts the larger of b[p], b[q] at position p. Its contract is all a caller
  // ever learns about it: the order of the pair, "either nothing moved or the two traded places",
  // the frame (every other element unchanged) and the permutation fact.
  method MaxFirst(b: array<int>, p: int, q: int)
    requires 0 <= p < q < b.Length
    modifies b
    ensures b[p] >= b[q]
    ensures (b[p] == old(b[p]) && b[q] == old(b[q])) || (b[p] == old(b[q]) && b[q] == old(b[p]))   // ◀ R2
    ensures forall k :: 0 <= k < b.Length && k != p && k != q ==> b[k] == old(b[k])
    ensures multiset(b[..]) == multiset(old(b[..]))   // ◀ R3
  {
    if b[p] < b[q] {
      b[p], b[q] := b[q], b[p];
    }
  }

  // ==== Part R ===============================================================================

  // R1 · `if c { S }` with no `else` changes the GOAL LIST: the code after it is checked on two
  // paths, once where c held and S ran (with c known inside S), once where c failed and nothing
  // ran. Every `ensures` must hold on both. An `ensures` of the form "A || B" lets each path
  // supply its own half.
  method R1_raise(b: array<int>, k: int, m: int)
    requires 0 <= k < b.Length
    modifies b
    ensures b[k] >= m
    ensures b[k] == old(b[k]) || b[k] == m
  {
    if b[k] < m {
      // ? assert b[k] < m;
      b[k] := m;                // ◀ R1
    }
    // ? assert b[k] == m;
    // ? assert b[k] == old(b[k]);
  }

  // R2 · an "either … or …" `ensures` changes the caller's CONTEXT: after the call the caller
  // knows that one of the two cases happened, not which. That is enough to reason by cases: here,
  // whichever case it was, the new b[0] is at least the old one. Without it the caller knows only
  // b[0] >= b[1]: the values could be anything that satisfies that.
  method R2_one(b: array<int>)
    requires b.Length == 2
    modifies b
    ensures b[0] >= old(b[0])
  {
    MaxFirst(b, 0, 1);
    // ? assert b[0] == old(b[0]) || b[0] == old(b[1]);
    // ? assert b[0] == old(b[0]);
  }

  // R3 · a call is one step of the proof. At the call the verifier uses MaxFirst's `ensures` as
  // facts; it does not look at the body again. The same work written inline is re-proved on every
  // path through it: three `if`s are 8 paths of writes into b, and the multiset `ensures` over
  // them can exhaust the verifier's budget ("out of resource"). Two inline lines verify; adding a
  // third inline line does not, while adding a call instead does.
  method R3_inline(b: array<int>)
    requires b.Length == 3
    modifies b
    ensures multiset(b[..]) == multiset(old(b[..]))
  {
    if b[0] < b[1] { b[0], b[1] := b[1], b[0]; }
    if b[1] < b[2] { b[1], b[2] := b[2], b[1]; }
    // ? if b[0] < b[1] { b[0], b[1] := b[1], b[0]; }
    // ? MaxFirst(b, 0, 1);
  }

  // R4 · a predicate over all pairs, `Desc(b[..])`, as an `ensures` is a GOAL about every pair
  // x < y of positions. For three elements those are (0, 1), (1, 2) and (0, 2). You supply the
  // two neighbour facts; the verifier gets (0, 2) from them by itself.
  method R4_desc(b: array<int>)
    requires b.Length == 3
    requires b[0] >= b[1]
    requires b[1] >= b[2]       // ◀ R4
    ensures Desc(b[..])
  {
    // ? assert b[0] >= b[2];
    // ? assert Desc([5, 3, 3]);
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: move the largest of three to the front with two calls. The second call may
  // replace b[0]; b[0] >= b[1] survives because the new b[0] is either the old one or something
  // larger (R2). The permutation fact is chained through the two calls' multiset `ensures` (R3).
  method W1_max_front(b: array<int>)
    requires b.Length == 3
    modifies b
    ensures b[0] >= b[1] && b[0] >= b[2]
    ensures multiset(b[..]) == multiset(old(b[..]))
  {
    MaxFirst(b, 0, 1);
    // ? assert b[0] >= b[1];
    MaxFirst(b, 0, 2);          // ◀ W1
    // ? assert b[0] == old(b[0]) || b[0] == old(b[1]) || b[0] == old(b[2]);
  }
}
