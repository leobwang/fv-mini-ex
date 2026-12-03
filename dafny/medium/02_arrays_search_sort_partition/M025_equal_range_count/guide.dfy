/* Guide for M025 (Equal range and multiplicity).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M025_equal_range_count/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M025` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a non-increasing array, a band
of TWO values, no `Sorted`, no "at least key").
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `while` loops with invariants,
arrays, sequences and slices `s[i..j]`, `a[..]`), and E081 (the insertion point by a scan).
*/
module M025Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Down(s): s is non-increasing, stated for ALL pairs of positions p < q (E081's guide).
  predicate Down(s: seq<int>) { forall p, q :: 0 <= p < q < |s| ==> s[p] >= s[q] }

  // FirstAtMost(b, x): on a non-increasing array, the first index whose element is <= x, or
  // b.Length if there is none. This is E081's W1; R4 and W1 only CALL it, so only its ensures
  // matter here.
  method FirstAtMost(b: array<int>, x: int) returns (j: int)
    requires Down(b[..])
    ensures 0 <= j <= b.Length
    ensures forall k :: 0 <= k < j ==> b[k] > x
    ensures forall k :: j <= k < b.Length ==> b[k] <= x
  {
    j := 0;
    while j < b.Length && b[j] > x
      invariant 0 <= j <= b.Length
      invariant forall k :: 0 <= k < j ==> b[k] > x
    {
      j := j + 1;
    }
  }

  // ==== Part R ===============================================================================

  // R1 · `multiset(s)[x]` (the multiplicity of x in s: how many positions hold x) changes the
  // CONTEXT with no step. It is a nat. The verifier knows it on literals, knows it is 0 when no
  // element is x (x in s exactly when multiset(s)[x] > 0), and knows it is at most |s|. What it
  // does not know is how it changes when s is cut into pieces: that needs R2.
  lemma R1_mult(s: seq<int>, x: int)
    requires forall k :: 0 <= k < |s| ==> s[k] != x
  {
    // ? assert multiset([7, 7, 3])[7] == 2;
    // ? assert multiset(s)[x] == 0;
    // ? assert (x + 1 in s) == (multiset(s)[x + 1] > 0);
    // ? assert multiset(s)[x + 1] <= |s|;
    // ? assert |s| > 0 ==> multiset(s[1..])[x + 1] <= multiset(s)[x + 1];
  }

  // R2 · `assert s == s[..i] + s[i..j] + s[j..];` changes the CONTEXT. The verifier knows
  // multiset(u + v) == multiset(u) + multiset(v), but only for a sequence WRITTEN as u + v. The
  // assert (extensionality, element by element) writes s that way, and afterwards the multiset of
  // s, and so every multiplicity multiset(s)[x], is the sum over the three pieces.
  lemma R2_split(s: seq<int>, i: int, j: int)
    requires 0 <= i <= j <= |s|
    ensures multiset(s) == multiset(s[..i]) + multiset(s[i..j]) + multiset(s[j..])
  {
    // ? assert multiset(s[..i] + s[i..])[0] == multiset(s[..i])[0] + multiset(s[i..])[0];
    // ? assert multiset(s) == multiset(s[..i]) + multiset(s[i..]);
    assert s == s[..i] + s[i..j] + s[j..];     // ◀ R2
  }

  // R3 · a lemma by induction on a sequence, a recursive call on s[..|s| - 1], changes the
  // CONTEXT inside the lemma: the call adds the lemma's own ensures for the shorter sequence t
  // (the induction hypothesis). Then R2's step, written for t + [last element], says what the
  // last element adds. Both are needed: Dafny's automatic induction does not find this proof
  // with an empty body, and it does not split s by itself.
  // Statement: if every element is x or y (x != y), the two multiplicities add up to |s|.
  lemma R3_two(s: seq<int>, x: int, y: int)
    requires x != y
    requires forall k :: 0 <= k < |s| ==> s[k] == x || s[k] == y
    ensures multiset(s)[x] + multiset(s)[y] == |s|
  {
    if |s| > 0 {
      var t := s[..|s| - 1];
      // ? assert multiset(s)[x] == multiset(t)[x] + (if s[|s| - 1] == x then 1 else 0);
      assert s == t + [s[|s| - 1]];             // ◀ R3
      R3_two(t, x, y);                          // ◀ R3
    }
  }

  // R4 · two calls of the same method change the CONTEXT: after `p := M(..); q := M(..);` the
  // verifier knows each call's ensures about its own result, and nothing that relates p and q.
  // To get p <= q, argue by contradiction at one element: if q < p, then b[q] is left of p (so
  // b[q] > x) and from q on (so b[q] <= x - 1). Naming b[q] in an assert makes the verifier
  // instantiate both foralls there. On integers, "<= x" and "not <= x - 1" leave only x.
  method R4_order(b: array<int>, x: int) returns (p: int, q: int)
    requires Down(b[..])
    ensures p <= q
  {
    p := FirstAtMost(b, x);
    q := FirstAtMost(b, x - 1);
    // ? assert p <= q;
    if q < p { assert b[q] <= x - 1; }          // ◀ R4
    // ? assert forall k :: p <= k < q ==> b[k] == x;
  }

  // ==== Part W ===============================================================================

  // W1 · R1–R4 on a non-increasing array b: the band [p, q) of elements in (x - 2, x], that is
  // equal to x or x - 1, and how many there are.
  //   two calls: p for "<= x", q for "<= x - 2" (R4); then p <= q (R4's step);
  //   split b[..] at p and q (R2, here through R2's lemma);
  //   outside the band neither value occurs, so those pieces count 0 (R1);
  //   inside the band every element is x or x - 1: R3's lemma counts them.
  method W1_band(b: array<int>, x: int) returns (p: int, q: int)
    requires Down(b[..])
    ensures 0 <= p <= q <= b.Length
    ensures multiset(b[..])[x] + multiset(b[..])[x - 1] == q - p
  {
    p := FirstAtMost(b, x);
    q := FirstAtMost(b, x - 2);
    if q < p { assert b[q] <= x - 2; }          // ◀ W1
    R2_split(b[..], p, q);                      // ◀ W1
    // ? assert multiset(b[..p])[x] == 0;
    R3_two(b[p..q], x, x - 1);                  // ◀ W1
  }
}
