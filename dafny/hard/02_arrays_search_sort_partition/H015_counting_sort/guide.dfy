/* Guide for H015 (Counting sort).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/02_arrays_search_sort_partition/H015_counting_sort/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H015` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's. Everything is mirrored: the
guide's count Tally peels the FIRST element and tallies from the right; it emits in DESCENDING
order (Desc). The exercise's Count peels the LAST element, counts from the left, and emits in
ascending order.
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, arrays,
sequences and slices), `multiset` for "a permutation of" (M029, H009), a call to a helper method
with its own contract (H009 R1), a ghost function unfolded on an array prefix with
`assert a[..i + 1][..i] == a[..i];` (M020 R3).
*/
module H015Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Desc(s): s is in descending order, every earlier element is >= every later one (all pairs).
  // Tally(s, x): how many times x occurs in s, peeling off the FIRST element. It is ghost: specs,
  // invariants, asserts and lemmas may use it, compiled code may not.
  // multiset(s)[x] is the MULTIPLICITY of x in s: how many times x occurs in s (0 if it does not).
  // Arrays are b (input) and z (counts), sequences s and t, a value bound k.
  predicate Desc(s: seq<int>) { forall p, q :: 0 <= p < q < |s| ==> s[p] >= s[q] }

  ghost function Tally(s: seq<int>, x: int): nat
  {
    if |s| == 0 then 0 else (if s[0] == x then 1 else 0) + Tally(s[1..], x)
  }

  // ==== Part R ===============================================================================

  // R1 · `new T[n](x => e)` (an initializer lambda) changes the CONTEXT: afterwards the new array
  // has length n and every element x holds e, and it is fresh. `new nat[n]` alone fills the array
  // with default values that the verifier does NOT know. The lambda body is checked on its own, so
  // to index a sequence it needs `requires 0 <= j < |s|` before the `=>`.
  method R1_zeros(n: nat) returns (z: array<nat>)
    ensures z.Length == n && forall x :: 0 <= x < n ==> z[x] == 0
  {
    z := new nat[n](x => 0);
    // ? z := new nat[n];
  }

  method R1_double(s: seq<int>) returns (b: array<int>)
    ensures fresh(b) && b.Length == |s|
    ensures forall j :: 0 <= j < |s| ==> b[j] == 2 * s[j]
  {
    b := new int[|s|](j requires 0 <= j < |s| => 2 * s[j]);
    // ? var bad := new int[|s|](j => 2 * s[j]);
  }

  // R2 · `assert b[..b.Length] == b[..];` changes the CONTEXT. A loop over i := 0 to b.Length ends
  // with its invariant about b[..b.Length]; the postcondition talks about b[..]. The verifier
  // treats the two as different terms until the assert compares them element by element.
  method R2_zeros_in(b: array<int>) returns (n: nat)
    ensures n == multiset(b[..])[0]
  {
    n := 0;
    for i := 0 to b.Length
      invariant n == multiset(b[..i])[0]
    {
      if b[i] == 0 { n := n + 1; }
    }
    // ? assert n == multiset(b[..b.Length])[0];
    assert b[..b.Length] == b[..];          // ◀ R2
  }

  // R3 · a MULTIPLICITY-SHAPED invariant `forall x :: multiset(t)[x] == (if C(x) then e else 0)`
  // changes the GOAL LIST. One invariant fixes the count of EVERY value, including the values that
  // must not occur (count 0). Appending one element changes one count, so the invariant is kept
  // with no step. Known with no step about multiplicities: the count after appending, and 0 for a
  // value that no element can equal (R3_known).
  method R3_copies(v: int, n: nat) returns (t: seq<int>)
    ensures forall x :: multiset(t)[x] == if x == v then n else 0
  {
    t := [];
    for i := 0 to n
      invariant forall x :: multiset(t)[x] == if x == v then i else 0   // ◀ R3
    {
      t := t + [v];
      // ? assert multiset(t)[v] == i + 1;
    }
  }

  lemma R3_known(s: seq<int>, v: int, k: nat)
    requires forall j :: 0 <= j < |s| ==> 0 <= s[j] < k
  {
    // ? assert multiset(s + [v])[v] == multiset(s)[v] + 1;
    // ? assert multiset(s)[k] == 0;
    // ? assert multiset(s)[-1] == 0;
  }

  // R4 · a LEMMA BY INDUCTION relating a recursive count to multiset changes the CONTEXT at every
  // call: afterwards Tally(s, x) == multiset(s)[x] is known for the s and x of the call. Its body
  // has two steps: the recursive call on the shorter s[1..] (the induction hypothesis) and the
  // split of s into its first element and the rest, after which multiset(s) is the sum of the two
  // parts' multisets. {:induction false} turns off Dafny's own induction so the call is needed.
  lemma {:induction false} R4_tally_is_multiplicity(s: seq<int>, x: int)
    ensures Tally(s, x) == multiset(s)[x]
  {
    if |s| > 0 {
      // ? assert multiset(s)[x] == (if s[0] == x then 1 else 0) + multiset(s[1..])[x];
      R4_tally_is_multiplicity(s[1..], x);   // ◀ R4
      assert s == [s[0]] + s[1..];            // ◀ R4
    }
  }

  // R5 · `forall x | R(x) { L(x); }` (a forall statement whose body is one lemma call) changes the
  // CONTEXT: afterwards `forall x :: R(x) ==> (L's ensures at x)` is known. A single call L(3)
  // gives the fact at 3 only; the forall statement gives it at every x in the range.
  method R5_counts_to_multiset(b: array<int>, z: array<nat>, k: nat)
    requires z.Length == k
    requires forall x :: 0 <= x < k ==> z[x] == Tally(b[..], x)
    ensures forall x :: 0 <= x < k ==> z[x] == multiset(b[..])[x]
  {
    forall x | 0 <= x < k { R4_tally_is_multiplicity(b[..], x); }   // ◀ R5
  }

  // R6 · `assert multiset(s) == multiset(t);` changes the CONTEXT. As a goal, an equation between
  // multisets is proved value by value (extensionality): equal counts for every x suffice. Equal
  // counts do not give equal LENGTHS by themselves. The size |multiset(s)| is |s|, but the
  // verifier uses that only where the term |multiset(s)| appears: for two sequences, assert the
  // equation, then the equation of the sizes. When one side is an array slice b[..], the
  // equation alone is enough (the slice's length facts supply the rest).
  lemma R6_length(s: seq<int>, t: seq<int>)
    requires forall x :: multiset(s)[x] == multiset(t)[x]
    ensures |s| == |t|
  {
    // ? assert |multiset(s)| == |s|;
    assert multiset(s) == multiset(t);              // ◀ R6
    assert |multiset(s)| == |multiset(t)|;          // ◀ R6
  }

  lemma R6_array(s: seq<int>, b: array<int>)
    requires forall x :: multiset(s)[x] == multiset(b[..])[x]
    ensures |s| == b.Length
  {
    assert multiset(s) == multiset(b[..]);          // ◀ R6
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + Tally: tally the values of b, all in [0, k), into a fresh count array z, scanning
  // from the RIGHT. z[x] is Tally of the part already scanned, the suffix b[i..].
  //   start: every count 0 (R1);  body: add 1 to the count of b[i];
  //   invariant: the counts of the scanned suffix. Tally peels the FIRST element, so on the suffix
  //   b[i..] it unfolds to b[i] and Tally(b[i + 1..], x) with no step (the probe).
  method W1_tally(b: array<int>, k: nat) returns (z: array<nat>)
    requires forall j :: 0 <= j < b.Length ==> 0 <= b[j] < k
    ensures fresh(z) && z.Length == k
    ensures forall x :: 0 <= x < k ==> z[x] == Tally(b[..], x)
  {
    z := new nat[k](x => 0);
    for i := b.Length downto 0
      invariant forall x :: 0 <= x < k ==> z[x] == Tally(b[i..], x)   // ◀ W1
    {
      // ? assert Tally(b[i..], b[i]) == 1 + Tally(b[i + 1..], b[i]);
      z[b[i]] := z[b[i]] + 1;
    }
  }

  // W2 · R3 + Desc: append n copies of v to a descending s whose elements are all >= v. The result
  // is descending, all >= v, and each count is s's, plus n for v. Three invariants: the order, the
  // bound (it keeps the order when v is appended) and R3's multiplicity shape.
  method W2_run(s: seq<int>, v: int, n: nat) returns (t: seq<int>)
    requires Desc(s) && forall j :: 0 <= j < |s| ==> s[j] >= v
    ensures Desc(t) && forall j :: 0 <= j < |t| ==> t[j] >= v
    ensures forall x :: multiset(t)[x] == multiset(s)[x] + (if x == v then n else 0)
  {
    t := s;
    for i := 0 to n
      invariant Desc(t)                                                      // ◀ W2
      invariant forall j :: 0 <= j < |t| ==> t[j] >= v                       // ◀ W2
      invariant forall x :: multiset(t)[x] == multiset(s)[x] + (if x == v then i else 0)   // ◀ W2
    {
      t := t + [v];
    }
  }

  // W3 · W2 in an outer loop: from counts z, emit z[x] copies of every x, LARGEST value first, so
  // the result is descending. `for v := z.Length downto 0` runs v = z.Length - 1, …, 0; the
  // invariants are about the value of v at the loop head, where the values v … z.Length - 1 are
  // done. The call's requires must be carried by invariants: the order and the bound.
  method W3_emit_desc(z: array<nat>) returns (t: seq<int>)
    ensures Desc(t)
    ensures forall x :: multiset(t)[x] == if 0 <= x < z.Length then z[x] else 0
  {
    t := [];
    for v := z.Length downto 0
      invariant Desc(t)                                                       // ◀ W3
      invariant forall j :: 0 <= j < |t| ==> t[j] >= v                        // ◀ W3
      invariant forall x :: multiset(t)[x] == if v <= x < z.Length then z[x] else 0   // ◀ W3
    {
      t := W2_run(t, v, z[v]);
    }
  }
}
