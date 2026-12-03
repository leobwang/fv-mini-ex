/* Guide for M001 (Sum of a concatenation).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/01_specs_lemmas_proof_engineering/M001_sum_of_concat/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M001` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sums).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, sequences and slices).
R4 uses `multiset(s)`, the bag of s's elements; it is defined at R4.
*/
module M001Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Evens(s) = how many elements of s are even. Like Sum in the exercise, it peels off the FIRST
  // element: Evens(s) is defined from s[0] and Evens(s[1..]).
  function Evens(s: seq<int>): nat {
    if |s| == 0 then 0 else (if s[0] % 2 == 0 then 1 else 0) + Evens(s[1..])
  }

  // Zeros(n) = the sequence of n zeros, built from the front.
  function Zeros(n: nat): seq<int> {
    if n == 0 then [] else [0] + Zeros(n - 1)
  }

  // ==== Part R ===============================================================================

  // R1 · a lemma that calls itself on a smaller argument changes the CONTEXT: the call
  // `R1_induction(s[1..]);` puts the lemma's own ensures at s[1..] into the context (the induction
  // hypothesis). The verifier checks that the argument is smaller (here |s[1..]| < |s|), so the
  // recursion is a proof by induction. `{:induction false}` turns off Dafny's automatic induction,
  // which would otherwise try to supply this call by itself.
  lemma {:induction false} R1_induction(s: seq<int>)
    ensures Evens(s) <= |s|
  {
    if |s| > 0 {
      // ? assert Evens(s) == (if s[0] % 2 == 0 then 1 else 0) + Evens(s[1..]);
      // ? assert Evens(s[1..]) <= |s[1..]|;
      R1_induction(s[1..]);   // ◀ R1
    }
  }

  // R2 · `assert (s + t)[1..] == s[1..] + t;` changes the CONTEXT. Evens(s + t) unfolds by
  // itself to the first element plus Evens((s + t)[1..]), but the verifier does not see that
  // (s + t)[1..] is s[1..] + t. The assert makes it compare the two sequences element by element
  // (extensionality); afterwards Evens((s + t)[1..]) and Evens(s[1..] + t) are the same term.
  lemma R2_tail(s: seq<int>, t: seq<int>)
    requires |s| > 0
    ensures Evens(s + t) == (if s[0] % 2 == 0 then 1 else 0) + Evens(s[1..] + t)
  {
    // ? assert (s + t)[0] == s[0];
    // ? assert Evens(s + t) == (if s[0] % 2 == 0 then 1 else 0) + Evens((s + t)[1..]);
    assert (s + t)[1..] == s[1..] + t;   // ◀ R2
  }

  // R3 · `assert s + [] == s;` changes the CONTEXT. Concatenating an empty sequence changes
  // nothing, but a function applied to s + [] is a different term from the same function applied
  // to s until the verifier compares the two sequences (extensionality, as in R2). The same holds
  // with the empty sequence on the left.
  lemma R3_empty(s: seq<int>)
    ensures Evens(s + []) == Evens(s)
  {
    // ? assert |s + []| == |s|;
    assert s + [] == s;   // ◀ R3
  }

  // R4 · `assert s == s[..k] + s[k..];` changes the CONTEXT: s is now known to be the
  // concatenation of its two pieces, so a fact stated for "x + y" applies to s. Write s as a
  // concatenation first; then use the concatenation fact at the pieces. The fact used here is
  // built in: multiset(s) is the bag of s's elements, each counted as often as it occurs (order
  // forgotten), and Dafny knows multiset(x + y) == multiset(x) + multiset(y), where + on
  // multisets adds the counts. It holds for the term x + y, not for s, until the assert.
  lemma R4_split(s: seq<int>, k: nat)
    requires k <= |s|
    ensures multiset(s) == multiset(s[..k]) + multiset(s[k..])
  {
    // ? assert |s[..k]| + |s[k..]| == |s|;
    assert s == s[..k] + s[k..];   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: Zeros(n) + t has n more even elements than t. Induction on n (R1):
  //   n > 0: the tail of the concatenation is Zeros(n - 1) + t (R2's shape), then the
  //          induction hypothesis at n - 1 (R1);
  //   n = 0: the concatenation is just t (R3's shape, the empty sequence on the left).
  lemma {:induction false} W1_zeros(n: nat, t: seq<int>)
    ensures Evens(Zeros(n) + t) == n + Evens(t)
  {
    if n > 0 {
      assert (Zeros(n) + t)[1..] == Zeros(n - 1) + t;   // ◀ W1
      // ? assert Evens(Zeros(n - 1) + t) == n - 1 + Evens(t);
      W1_zeros(n - 1, t);                                // ◀ W1
    } else {
      assert Zeros(n) + t == t;                          // ◀ W1
    }
  }

  // W2 · R4 + a lemma call: u starts with n zeros, so it has n more even elements than its rest.
  // Write u as the concatenation of its pieces (R4), then call W1 at those pieces.
  lemma W2_prefix(u: seq<int>, n: nat)
    requires n <= |u| && u[..n] == Zeros(n)
    ensures Evens(u) == n + Evens(u[n..])
  {
    assert u == u[..n] + u[n..];   // ◀ W2
    // ? assert Evens(u) == Evens(Zeros(n) + u[n..]);
    W1_zeros(n, u[n..]);           // ◀ W2
  }
}
