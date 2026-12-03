/* Guide for M021 (Filter into a fresh array).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M021_filter_positives/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M021` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (even elements, not positives;
a buffer as long as the input, not one of the exact size).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` loops with invariants, arrays,
sequences, slices and `+` on sequences), and M020 (allocating with `new`, unfolding on a prefix).
*/
module M021Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Evens(s) = the even elements of s, in order. It peels off the LAST element: Evens(s) is
  // defined from Evens(s[..|s| - 1]), and keeps the last element only when it is even. It is a
  // ghost function: proofs, invariants and contracts may mention it, compiled code may not call it.
  ghost function Evens(s: seq<int>): seq<int> {
    if |s| == 0 then [] else Evens(s[..|s| - 1]) + (if s[|s| - 1] % 2 == 0 then [s[|s| - 1]] else [])
  }

  // ==== Part R ===============================================================================

  // R1 · `r := new int[c]` changes the CONTEXT: afterwards r.Length == c and fresh(r). The length
  // is fixed at that moment; an array never grows. So when the length must be exactly a count,
  // compute the count first and allocate after it. Here the count c arrives already computed (the
  // requires); the first allocation is a guess (|s| is only an upper bound), and the step
  // allocates again with the count.
  method R1_exact(s: seq<int>, c: nat) returns (r: array<int>)
    requires c == |Evens(s)|
    ensures fresh(r) && r.Length == |Evens(s)|
  {
    r := new int[|s|];
    // ? assert r.Length == |s|;
    r := new int[c];                     // ◀ R1
    // ? assert r.Length == c;
  }

  // R2 · `assert s[..k + 1][..k] == s[..k];` changes the CONTEXT. Evens(s[..k + 1]) unfolds by
  // itself to Evens(s[..k + 1][..k]) + (last element, if even), but the verifier does not see
  // that s[..k + 1][..k] is the sequence s[..k]. The assert makes it compare the two element by
  // element (extensionality); afterwards Evens(s[..k + 1]) is Evens(s[..k]) + (last element).
  lemma R2_unfold(s: seq<int>, k: nat)
    requires k < |s|
    ensures Evens(s[..k + 1]) == Evens(s[..k]) + (if s[k] % 2 == 0 then [s[k]] else [])
  {
    // ? assert Evens(s[..k + 1]) == Evens(s[..k + 1][..k]) + (if s[k] % 2 == 0 then [s[k]] else []);
    assert s[..k + 1][..k] == s[..k];    // ◀ R2
  }

  // R3 · an invariant `r[..i] == t` (an array slice equal to a sequence) changes the GOAL LIST like
  // any invariant. The slice r[..i] is the sequence of r's first i elements as they are now, so the
  // invariant says "the part written so far IS this sequence". Writing r[i] := v makes
  // r[..i + 1] == r[..i] + [v] known by itself, and its length |r[..i]| == i is known too.
  method R3_copy(s: seq<int>) returns (r: array<int>)
    ensures r[..] == s
  {
    r := new int[|s|];
    for i := 0 to |s|
      invariant r[..i] == s[..i]         // ◀ R3
    {
      // ? assert |r[..i]| == i;
      r[i] := s[i];
      // ? assert r[..i + 1] == r[..i] + [s[i]];
    }
    // ? assert r[..] == r[..|s|];
  }

  // R4 · a lemma that calls itself on s[..|s| - 1] is a proof by induction on |s| that drops the
  // LAST element, matching how Evens is defined. The call changes the CONTEXT of the case |s| > 0:
  // the lemma's `ensures` at s[..|s| - 1] becomes known (the induction hypothesis). Dafny tries
  // such an induction by itself; `{:induction false}` switches that off, so you see the call work.
  lemma {:induction false} R4_len(s: seq<int>)
    ensures |Evens(s)| <= |s|
  {
    if |s| > 0 {
      // ? assert |Evens(s[..|s| - 1])| <= |s| - 1;
      R4_len(s[..|s| - 1]);              // ◀ R4
    }
  }

  // R5 · a lemma call before an array write changes the CONTEXT so the index check passes. Writing
  // r[e] is a goal "0 <= e < r.Length". When e is the length of a spec function's result, nothing
  // relates it to r.Length until a lemma says so: call it just before the write.
  method R5_write(s: seq<int>, r: array<int>, e: nat)
    requires r.Length == |s| + 1 && e == |Evens(s)|
    modifies r
  {
    // ? assert e < r.Length;
    R4_len(s);                           // ◀ R5
    r[e] := 0;
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R4: a prefix of s has at most i even elements, by induction on i.
  //   case i > 0: unfold Evens(s[..i]) one element (R2, with i - 1 for k), then the induction
  //   hypothesis at i - 1 (R4); case i == 0: s[..0] is empty.
  lemma {:induction false} W1_prefix(s: seq<int>, i: nat)
    requires i <= |s|
    ensures |Evens(s[..i])| <= i
  {
    if i > 0 {
      // ? assert Evens(s[..i]) == Evens(s[..i - 1]) + (if s[i - 1] % 2 == 0 then [s[i - 1]] else []);
      assert s[..i][..i - 1] == s[..i - 1];   // ◀ W1
      W1_prefix(s, i - 1);                    // ◀ W1
    }
  }

  // W2 · R3 + R2 + R5: copy the even elements of a, in order, to the front of a buffer r as long
  // as a; k counts them. Two indices: i reads a, k writes r, and k falls behind i.
  //   invariants: a bound so that r[..k] makes sense (k <= a.Length); the front of r is the
  //   answer so far (R3);
  //   in the body: unfold Evens one element (R2), then W1 at i + 1 gives k < r.Length (R5);
  //   after the loop: a[..a.Length] is a[..].
  method W2_keep_evens(a: array<int>) returns (r: array<int>, k: nat)
    ensures r.Length == a.Length && k <= a.Length
    ensures r[..k] == Evens(a[..])
  {
    r := new int[a.Length];
    k := 0;
    for i := 0 to a.Length
      invariant k <= a.Length
      invariant r[..k] == Evens(a[..i])       // ◀ W2
    {
      assert a[..i + 1][..i] == a[..i];       // ◀ W2
      // ? assert |Evens(a[..i + 1])| <= i + 1;
      W1_prefix(a[..], i + 1);                // ◀ W2
      if a[i] % 2 == 0 {
        r[k] := a[i];
        k := k + 1;
      }
    }
    assert a[..a.Length] == a[..];            // ◀ W2
  }
}
