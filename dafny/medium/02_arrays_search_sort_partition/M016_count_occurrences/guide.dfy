/* Guide for M016 (Count occurrences).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M016_count_occurrences/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M016` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no counting, no x).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` loops with invariants, arrays,
sequences, slices and `+` on sequences).
*/
module M016Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Sum(s) = s[0] + s[1] + ... + s[|s| - 1]. It peels off the FIRST element: Sum(s) is defined
  // from Sum(s[1..]). A loop that scans an array from the left grows a prefix at the BACK, so the
  // two do not line up by themselves. Sum is an ordinary (compiled) function, so R3 may call it in
  // code; the exercise's spec function is a `ghost function`, which code cannot call.
  function Sum(s: seq<int>): int { if |s| == 0 then 0 else s[0] + Sum(s[1..]) }

  // ==== Part R ===============================================================================

  // R1 · `assert (s + t)[1..] == s[1..] + t;` changes the CONTEXT. Sum(s + t) unfolds to
  // (s + t)[0] + Sum((s + t)[1..]). The verifier knows (s + t)[0] == s[0], but it does not see
  // that "s + t without its first element" is the sequence s[1..] + t. The assert makes it compare
  // the two element by element (extensionality); afterwards Sum((s + t)[1..]) is Sum(s[1..] + t).
  lemma R1_front(s: seq<int>, t: seq<int>)
    requires |s| > 0
    ensures Sum(s + t) == s[0] + Sum(s[1..] + t)
  {
    // ? assert (s + t)[0] == s[0];
    // ? assert Sum(s + t) == s[0] + Sum((s + t)[1..]);
    assert (s + t)[1..] == s[1..] + t;      // ◀ R1
  }

  // R2 · a lemma that calls itself on s[1..] is a proof by induction on s. It changes the CONTEXT
  // of the case |s| > 0: the lemma's `ensures` at s[1..] becomes known (the induction hypothesis).
  // Dafny tries such an induction by itself on simple lemmas; `{:induction false}` switches that
  // off, so here you see what the recursive call does.
  lemma {:induction false} R2_nonneg(s: seq<int>)
    requires forall k :: 0 <= k < |s| ==> s[k] >= 0
    ensures Sum(s) >= 0
  {
    if |s| > 0 {
      // ? assert Sum(s[1..]) >= 0;
      R2_nonneg(s[1..]);                    // ◀ R2
    }
  }

  // R3 · a lemma call `L(e);` changes the CONTEXT: L's `ensures`, with e put in for its parameter,
  // becomes known after the call (and L's `requires` at e becomes a goal). A lemma proves nothing
  // at a use site until it is called there.
  method R3_call(a: array<int>) returns (t: int)
    requires forall k :: 0 <= k < a.Length ==> a[k] >= 0
    ensures t >= 0
  {
    t := Sum(a[..]);
    // ? assert t >= 0;
    R2_nonneg(a[..]);                       // ◀ R3
  }

  // R4 · `assert s[..i + 1] == s[..i] + [s[i]];` changes the CONTEXT. A lemma about `xs + [y]`
  // speaks about an append; a loop speaks about the prefix s[..i + 1]. They are the same sequence,
  // but the verifier sees that only after this extensionality step.
  lemma R4_prefix(s: seq<int>, i: nat)
    requires i < |s|
    ensures Sum(s[..i + 1]) == Sum(s[..i] + [s[i]])
  {
    // ? assert |s[..i + 1]| == |s[..i] + [s[i]]|;
    assert s[..i + 1] == s[..i] + [s[i]];   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: Sum of an append is the sum of the parts, by induction on s.
  //   case |s| == 0: s + t is t;
  //   case |s| > 0: unfold Sum(s + t) at the front (R1), then the induction hypothesis (R2).
  lemma {:induction false} W1_append(s: seq<int>, t: seq<int>)
    ensures Sum(s + t) == Sum(s) + Sum(t)
  {
    if |s| == 0 {
      assert s + t == t;                    // ◀ W1
    } else {
      assert (s + t)[1..] == s[1..] + t;    // ◀ W1
      W1_append(s[1..], t);                 // ◀ W1
    }
  }

  // W2 · R3 + R4: total of an array with a running total t.
  //   invariant: t is the Sum of the part already scanned;
  //   in the body: the prefix grows by one element (R4), and W1 at that append (R3);
  //   after the loop: the scanned part a[..a.Length] is the whole array a[..].
  method W2_total(a: array<int>) returns (t: int)
    ensures t == Sum(a[..])
  {
    t := 0;
    for i := 0 to a.Length
      invariant t == Sum(a[..i])            // ◀ W2
    {
      assert a[..i + 1] == a[..i] + [a[i]]; // ◀ W2
      W1_append(a[..i], [a[i]]);            // ◀ W2
      // ? assert Sum([a[i]]) == a[i];
      t := t + a[i];
    }
    // ? assert t == Sum(a[..a.Length]);
    // ? assert t == Sum(a[..]);
    assert a[..a.Length] == a[..];          // ◀ W2
  }
}
