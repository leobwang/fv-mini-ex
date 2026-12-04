/* Guide for E096 (Starts with).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E096_starts_with_prefix/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E096` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no StartsWith).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `assert`, sequences and slices, `string`).
*/
module E096Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A string is a seq<char>, so everything about sequences (|s|, s[i], s[1..], +) works on it.
  // AllSame(s, c): every character of s is c, tested from the front: s is empty, or its first
  // character is c and AllSame holds of the rest s[1..].
  predicate AllSame(s: string, c: char) {
    |s| == 0 || (s[0] == c && AllSame(s[1..], c))
  }

  // Comparable(p, s): one of p, s is a prefix of the other, tested from the front on BOTH strings:
  // one of them is empty, or the first characters agree and the rests are comparable.
  predicate Comparable(p: string, s: string) {
    |p| == 0 || |s| == 0 || (p[0] == s[0] && Comparable(p[1..], s[1..]))
  }

  // ==== Part R ===============================================================================

  // R1 · the prefix operators `p <= s` (p is a prefix of s) and `p < s` (a proper prefix: also
  // p != s) change the CONTEXT. From `p <= s` the verifier knows |p| <= |s| and p[i] == s[i] at
  // every i < |p|, so slice and tail facts about the two strings follow with no step. Proving a
  // goal `p <= s` works the same way back: lengths plus the characters it can see.
  lemma R1_prefix(p: string, s: string)
    requires p <= s && |p| > 0
  {
    // ? assert |p| <= |s|;
    // ? assert s[..|p|] == p;
    // ? assert s == p + s[|p|..];
    // ? assert p[0] == s[0] && p[1..] <= s[1..];
    // ? assert p < s;
  }

  // R2 · induction on a string, from the front: under `{:induction false}` a call of the lemma on
  // the tail s[1..] changes the CONTEXT: the lemma's `ensures` at s[1..] becomes known (the
  // induction hypothesis). The call needs |s| > 0, so it sits under `if |s| > 0`; the empty string
  // is the base case and needs nothing. A call on s itself would not terminate. Without the
  // attribute, Dafny finds this induction by itself (the probe lemma at the end).
  lemma {:induction false} R2_tail(s: string, c: char)
    ensures AllSame(s, c) <==> forall i :: 0 <= i < |s| ==> s[i] == c
  {
    if |s| > 0 {
      R2_tail(s[1..], c);                         // ◀ R2
      // ? R2_tail(s, c);
    }
  }
  // ? lemma R2_auto(s: string, c: char) ensures AllSame(s, c) <==> forall i :: 0 <= i < |s| ==> s[i] == c { }

  // R3 · refuting a prefix: `assert x[i] != y[i];` changes the CONTEXT. On concrete strings of
  // fitting lengths the verifier does not search for a position where they differ, so
  // `!(x <= y)` stays unknown. Naming one position i < |x| where the characters differ gives it
  // the counterexample to "p[i] == s[i] at every i". A longer string is refuted by its length
  // alone, and a true prefix is checked with no step.
  lemma R3_refute()
    ensures !("cat" <= "cart")
  {
    // ? assert "ca" <= "cart";
    // ? assert !("cart" <= "cat");
    // ? assert !("cat" <= "cart");
    assert "cat"[2] != "cart"[2];                 // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R1 on two strings. Comparable peels the first character off both strings, so the
  // induction does too: when both are nonempty, one call on both tails. R1 then does the rest by
  // itself: p <= s means "first characters agree and p[1..] <= s[1..]", and the same for s <= p.
  lemma {:induction false} W1_comparable(p: string, s: string)
    ensures Comparable(p, s) <==> (p <= s || s <= p)
  {
    if |p| > 0 && |s| > 0 {
      W1_comparable(p[1..], s[1..]);              // ◀ W1
    }
  }
}
