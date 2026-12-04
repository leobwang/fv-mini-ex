/* Guide for E098 (Cancel a common prefix).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E098_cancel_common_prefix/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E098` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects. The exercise has
one short lemma, so there is no Part W: R2 already combines the two entries, on the other side of
the string.
Assumed: Dafny basics (lemmas, `requires`/`ensures`, sequences, slices and concatenation). A
`string` is a `seq<char>`, so every sequence fact holds for strings.
*/
module E098Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // NoSpace(s): no character of the string s is a space.
  predicate NoSpace(s: string) {
    forall i :: 0 <= i < |s| ==> s[i] != ' '
  }

  // ==== Part R ===============================================================================

  // R1 · the rest of a concatenation, `(u + v)[|u|..]`, changes the CONTEXT. Once this term
  // occurs, the verifier knows by itself that it is v (second probe); likewise (u + v)[..|u|] is
  // u. But it never writes such a term down on its own: from a fact about the whole string u + v
  // it gets a fact about the rest v only after you mention the rest as a slice of u + v (first
  // probe: before the step, NoSpace(v) is unknown). Asserting the equation is the usual way to
  // mention it.
  lemma R1_rest(u: string, v: string)
    requires NoSpace(u + v)
    ensures NoSpace(v)
  {
    // ? assert NoSpace(v);
    // ? assert (u + v)[|u|..] == v;
    assert v == (u + v)[|u|..];   // ◀ R1
  }

  // R2 · `assert s == e;` with e built from a hypothesis changes the CONTEXT. A goal s == t
  // between sequences is proved element by element (same length, same element at every index),
  // but only with facts about terms that occur. From s + c == t + c the verifier knows that the
  // lengths agree (first probe) and nothing about s[i] and t[i] (second probe). Writing s as a
  // piece of s + c links s to the hypothesis: (s + c)[..|s|] is s (as in R1), it is
  // (t + c)[..|s|] because s + c == t + c, and that is t because |s| == |t|.
  lemma R2_suffix(s: string, t: string, c: string)
    requires s + c == t + c
    ensures s == t
  {
    // ? assert |s| == |t|;
    // ? assert forall i :: 0 <= i < |s| ==> s[i] == t[i];
    assert s == (s + c)[..|s|];   // ◀ R2
  }
}
