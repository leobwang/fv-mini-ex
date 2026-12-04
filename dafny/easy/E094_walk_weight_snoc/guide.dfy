/* Guide for E094 (Weight of an extended walk).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E094_walk_weight_snoc/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E094` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (positions on a line, no graph).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, sequences and slices).
*/
module E094Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Dist(a, b) = the distance between positions a and b on a number line.
  // Travel(s) = the total distance walked when visiting the positions s[0], s[1], ... in order.
  // Like Weight in the exercise, it is a sum over CONSECUTIVE PAIRS that peels the first pair:
  // Travel(s) is defined from Dist(s[0], s[1]) and Travel(s[1..]), and is 0 for |s| <= 1.
  function Dist(a: int, b: int): nat { if a <= b then b - a else a - b }

  ghost function Travel(s: seq<int>): nat {
    if |s| <= 1 then 0 else Dist(s[0], s[1]) + Travel(s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · a lemma that calls itself on a smaller argument changes the CONTEXT: the call
  // `R1_induction(s[1..]);` puts the lemma's own ensures at s[1..] into the context (the induction
  // hypothesis). The verifier checks that the argument is smaller (|s[1..]| < |s|), and the call
  // must meet the lemma's own requires, so it is guarded: for |s| == 1, s[1..] is empty and
  // |s| >= 1 fails there (the probe before the if). That guard is the base case.
  // `{:induction false}` turns off Dafny's automatic induction, which would otherwise supply this
  // call by itself (and the step would teach nothing).
  lemma {:induction false} R1_induction(s: seq<int>)
    requires |s| >= 1
    ensures Travel(s) >= Dist(s[0], s[|s| - 1])
  {
    // ? R1_induction(s[1..]);
    if |s| >= 2 {
      // ? assert Travel(s) == Dist(s[0], s[1]) + Travel(s[1..]);
      // ? assert Travel(s[1..]) >= Dist(s[1], s[|s| - 1]);
      R1_induction(s[1..]);   // ◀ R1
    }
  }

  // R2 · `assert (s + [x])[1..] == s[1..] + [x];` changes the CONTEXT. Travel(s + [x]) unfolds by
  // itself to its first pair plus Travel((s + [x])[1..]), but the verifier does not see that
  // (s + [x])[1..] is s[1..] + [x]. The assert makes it compare the two sequences element by
  // element (extensionality); afterwards Travel((s + [x])[1..]) and Travel(s[1..] + [x]) are the
  // same term. R2_tail is not an induction, but it carries `{:induction false}` too: without it,
  // a failed proof makes Dafny search for an induction of its own and report "out of resource"
  // instead of the failing postcondition.
  lemma {:induction false} R2_tail(s: seq<int>, x: int)
    requires |s| >= 2
    ensures Travel(s + [x]) == Dist(s[0], s[1]) + Travel(s[1..] + [x])
  {
    // ? assert (s + [x])[1] == s[1];
    // ? assert Travel(s + [x]) == Dist(s[0], s[1]) + Travel((s + [x])[1..]);
    assert (s + [x])[1..] == s[1..] + [x];   // ◀ R2
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: staying put at the end adds no distance. x is the last position again, so
  // Travel(s + [x]) == Travel(s). Induction on s (R1), split on |s| >= 2:
  //   |s| >= 2: the tail of s + [x] is s[1..] + [x] (R2), then the induction hypothesis at s[1..]
  //             (R1); x is still the last position of s[1..];
  //   |s| == 1: s + [x] is the pair [s[0], s[0]], whose distance is 0: no step.
  lemma {:induction false} W1_stay(s: seq<int>, x: int)
    requires |s| >= 1 && x == s[|s| - 1]
    ensures Travel(s + [x]) == Travel(s)
  {
    if |s| >= 2 {
      assert (s + [x])[1..] == s[1..] + [x];   // ◀ W1
      // ? assert Travel(s[1..] + [x]) == Travel(s[1..]);
      W1_stay(s[1..], x);                      // ◀ W1
    }
  }
}
