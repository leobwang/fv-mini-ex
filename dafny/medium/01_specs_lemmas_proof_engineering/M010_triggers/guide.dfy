/* Guide for M010 (Triggers).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/01_specs_lemmas_proof_engineering/M010_triggers/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M010` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no f, no Marked).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, quantifiers `forall x :: …`, sequences).
*/
module M010Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Uninterpreted: the verifier knows nothing about them except what a `requires` says.
  // h(n) is some integer, P(n) and Tagged(k) are some true/false facts.
  ghost function h(n: int): int
  ghost predicate P(n: int)
  ghost predicate Tagged(k: int)

  // ==== Part R ===============================================================================

  // R1 · a quantified hypothesis and its TRIGGER. A `requires forall n :: …` is not used for every
  // n: the verifier adds the instance at n := t only when terms matching the quantifier's trigger
  // are present. Dafny picks the trigger from the body. For `h(n + 1) == h(n) + 2` it is the pair
  // {h(n), h(n + 1)} (a multi-trigger): the instance n := t needs BOTH h(t) and h(t + 1) to occur.
  // Mentioning a term changes the CONTEXT: the instances it completes are added.
  lemma R1_mention()
    requires forall n :: h(n + 1) == h(n) + 2
    ensures h(2) == h(0) + 4
  {
    // ? assert h(2) == h(0) + 4;
    var mid := h(1);            // ◀ R1
    // ? assert h(1) == h(0) + 2;
  }

  // A reflexive fact mentions nothing: `h(1) == h(1)` is simplified to `true` before the
  // verifier looks for trigger terms.
  lemma R1_reflexive()
    requires forall n :: h(n + 1) == h(n) + 2
  {
    assert h(1) == h(1);
    // ? assert h(2) - h(0) == 4;
  }

  // R2 · a chained comparison `assert a <= b <= c;` means `a <= b && b <= c`. It changes the GOAL,
  // then the CONTEXT: each link is a separate goal, proved from an instance of the hypothesis
  // (writing the link mentions both of its terms, R1), and afterwards every link is known, so
  // `a <= c` follows.
  lemma R2_chain()
    requires forall n :: h(n + 1) <= h(n)
    ensures h(4) <= h(1)
  {
    // ? assert h(4) <= h(1);
    // ? assert h(3) <= h(2);
    assert h(4) <= h(3) <= h(2) <= h(1);   // ◀ R2
  }

  // R3 · the forall statement `forall n ensures Q(n) { … }` changes the GOAL: to prove
  // `forall n :: Q(n)`, prove Q(n) for one arbitrary n inside the block, where n is a name you can
  // write terms with. Afterwards `forall n :: Q(n)` is known. Here the instance needed is at n,
  // and only the block can mention P(n + 1).
  lemma R3_forall()
    requires forall n :: P(n) ==> P(n + 1)
    ensures forall n :: P(n) ==> P(n + 2)
  {
    forall n
      ensures P(n) ==> P(n + 2)
    {
      // ? assert P(n) ==> P(n + 2);
      assert P(n) ==> P(n + 1);  // ◀ R3
    }
    // ? assert forall n :: P(n) ==> P(n + 2);
  }

  // R4 · an explicit trigger `forall k {:trigger Tagged(k)} :: …` replaces the one Dafny would pick.
  // The instance k := t is added only when a term Tagged(t) occurs, even if Tagged does not appear
  // in the body at all and h(t) is right there in the goal. A tautology that mentions the term
  // changes the CONTEXT, like R1. (`Tagged(5) == Tagged(5)` is reflexive and mentions nothing.)
  lemma R4_explicit()
    requires forall k {:trigger Tagged(k)} :: 0 <= k ==> h(k) >= k
    ensures h(5) >= 5
  {
    // ? assert h(5) >= 5;
    assert Tagged(5) || !Tagged(5);   // ◀ R4
  }

  // The same hypothesis with Dafny's own trigger, h(k): the goal mentions h(5), so it fires alone.
  lemma R4_default()
    requires forall k :: 0 <= k ==> h(k) >= k
    ensures h(5) >= 5
  {
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a sequence sorted between neighbours is sorted three apart. The hypothesis's
  // trigger is {s[i], s[i + 1]}: the goal mentions s[0] and s[3] only, so write the chain.
  lemma W1_neighbours(s: seq<int>)
    requires |s| >= 4
    requires forall i :: 0 <= i < |s| - 1 ==> s[i] <= s[i + 1]
    ensures s[0] <= s[3]
  {
    // ? assert s[0] <= s[1];
    assert s[0] <= s[1] <= s[2] <= s[3];   // ◀ W1
  }

  // W2 · R3 + R2: the same, for every position: each element is at most the one three ahead.
  // A forall statement with a range (`forall i | R(i) ensures …`) proves it for one arbitrary i;
  // the chain in its body mentions the terms in between.
  lemma W2_all(s: seq<int>)
    requires forall i :: 0 <= i < |s| - 1 ==> s[i] <= s[i + 1]
    ensures forall i :: 0 <= i < |s| - 3 ==> s[i] <= s[i + 3]
  {
    forall i | 0 <= i < |s| - 3
      ensures s[i] <= s[i + 3]
    {
      assert s[i] <= s[i + 1] <= s[i + 2] <= s[i + 3];   // ◀ W2
    }
  }

  // W3 · R3 + R4: an explicit trigger, used for every k in a range. Each k needs its own
  // Tagged(k) term, so the tautology goes inside the forall statement.
  lemma W3_tagged()
    requires forall k {:trigger Tagged(k)} :: 0 <= k ==> h(k) >= k
    ensures forall k :: 0 <= k < 10 ==> h(k) >= k
  {
    forall k | 0 <= k < 10
      ensures h(k) >= k
    {
      assert Tagged(k) || !Tagged(k);   // ◀ W3
    }
  }
}
