/* Guide for H103 (RESOLVE_BENEATH paths cannot escape).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/15_security_and_sandboxing/H103_resolve_beneath_containment/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H103` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no paths, no strings).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, sequences and slices, ghost functions), a
hand-written induction with {:induction false} (M173's R1), generalizing a fixed start (M173's
R2), and front-recursive functions such as M174's Total.
*/
module H103Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Total(s) = s[0] + s[1] + … + s[|s| - 1], defined from the FRONT (M174's guide): the first
  // number plus the total of the rest s[1..].
  ghost function Total(s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then 0 else s[0] + Total(s[1..])
  }

  // Above(b, x, s) (M173's guide): start at level x and add the numbers of s one by one, front
  // to back; a level that would go below the floor b stays at b.
  ghost function Above(b: int, x: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then x else Above(b, if x + s[0] < b then b else x + s[0], s[1..])
  }

  // NeverBelow(s): every running total of s, the empty one included, is at least 0.
  ghost predicate NeverBelow(s: seq<int>)
  {
    forall k :: 0 <= k <= |s| ==> Total(s[..k]) >= 0
  }

  // ==== Part R ===============================================================================

  // R1 · `assert x + Total(s[..1]) >= 0;` changes the CONTEXT. A `forall k` hypothesis is used
  // only at terms that are already in the proof, and s[..1] is not one of them. The assert
  // mentions it, so the hypothesis is instantiated at k = 1, and Total(s[..1]) unfolds to s[0]
  // by itself (first probe). Asking for the conclusion directly does not mention the term.
  lemma R1_first(x: int, s: seq<int>)
    requires |s| > 0
    requires forall k :: 0 <= k <= |s| ==> x + Total(s[..k]) >= 0
    ensures x + s[0] >= 0
  {
    // ? assert Total(s[..1]) == s[0];
    // ? assert x + Total(s) >= 0;
    assert x + Total(s[..1]) >= 0;   // ◀ R1
  }

  // R2 · `assert s[..k + 1][1..] == s[1..][..k];` changes the CONTEXT. Total of a prefix unfolds
  // by itself to its first element plus Total of the prefix with that element dropped,
  // s[..k + 1][1..]. That is the prefix of the tail s[1..] of length k, but the verifier sees it
  // only after comparing the two element by element: the assert asks it to.
  lemma R2_tail(s: seq<int>, k: int)
    requires 0 <= k < |s|
    ensures Total(s[..k + 1]) == s[0] + Total(s[1..][..k])
  {
    // ? assert Total(s[..k + 1]) == s[0] + Total(s[..k + 1][1..]);
    // ? assert |s[..k + 1][1..]| == |s[1..][..k]|;
    assert s[..k + 1][1..] == s[1..][..k];   // ◀ R2
  }

  // R3 · a forall statement `forall k | R(k) ensures Q(k) { … }` changes the CONTEXT: its body
  // proves Q(k) for an arbitrary k with R(k) (here by a call of R2's lemma at k), and afterwards
  // `forall k :: R(k) ==> Q(k)` is known. It is how a per-k fact becomes a fact for every k.
  lemma R3_all(s: seq<int>)
    requires |s| > 0
    ensures forall k :: 0 <= k < |s| ==> Total(s[..k + 1]) == s[0] + Total(s[1..][..k])
  {
    forall k | 0 <= k < |s|
      ensures Total(s[..k + 1]) == s[0] + Total(s[1..][..k])
    {
      R2_tail(s, k);   // ◀ R3
    }
  }

  // R4 · an `exists` goal with a negated `forall` inside changes the GOAL: the verifier needs a
  // witness (it never invents one) and, for the negated forall, one index where the forall
  // fails. `var s := …;` puts the witness in; the assert about the prefix s[..1] puts in the
  // failing index. Total(s) itself it works out on the literal with no help (first probe).
  lemma R4_witness()
    ensures exists s: seq<int> :: |s| > 0 && Total(s) == 0 && !NeverBelow(s)
  {
    var s := [-1, 1];
    // ? assert Total(s) == 0;
    // ? assert !NeverBelow(s);
    assert Total(s[..1]) == -1;   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3, with M173's generalization: if every running total of s stays at or
  // above 0, the walk floored at b and started at b never meets its floor, so
  // Above(b, b, s) == b + Total(s). NeverBelow(s) is not inherited by s[1..] ([1, -1] has it,
  // [-1] does not), so the general lemma starts at any x >= b and adds the slack x - b, how far
  // x sits above the floor, to every running total:
  //   move the hypothesis to the tail: a forall statement (R3) whose body is R2's assert;
  //   the first number's bound: R1's assert at k = 1 (it keeps x + s[0] >= b);
  //   the induction call on s[1..] from the level after s[0];
  //   the fixed start is the general lemma at x = b (slack 0).
  lemma {:induction false} W1_gen(b: int, x: int, s: seq<int>)
    requires b <= x
    requires forall k :: 0 <= k <= |s| ==> x - b + Total(s[..k]) >= 0
    ensures Above(b, x, s) == x + Total(s)
    decreases |s|
  {
    if |s| > 0 {
      forall k | 0 <= k <= |s| - 1
        ensures x + s[0] - b + Total(s[1..][..k]) >= 0
      {
        assert s[..k + 1][1..] == s[1..][..k];   // ◀ W1
      }
      assert x - b + Total(s[..1]) >= 0;   // ◀ W1
      W1_gen(b, x + s[0], s[1..]);   // ◀ W1
    }
  }

  lemma W1_never_floored(b: int, s: seq<int>)
    requires NeverBelow(s)
    ensures Above(b, b, s) == b + Total(s)
  {
    W1_gen(b, b, s);   // ◀ W1
  }
}
