/* Guide for H112 (Order-state reconciliation under reordered reports).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/16_trading_systems_and_ledgers/H112_fix_report_reconciliation/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H112` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (the coin ladder).
Assumed: Dafny basics (datatypes, `match`, functions, predicates, lemmas with `requires`/`ensures`,
sequences, slices `s[1..]`, `s[..k]`, concatenation `a + b`, membership `x in s`), an induction
written as a recursive lemma call under `{:induction false}`, and a split lemma for a fold over
`a + b` (both as in M185).
*/
module H112Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Software releases Rel(major, minor); Supersedes(a, b): a is a later release than b.
  datatype Rel = Rel(major: nat, minor: nat)

  predicate Supersedes(a: Rel, b: Rel)
  {
    a.major > b.major || (a.major == b.major && a.minor > b.minor)
  }

  // The coin ladder: square i of the chessboard holds Pow2(i) coins, and Ladder(n) lists the
  // first n squares. Pow2Pos is a helper lemma (proved, not an entry).
  function Pow2(n: nat): nat
  {
    if n == 0 then 1 else 2 * Pow2(n - 1)
  }

  lemma {:induction false} Pow2Pos(n: nat)
    ensures Pow2(n) >= 1
    decreases n
  {
    if n > 0 { Pow2Pos(n - 1); }
  }

  function Ladder(n: nat): seq<nat>
  {
    seq(n, i requires 0 <= i < n => Pow2(i))
  }

  // A till: Score(s) adds up the amounts s, front first; Tally(acc, s) does the same starting
  // from the opening balance acc already in the drawer, carrying the running total.
  function Score(s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then 0 else s[0] + Score(s[1..])
  }

  function Tally(acc: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then acc else Tally(acc + s[0], s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · a two-key (lexicographic) order changes the CONTEXT: the predicate unfolds wherever it
  // is used, so transitivity, asymmetry and strictness are known with no step, and so is "the
  // first key never goes down". It is total here only because the two keys are ALL the fields.
  lemma R1_order(a: Rel, b: Rel, c: Rel)
  {
    // ? assert Supersedes(a, b) && Supersedes(b, c) ==> Supersedes(a, c);
    // ? assert !(Supersedes(a, b) && Supersedes(b, a));
    // ? assert !Supersedes(a, a);
    // ? assert Supersedes(a, b) ==> a.major >= b.major;
    // ? assert a == b || Supersedes(a, b) || Supersedes(b, a);
    // ? assert a.major == b.major ==> !Supersedes(a, b);
  }

  // R2 · `var i :| P(i);` changes the CONTEXT: membership in a sequence is an `exists` over its
  // indices, and the such-that statement names one index, so a lemma can be called at it. The
  // other direction needs the term at an index: assert the element, and membership follows.
  lemma R2_witness(n: nat, x: nat)
    requires x in Ladder(n)
    ensures x >= 1
  {
    // ? assert exists i :: 0 <= i < n && Ladder(n)[i] == x;
    // ? assert x >= 1;
    var i :| 0 <= i < n && Ladder(n)[i] == x; Pow2Pos(i);   // ◀ R2
  }

  lemma R2_member(n: nat, k: nat)
    requires k < n
    ensures Pow2(k) in Ladder(n)
  {
    assert Ladder(n)[k] == Pow2(k);   // ◀ R2
  }

  // R3 · a `forall` statement changes the CONTEXT: it proves its `ensures` for one arbitrary
  // value (the body may call a lemma there), then the whole `forall` is known. Over the indices,
  // the same fact about the members follows with no step.
  lemma R3_all(n: nat)
    ensures forall i :: 0 <= i < n ==> Ladder(n)[i] >= 1
  {
    forall i | 0 <= i < n ensures Ladder(n)[i] >= 1 { Pow2Pos(i); }   // ◀ R3
    // ? assert forall x :: x in Ladder(n) ==> x >= 1;
  }

  // R4 · `assert s == t;` on sequences changes the CONTEXT: the verifier knows facts about slices
  // (`|s[..k]|`, the elements), but it does not rewrite F(s[..k] + s[k..]) or F(s[..|s|]) into
  // F(s) until the two sequences are asserted equal.
  lemma R4_glue(s: seq<int>, k: nat)
    requires k <= |s|
    ensures Score(s[..k] + s[k..]) == Score(s)
  {
    assert s[..k] + s[k..] == s;   // ◀ R4
  }

  lemma R4_whole(s: seq<int>)
    ensures Score(s[..|s|]) == Score(s)
  {
    assert s[..|s|] == s;   // ◀ R4
  }

  // R5 · a lemma about the fold at ANY start value changes the CONTEXT at the recursive call.
  // Tally(0, s) unfolds to Tally(s[0], s[1..]): the next call is at another start value, so a
  // lemma stated only for 0 has no useful hypothesis. State it for every acc, call it at the
  // next acc, and get the case 0 from it.
  lemma {:induction false} R5_any_start(acc: int, s: seq<int>)
    ensures Tally(acc, s) == acc + Score(s)
    decreases |s|
  {
    if |s| > 0 {
      R5_any_start(acc + s[0], s[1..]);   // ◀ R5
    }
  }

  lemma R5_from_zero(s: seq<int>)
    ensures Tally(0, s) == Score(s)
  {
    // ? assert |s| > 0 ==> Tally(0, s) == Tally(s[0], s[1..]);
    R5_any_start(0, s);   // ◀ R5
  }

  // R6 · a `requires` the induction carries changes the CONTEXT (known in the body) and the GOAL
  // LIST (at the recursive call it is a goal at the NEXT start value). Each carried fact must
  // survive one step of the fold, which can take another carried fact.
  lemma {:induction false} R6_floor(acc: int, s: seq<int>, lo: int)
    requires acc >= lo                                // ◀ R6
    requires forall i :: 0 <= i < |s| ==> s[i] >= 0   // ◀ R6
    ensures Tally(acc, s) >= lo
    decreases |s|
  {
    if |s| > 0 {
      // ? assert acc + s[0] >= lo;
      R6_floor(acc + s[0], s[1..], lo);
    }
  }

  // R7 · membership `x in s` changes the CONTEXT: its facts on [a] + t, s[1..] and s[..k] are
  // known with no step, and a forall over the members of one sequence moves to another with the
  // same members. Same members does not mean same length: copies count.
  lemma R7_members(s: seq<int>, t: seq<int>, a: int, x: int, k: nat)
    requires 0 < k <= |s|
  {
    // ? assert x in [a] + t ==> x == a || x in t;
    // ? assert x in s[1..] ==> x in s;
    // ? assert x in s && x != s[0] ==> x in s[1..];
    // ? assert x in s[..k] ==> x in s;
    // ? assert x in s ==> x in s[..k];
  }

  lemma R7_same_members(a: seq<int>, b: seq<int>)
    requires forall x :: x in a <==> x in b
    requires forall x :: x in b ==> x >= 0
    ensures forall x :: x in a ==> x >= 0
  {
    // ? assert |a| == |b|;
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: a forall over the MEMBERS, with the index named inside the body.
  lemma W1_members(n: nat)
    ensures forall x :: x in Ladder(n) ==> x >= 1
  {
    forall x | x in Ladder(n)
      ensures x >= 1
    {
      var i :| 0 <= i < n && Ladder(n)[i] == x;
      Pow2Pos(i);                                 // ◀ W1
    }
  }
}
