/* Guide for M253 (ext4 orphan chain).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/21_file_systems/M253_orphan_chain_recovery/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M253` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no inodes, no orphan list).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` and `for` loops with invariants,
sequences, maps, sets, datatypes, lemmas), and ghost parameters (E047).
*/
module M253Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A conga line at a party. Every dancer has a number. The leader is at the front, and
  // behind[x] is the dancer holding on to x's shoulders. The last dancer has nobody behind, so the
  // last dancer is the one number that is NOT a key of behind (there is no stop value).
  datatype Conga = Conga(leader: int, behind: map<int, int>)

  // Line(g, t): the ghost list t is g's line, front to back. It is never empty.
  ghost predicate Line(g: Conga, t: seq<int>)
  {
    && |t| > 0 && t[0] == g.leader
    && (forall k: nat :: k + 1 < |t| ==> t[k] in g.behind && g.behind[t[k]] == t[k + 1])
    && t[|t| - 1] !in g.behind
  }

  // ==== Part R ===============================================================================

  // R1 · a ghost index pinned to a pointer. `ghost var k` together with
  // `invariant k < |t| && cur == t[k]` changes the GOAL LIST. Compiled code follows the links
  // (cur := g.behind[cur]) and never sees the list t, which is a ghost parameter, so it has no
  // position to count. The ghost index k is that position, for the verifier only: it moves with
  // cur (k := k + 1 next to cur := …), and the invariant pins cur to the k-th element of t. Then
  // every fact about t at k is a fact about cur: in the body, cur in g.behind means cur is not the
  // last dancer, so k + 1 < |t|; after the loop, cur !in g.behind means k is the last position.
  // Compiled code may not read k or t (a resolution error). The `decreases` line is R2's.
  method R1_last(g: Conga, ghost t: seq<int>) returns (cur: int)
    requires Line(g, t)
    ensures cur == t[|t| - 1]
  {
    cur := g.leader;
    ghost var k: nat := 0;
    while cur in g.behind
      invariant k < |t| && cur == t[k]       // ◀ R1
      decreases |t| - k
    {
      // ? assert k + 1 < |t|;
      cur := g.behind[cur];
      k := k + 1;                            // ◀ R1
    }
    // ? assert k == |t| - 1;
  }

  // R2 · `decreases |t| - n` on a walk over links changes the GOAL LIST: every pass must make
  // |t| - n smaller and keep it >= 0. With no decreases, Dafny guesses a measure from the guard:
  // `n - i` from `i < n`, the distance between the two sides from `i != n` (so `cur` itself from
  // `cur != 0`), and nothing from `cur in g.behind`. A guess about cur is useless here: the next
  // dancer's number may be larger. Nothing compiled bounds the walk either: a broken map could
  // link dancers in a circle. The ghost list says the walk ends: the measure counts the dancers
  // not reached yet. Here the index n is compiled, because the count is the answer; a ghost index
  // works the same way (R1).
  method R2_count(g: Conga, ghost t: seq<int>) returns (n: nat)
    requires Line(g, t)
    ensures n == |t|
  {
    var cur := g.leader;
    n := 1;
    while cur in g.behind
      invariant n <= |t| && cur == t[n - 1]
      decreases |t| - n                      // ◀ R2
    {
      // ? assert n < |t|;
      cur := g.behind[cur];
      n := n + 1;
    }
  }

  // R3 · a set-comprehension accumulator `invariant s == set j: nat | j < i :: F(j)` changes the
  // GOAL LIST: s is the set of the values F(j) for the positions already read. At i = 0 the set
  // is empty; one pass adds {F(i)}, and the verifier sees by itself that the comprehension up to
  // i + 1 is the one up to i plus {F(i)} (the probe), so no assert is needed. At the end, i is the
  // length and the invariant is the ensures. Type the bound variable (`j: nat`): an untyped `j`
  // bounded only by `j < i` could be any negative int, and Dafny rejects the comprehension before
  // verification ("the result of a set comprehension must be finite").
  method R3_squares(a: seq<int>) returns (s: set<int>)
    ensures s == set j: nat | j < |a| :: a[j] * a[j]
  {
    s := {};
    for i := 0 to |a|
      invariant s == set j: nat | j < i :: a[j] * a[j]     // ◀ R3
    {
      // ? assert (set j: nat | j < i + 1 :: a[j] * a[j]) == (set j: nat | j < i :: a[j] * a[j]) + {a[i] * a[i]};
      s := s + {a[i] * a[i]};
    }
  }

  // R4 · induction on an index: the recursive call `if i > 0 { R4_index(a, i - 1); }` changes the
  // CONTEXT. A fact about a[i] that follows from a rule linking each element to the one before
  // (a[k + 1] == a[k] + 2) needs every step from a[0] up to a[i]: the call gives the fact at
  // i - 1 (the induction hypothesis), and the rule at k = i - 1 turns it into the fact at i. The
  // lemma carries {:induction false}, so Dafny does not do this induction by itself and the call
  // is what proves it.
  lemma {:induction false} R4_index(a: seq<int>, i: nat)
    requires |a| > 0 && a[0] == 0
    requires forall k: nat :: k + 1 < |a| ==> a[k + 1] == a[k] + 2
    requires i < |a|
    ensures a[i] == 2 * i
  {
    if i > 0 { R4_index(a, i - 1); }     // ◀ R4
  }

  // R5 · `forall i: nat | i < |a| ensures P(i) { R4_index(a, i); }` changes the CONTEXT: it calls
  // the lemma at every i at once, and afterwards `forall i: nat :: i < |a| ==> P(i)` is known.
  // Two sequences of the same length that agree at every index are equal: the verifier does that
  // extensionality step by itself once the pointwise fact is known, so the ensures
  // `a == seq(…)` needs nothing more.
  lemma R5_whole(a: seq<int>)
    requires |a| > 0 && a[0] == 0
    requires forall k: nat :: k + 1 < |a| ==> a[k + 1] == a[k] + 2
    ensures a == seq(|a|, i => 2 * i)
  {
    // ? assert forall i: nat :: i < |a| ==> a[i] == 2 * i;
    forall i: nat | i < |a| ensures a[i] == 2 * i { R4_index(a, i); }     // ◀ R5
  }

  // R6 · `assert g.behind[t[n]] == t[n + 1];` (naming a term) changes the CONTEXT. The verifier
  // uses a `forall` fact only at terms that already occur in the proof. The dancer number t[n + 1]
  // occurs nowhere here, so "every dancer's number is positive" is never applied to it, and the
  // ensures stays unknown. The assert names t[n + 1]: Line's link rule proves it, and then the
  // positivity fact fires at n + 1.
  lemma R6_name(g: Conga, t: seq<int>, n: nat)
    requires Line(g, t)
    requires forall k: nat :: k < |t| ==> t[k] > 0
    requires n + 1 < |t| && t[n] in g.behind
    ensures g.behind[t[n]] > 0
  {
    // ? assert g.behind[t[n]] > 0;
    assert g.behind[t[n]] == t[n + 1];   // ◀ R6
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the set of the even-numbered dancers. The ghost index k is pinned to cur
  // (R1), the measure is R2's, and the accumulator is R3's with a filter (t[j] % 2 == 0). The loop
  // stops AT the last dancer, before handling it (its guard is "someone is behind cur"), so the
  // last dancer is handled after the loop.
  method W1_evens(g: Conga, ghost t: seq<int>) returns (s: set<int>)
    requires Line(g, t)
    ensures s == set j: nat | j < |t| && t[j] % 2 == 0 :: t[j]
  {
    s := {};
    var cur := g.leader;
    ghost var k: nat := 0;
    while cur in g.behind
      invariant k < |t| && cur == t[k]
      invariant s == set j: nat | j < k && t[j] % 2 == 0 :: t[j]     // ◀ W1
      decreases |t| - k
    {
      if cur % 2 == 0 { s := s + {cur}; }
      cur := g.behind[cur];
      k := k + 1;
    }
    if cur % 2 == 0 { s := s + {cur}; }                               // ◀ W1
  }

  // W2 · R4 + R5: a countdown n, n - 1, …, 0 is exactly seq(n + 1, i => n - i). The index lemma is
  // R4's with the rule s[k + 1] == s[k] - 1; the forall is R5's. The length needs no extra step:
  // the forall's fact at the last index, together with s[|s| - 1] == 0, gives |s| == n + 1.
  lemma {:induction false} W2_index(s: seq<int>, n: int, i: nat)
    requires |s| > 0 && s[0] == n
    requires forall k: nat :: k + 1 < |s| ==> s[k + 1] == s[k] - 1
    requires i < |s|
    ensures s[i] == n - i
  {
    if i > 0 { W2_index(s, n, i - 1); }                               // ◀ W2
  }

  lemma W2_countdown(s: seq<int>, n: nat)
    requires |s| > 0 && s[0] == n && s[|s| - 1] == 0
    requires forall k: nat :: k + 1 < |s| ==> s[k + 1] == s[k] - 1
    ensures s == seq(n + 1, i => n - i)
  {
    // ? assert |s| == n + 1;
    forall i: nat | i < |s| ensures s[i] == n - i { W2_index(s, n, i); }   // ◀ W2
  }
}
