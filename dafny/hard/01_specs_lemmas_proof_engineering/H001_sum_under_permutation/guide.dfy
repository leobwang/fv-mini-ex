/* Guide for H001 (Sum is invariant under permutation).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/01_specs_lemmas_proof_engineering/H001_sum_under_permutation/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H001` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Sum, and a sub-bag, not
equal bags).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, sequences and slices), induction by a recursive
lemma call with `{:induction false}` (M001, M006), sequence extensionality asserts (M001), and
`var k :| P(k);` (E026).
*/
module H001Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // No functions of its own: every entry is a lemma about sequences of integers and their bags.
  // multiset(s) is the bag of s's elements; A <= B on bags means every value occurs in B at least
  // as often as in A (a sub-bag); A - multiset{x} removes one copy of x.

  // ==== Part R ===============================================================================

  // R1 · `assert u[i] in multiset(u);` changes the CONTEXT. "x occurs in the sequence" (x in t) and
  // "x occurs in the bag" (x in multiset(t)) are linked by a built-in fact, but the verifier uses
  // it only for a membership it is asked about in the BAG form. A relation between two bags
  // (here a sub-bag) then carries the membership across: u[i] in multiset(u), so in multiset(t),
  // so in t. Asking for u[i] in t directly (the first probe) fails.
  lemma R1_Member(u: seq<int>, t: seq<int>, i: int)
    requires 0 <= i < |u| && multiset(u) <= multiset(t)
    ensures u[i] in t
  {
    // ? assert u[i] in t;
    assert u[i] in multiset(u);   // ◀ R1
    // ? assert exists k :: 0 <= k < |t| && t[k] == u[i];
  }

  // R2 · `var k :| P(k);` (assign such that) changes the GOAL LIST and then the CONTEXT. Goal: some
  // k satisfies P (the verifier must know `exists k :: P(k)`). Afterwards k is a fresh name and
  // P(k) is known, so k can be used in terms and lemma calls. Here x in multiset(t) is enough for
  // the existence of a position of x in t. The first probe asks for a position of x + 1, which
  // nothing guarantees.
  lemma R2_Pick(t: seq<int>, x: int)
    requires x in multiset(t)
  {
    // ? var bad :| 0 <= bad < |t| && t[bad] == x + 1;
    var k :| 0 <= k < |t| && t[k] == x;
    // ? assert t[k] == x;
  }

  // R3 · `assert s == s[..|s| - 1] + [s[|s| - 1]];` changes the CONTEXT. Dafny knows
  // multiset(a + b) == multiset(a) + multiset(b) for the TERM a + b (first probe), not for s until
  // s is written as that concatenation (second probe). After the extensionality assert, s's bag is
  // the bag of all but the last element plus one copy of the last, and the difference form
  // "multiset(s) - multiset{last}" follows. The same step works with the element at the front,
  // or in the middle as three pieces.
  lemma R3_DropLast(s: seq<int>)
    requires |s| > 0
    ensures multiset(s[..|s| - 1]) == multiset(s) - multiset{s[|s| - 1]}
  {
    // ? assert multiset(s[..|s| - 1] + [s[|s| - 1]]) == multiset(s[..|s| - 1]) + multiset{s[|s| - 1]};
    // ? assert multiset(s) == multiset(s[..|s| - 1]) + multiset{s[|s| - 1]};
    assert s == s[..|s| - 1] + [s[|s| - 1]];   // ◀ R3
    // ? assert multiset(s[..|s| - 1]) + multiset{s[|s| - 1]} == multiset(s);
  }

  // R4 · `assert multiset(a) == multiset(a) + multiset{x} - multiset{x};` changes the CONTEXT.
  // Cancelling the same element on both sides of a bag equation is not automatic: for bags A, B,
  // from A + multiset{x} == B + multiset{x} the verifier does not get A == B. Writing A as
  // (A + multiset{x}) - multiset{x} turns the equation into "A == (B + multiset{x}) -
  // multiset{x}", which it can simplify. Better still, state bag facts in the difference form
  // (R3) from the start, and nothing needs cancelling.
  lemma R4_Cancel(a: seq<int>, b: seq<int>, x: int)
    requires multiset(a) + multiset{x} == multiset(b) + multiset{x}
    ensures multiset(a) == multiset(b)
  {
    // ? assert multiset(a) == multiset(b);
    assert multiset(a) == multiset(a) + multiset{x} - multiset{x};   // ◀ R4
  }

  // R5 · `t[i := v]` (t with entry i replaced by v) needs no step for bags: the verifier knows the
  // bag of an updated sequence by itself, one copy of the old t[i] out and one copy of v in. So a
  // sequence of updates that only moves values around keeps the bag (W2).
  lemma R5_Update(t: seq<int>, i: int, v: int)
    requires 0 <= i < |t|
  {
    // ? assert multiset(t[i := v]) == multiset(t) - multiset{t[i]} + multiset{v};
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + induction: a sub-bag of t is no longer than t. Induction on u, with a
  // second argument that is NOT t[1..]:
  //   u[0] occurs in t (R1's step at the front, unmarked here: without it the :| fails) and
  //   gets a name k (R2);
  //   t's bag with one copy of u[0] removed is the bag of t[..k] + t[k + 1..] (R3's step,
  //   element in the middle), and u[1..]'s bag is u's minus one copy of u[0] (R3's step at the
  //   front, then the difference form);
  //   then the induction hypothesis at u[1..] and t with entry k cut out.
  lemma {:induction false} W1_SubLen(u: seq<int>, t: seq<int>)
    requires multiset(u) <= multiset(t)
    ensures |u| <= |t|
  {
    if |u| > 0 {
      assert u[0] in multiset(u);
      var k :| 0 <= k < |t| && t[k] == u[0];
      assert t == t[..k] + [t[k]] + t[k + 1..];                   // ◀ W1
      assert u == [u[0]] + u[1..];                                // ◀ W1
      // ? assert multiset(u[1..]) <= multiset(t[..k] + t[k + 1..]);
      assert multiset(u[1..]) == multiset(u) - multiset{u[0]};    // ◀ W1
      // ? assert multiset(u[1..]) <= multiset(t[..k]) + multiset(t[k + 1..]);
      W1_SubLen(u[1..], t[..k] + t[k + 1..]);                     // ◀ W1
    }
  }

  // W2 · R5 + a general lemma at a particular argument: t[0] still occurs after two entries of t
  // are exchanged. The exchanged sequence has t's bag by itself (R5), so R1_Member applies with
  // u = t and the exchanged sequence as its second argument.
  lemma W2_Swapped(t: seq<int>, p: int, q: int)
    requires 0 <= p < |t| && 0 <= q < |t|
    ensures t[0] in t[p := t[q]][q := t[p]]
  {
    // ? assert multiset(t[p := t[q]][q := t[p]]) == multiset(t);
    R1_Member(t, t[p := t[q]][q := t[p]], 0);   // ◀ W2
  }
}
