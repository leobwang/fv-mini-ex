/* Guide for E121 (Adding a rule never removes access).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E121_landlock_rule_widens/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E121` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (boxes of numbers, no rules or paths).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes, sequences, sets, `exists`).
*/
module E121Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Pos(s) is the set of the positive numbers in s: a set comprehension with one bound variable,
  // the index i. A number y is in Pos(s) exactly when some index i of s has s[i] > 0 and s[i] == y.
  function Pos(s: seq<int>): set<int> {
    set i | 0 <= i < |s| && s[i] > 0 :: s[i]
  }

  // A Box holds a set of numbers and is open or shut. Visible(bs) is the union of the items of
  // the open boxes: a comprehension with two bound variables, the item x and the box index i,
  // like the exercise's Granted.
  datatype Box = Box(open: bool, items: set<int>)

  function Visible(bs: seq<Box>): set<int> {
    set x, i | 0 <= i < |bs| && bs[i].open && x in bs[i].items :: x
  }

  // ==== Part R ===============================================================================

  // R1 · a set comprehension `set i | R(i) :: F(i)` changes the CONTEXT: `y in S` is known to
  // mean `exists i :: R(i) && F(i) == y`, in both directions. To prove a membership the verifier
  // needs a witness index whose term is already in the proof. Here s[k] is in the requires, so
  // `s[k] in Pos(s)` is free; the same index in the longer list s + [7] is a different term, and
  // that membership is not (R2 closes the gap).
  lemma R1_member(s: seq<int>, k: int, y: int)
    requires 0 <= k < |s| && s[k] > 0
    requires y in Pos(s)
    ensures y > 0
  {
    // ? assert exists i :: 0 <= i < |s| && s[i] > 0 && s[i] == y;
    // ? assert s[k] in Pos(s);
    // ? assert s[k] in Pos(s + [7]);
  }

  // R2 · `assert (s + [v])[k] == s[k];` changes the CONTEXT. Appending keeps every old element at
  // its old index, and the verifier knows that rule, but it applies it only to a term
  // (s + [v])[k] that occurs in the proof. The assert writes that term, so k becomes a witness
  // for the membership in Pos(s + [v]).
  lemma R2_append(s: seq<int>, v: int, k: int)
    requires 0 <= k < |s| && s[k] > 0
    ensures s[k] in Pos(s + [v])
  {
    assert (s + [v])[k] == s[k];   // ◀ R2
  }

  // R3 · `var i :| P(i);` (assign such that) changes the CONTEXT. It first proves the goal
  // `exists i :: P(i)` (here it follows from y in Pos(s), R1), then gives that index a name:
  // afterwards P(i) is known and nothing else about i. With a name you can state facts at i, or
  // call a lemma at i, as the step does with R2.
  lemma R3_witness(s: seq<int>, v: int, y: int)
    requires y in Pos(s)
    ensures y in Pos(s + [v])
  {
    var i :| 0 <= i < |s| && s[i] > 0 && s[i] == y;
    // ? assert y in Pos(s + [v]);
    R2_append(s, v, i);   // ◀ R3
  }

  // R4 · `forall y | y in A ensures y in B { … }` (a forall statement) changes the GOAL. The
  // inclusion A <= B becomes one goal, `y in B`, for an arbitrary y with `y in A` known; the body
  // proves it. After the statement, `forall y :: y in A ==> y in B` is known, which is A <= B.
  // The verifier proves no set inclusion over comprehensions like these by itself.
  lemma R4_forall(s: seq<int>, v: int)
    ensures Pos(s) <= Pos(s + [v])
  {
    forall y | y in Pos(s) ensures y in Pos(s + [v]) {
      // ? assert y in Pos(s);
      R3_witness(s, v, y);   // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R3 + R2: putting a box IN FRONT of the list never hides an item. Member by member
  // (R4); name the open box that shows x (R3); in [b] + bs that box sits one place later, at
  // i + 1, so the witness term is ([b] + bs)[i + 1] (R2's assert, shifted).
  lemma W1_prepend(bs: seq<Box>, b: Box)
    ensures Visible(bs) <= Visible([b] + bs)
  {
    forall x | x in Visible(bs) ensures x in Visible([b] + bs) {
      var i :| 0 <= i < |bs| && bs[i].open && x in bs[i].items;
      // ? assert ([b] + bs)[i] == bs[i];
      assert ([b] + bs)[i + 1] == bs[i];   // ◀ W1
    }
  }
}
