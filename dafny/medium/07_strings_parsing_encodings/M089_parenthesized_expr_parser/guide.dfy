/* Guide for M089 (Parse what you print).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). Some probes are a
    broken alternative instead, and show the error it gives.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/07_strings_parsing_encodings/M089_parenthesized_expr_parser/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M089` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no parser, no Option).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and `match`, sequences,
slices and concatenation; a `string` is a `seq<char>`).
*/
module M089Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Tree: a binary tree with one character at each leaf.
  datatype Tree = Leaf(c: char) | Node(l: Tree, r: Tree)

  // Leaves(t): the leaf characters of t, left to right.
  function Leaves(t: Tree): string {
    match t
    case Leaf(c) => [c]
    case Node(l, r) => Leaves(l) + Leaves(r)
  }

  // Size(t): the number of leaves of t.
  function Size(t: Tree): nat {
    match t
    case Leaf(_) => 1
    case Node(l, r) => Size(l) + Size(r)
  }

  // LeavesAcc(t, acc): Leaves(t) followed by acc, built from the right with an accumulator.
  function LeavesAcc(t: Tree, acc: string): string {
    match t
    case Leaf(c) => [c] + acc
    case Node(l, r) => LeavesAcc(l, LeavesAcc(r, acc))
  }

  // Drop(t, s): s with one character dropped from the front for every leaf of t, left subtree
  // first. It reads the tree, not the characters.
  function Drop(t: Tree, s: string): string {
    if |s| == 0 then s
    else match t
      case Leaf(_) => s[1..]
      case Node(l, r) => Drop(r, Drop(l, s))
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases |s|` changes the GOAL LIST: each recursive call must make |s| smaller,
  // instead of Dafny's default measure, which accepts only a slice of the parameter s
  // (s[1..], s[..k]). [s[0]] + s[2..] is shorter than s but is not a slice of s.
  function R1_Squash(s: string): nat
    decreases |s|                 // ◀ R1
  {
    if |s| < 2 then |s| else R1_Squash([s[0]] + s[2..])
  }

  // R2 · `ensures` on a function changes the CONTEXT at every call of it, its own recursive
  // calls included: there the promise is already known, and the termination check may use it.
  // R2_Skip(s) skips one block in prefix notation ('<' is followed by two blocks; any other
  // character is a block). Its outer call is on what the inner call returned: with no promise
  // about that, Dafny cannot see it is shorter than s. The promise must hold on every path: the
  // probe, a strict promise, fails where nothing is consumed.
  function R2_Skip(s: string): string
    ensures |R2_Skip(s)| <= |s|   // ◀ R2
    // ? ensures |R2_Skip(s)| < |s|
    decreases |s|
  {
    if |s| == 0 then s
    else if s[0] == '<' then R2_Skip(R2_Skip(s[1..]))
    else s[1..]
  }

  // R3 · `match t` plus a call of the lemma on a field changes the CONTEXT: in the case
  // Node(l, r) the functions defined by match unfold one level, and the call on l adds the
  // lemma's ensures at l (an induction hypothesis: l is structurally smaller than t). With
  // {:induction false} Dafny adds no such call by itself. The Leaf case is one unfolding.
  lemma {:induction false} R3_size(t: Tree)
    ensures |Leaves(t)| == Size(t)
  {
    match t
    case Leaf(c) =>
    case Node(l, r) =>
      // ? assert |Leaves(l)| == Size(l);
      R3_size(l);                 // ◀ R3
      R3_size(r);                 // ◀ R3
  }

  // R4 · a hypothesis at another value of the extra parameter changes the CONTEXT. The lemma
  // holds for EVERY acc, so the call on l may pick any acc'. The one that helps is what the
  // definition hands to l: LeavesAcc(r, acc). The probe shows that the hypothesis at the
  // original acc says nothing about that term.
  lemma {:induction false} R4_acc(t: Tree, acc: string)
    ensures LeavesAcc(t, acc) == Leaves(t) + acc
  {
    match t
    case Leaf(c) =>
    case Node(l, r) =>
      R4_acc(r, acc);
      // ? R4_acc(l, acc); assert LeavesAcc(l, LeavesAcc(r, acc)) == Leaves(l) + LeavesAcc(r, acc);
      R4_acc(l, LeavesAcc(r, acc));   // ◀ R4
  }

  // R5 · `assert ("<" + x + y)[1..] == x + y;` changes the CONTEXT: two sequence terms written
  // differently become known equal, so a fact about R2_Skip(x + y) applies to
  // R2_Skip(("<" + x + y)[1..]). The verifier knows the lengths agree, but it compares two
  // sequences element by element only when an equation between them is asked for.
  lemma R5_regroup(x: string, y: string)
    requires R2_Skip(x + y) == y
    ensures R2_Skip(("<" + x + y)[1..]) == y
  {
    // ? assert |("<" + x + y)[1..]| == |x + y|;
    // ? assert R2_Skip(("<" + x + y)[1..]) == R2_Skip(x + y);
    assert ("<" + x + y)[1..] == x + y;   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4 + R5: Drop eats exactly the leaves of t from Leaves(t) + rest. Induction on t
  // (R3). Drop works on l first, with input Leaves(l) + Leaves(r) + rest: regroup it as
  // Leaves(l) followed by everything after Leaves(l) (R5), then use the hypothesis on l with that
  // tail as its rest (R4). The hypothesis on r, with the original rest, finishes.
  lemma {:induction false} W1_drop(t: Tree, rest: string)
    ensures Drop(t, Leaves(t) + rest) == rest
  {
    match t
    case Leaf(c) =>
    case Node(l, r) =>
      // ? assert Drop(l, Leaves(l) + (Leaves(r) + rest)) == Leaves(r) + rest;
      assert Leaves(t) + rest == Leaves(l) + (Leaves(r) + rest);   // ◀ W1
      W1_drop(l, Leaves(r) + rest);                                // ◀ W1
      W1_drop(r, rest);
  }
}
