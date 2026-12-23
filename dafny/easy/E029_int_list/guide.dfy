/* Guide for E029 (Integer list length).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E029_int_list/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E029` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a tree, not a list).
Assumed: Dafny basics (functions and methods with `ensures`, sequences `[]`, `[x]`, `s + t`, `|s|`).
*/
module E029Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A binary tree of ints. The type is RECURSIVE: a Node holds two smaller trees.
  //   Keys(t) = the keys of t read from left to right (in order), as a sequence.
  datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)

  function Keys(t: Tree): seq<int>
  {
    match t
    case Leaf => []
    case Node(l, k, r) => Keys(l) + [k] + Keys(r)
  }

  // ==== Part R ===============================================================================

  // R1 · `match t { case Leaf => … case Node(_, k, _) => … }` changes the CONTEXT. Each case
  // names one constructor; inside it the verifier knows that t was built with that constructor,
  // and the names in the pattern are t's fields: here k == t.key, and t == Node(t.left, k, t.right).
  // `_` stands for a field you do not need. The cases must cover every constructor that t can have
  // there. In a function body `match` is an expression: `match t case Leaf => e1
  // case Node(l, k, r) => e2`. The braces around the cases are optional, in a method and in a
  // function alike.
  // `t.Node?` (in the ensures) is true when t was built with Node, false when it is Leaf.
  method R1_match(t: Tree) returns (n: int)
    ensures t.Node? ==> n == t.key
  {
    n := 0;
    match t {
      case Leaf =>
        // ? assert t == Leaf;
      case Node(_, k, _) =>
        // ? assert k == t.key;
        // ? assert t == Node(t.left, k, t.right);
        n := k;                                   // ◀ R1
    }
  }

  // R2 · a recursive function on a recursive datatype changes the GOAL LIST and the CONTEXT.
  // Every recursive call adds a termination goal; a call on a FIELD of the argument (l, r inside
  // `case Node(l, _, r)`) is on a smaller value, so Dafny proves it with no `decreases` clause.
  // A call on the argument itself, or on a value built around it, is not.
  // The function's `ensures` is known at every call, its own recursive calls included: at R2_Size(l)
  // the verifier knows R2_Size(l) == |Keys(l)|. That is the induction, and nothing has to be
  // written for it. Callers know only the `ensures`, not a fact proved by induction (R2_use).
  function R2_Size(t: Tree): nat
    ensures R2_Size(t) == |Keys(t)|               // ◀ R2
  {
    match t
    case Leaf => 0
    case Node(l, _, r) =>
      // ? assert R2_Size(l) == |Keys(l)|;
      // ? assert R2_Size(t) >= 0;
      R2_Size(l) + 1 + R2_Size(r)
  }

  method R2_use(t: Tree) returns (n: nat)
    ensures n == 2 * |Keys(t)| + 1
  {
    n := R2_Size(Node(t, 0, t));
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: insert x as the new leftmost key. A function that BUILDS a datatype: it walks
  // down the left side and rebuilds each Node around the result of the recursive call (R2), with
  // the key and right subtree of the Node it took apart (R1). The ensures says what the new tree
  // represents; at the recursive call it is known for l, and the verifier does the sequence
  // arithmetic ([x] + Keys(l)) + [k] + Keys(r) == [x] + (Keys(l) + [k] + Keys(r)) itself.
  function W1_AddLeft(t: Tree, x: int): Tree
    ensures Keys(W1_AddLeft(t, x)) == [x] + Keys(t)    // ◀ W1
  {
    match t
    case Leaf => Node(Leaf, x, Leaf)
    case Node(l, k, r) =>
      // ? assert Keys(W1_AddLeft(l, x)) == [x] + Keys(l);
      Node(W1_AddLeft(l, x), k, r)
  }

  method W1_use(t: Tree) returns (u: Tree)
    ensures Keys(u) == [1, 2] + Keys(t)
  {
    u := W1_AddLeft(W1_AddLeft(t, 2), 1);
  }
}
