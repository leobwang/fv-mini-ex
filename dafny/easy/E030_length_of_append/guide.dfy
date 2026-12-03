/* Guide for E030 (Length of append).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    piece of code rather than an `assert` shows a broken alternative on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E030_length_of_append/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E030` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entry used on a function of two arguments, on objects that are not the exercise's
(binary trees, no lists).
Assumed: Dafny basics (`datatype`, functions defined by `match`, lemmas with `ensures`, a lemma
call puts its `ensures` into the context).
*/
module E030Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A binary tree: a Leaf, or a Node with a left subtree, a value and a right subtree.
  //   Size(t)      = how many Nodes t has;
  //   Mirror(t)    = t flipped left to right, at every level;
  //   Graft(t, s)  = t with the tree s hung in place of its rightmost Leaf. Like every function
  //                  here it recurses on its FIRST argument; s is carried along unchanged.
  datatype Tree = Leaf | Node(left: Tree, val: int, right: Tree)

  function Size(t: Tree): nat {
    match t
    case Leaf => 0
    case Node(l, _, r) => Size(l) + 1 + Size(r)
  }

  function Mirror(t: Tree): Tree {
    match t
    case Leaf => Leaf
    case Node(l, v, r) => Node(Mirror(r), v, Mirror(l))
  }

  function Graft(t: Tree, s: Tree): Tree {
    match t
    case Leaf => s
    case Node(l, v, r) => Node(l, v, Graft(r, s))
  }

  // ==== Part R ===============================================================================

  // R1 · structural induction: `match t` in a lemma body, and a call of the lemma on each part.
  // `match t` changes the GOAL LIST: the lemma's goal is proved once per constructor, and in
  // `case Node(l, v, r) =>` the context knows t == Node(l, v, r), with the fields named (write
  // `_` for a field you do not need). There, functions defined by `match t` unfold one level by
  // themselves. A call of the lemma on a part (l, r) changes the CONTEXT: its `ensures` at that
  // part is known, the induction hypothesis. A call on t itself is not allowed: it would not
  // terminate. `{:induction false}` stops Dafny from trying an induction of its own (the probe
  // lemma at the end shows that it would succeed here), so the calls are needed.
  lemma {:induction false} R1_mirror_twice(t: Tree)
    ensures Mirror(Mirror(t)) == t
  {
    match t
    case Leaf =>
      // ? assert Mirror(Mirror(t)) == t;
    case Node(l, v, r) =>
      // ? assert Mirror(Mirror(t)) == Node(Mirror(Mirror(l)), v, Mirror(Mirror(r)));
      // ? assert Mirror(Mirror(l)) == l;
      R1_mirror_twice(l);                            // ◀ R1
      R1_mirror_twice(r);                            // ◀ R1
      // ? R1_mirror_twice(t);
  }
  // ? lemma R1_auto(t: Tree) ensures Mirror(Mirror(t)) == t { }

  // ==== Part W ===============================================================================

  // W1 · R1 on a function of two arguments. Graft recurses on its first argument t, so the
  // induction is on t: match on t, and in the Node case call the lemma on the part of t that
  // Graft recurses into (r), with s unchanged. The left subtree l needs no call: Graft does not
  // touch it.
  lemma {:induction false} W1_size_graft(t: Tree, s: Tree)
    ensures Size(Graft(t, s)) == Size(t) + Size(s)
  {
    match t
    case Leaf =>
    case Node(_, _, r) =>
      W1_size_graft(r, s);                           // ◀ W1
  }
}
