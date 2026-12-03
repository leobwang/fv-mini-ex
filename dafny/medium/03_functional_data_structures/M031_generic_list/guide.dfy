/* Guide for M031 (Generic list append).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/03_functional_data_structures/M031_generic_list/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M031` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (binary trees, no lists).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and `match`).
*/
module M031Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A generic binary tree: T is the type of the values stored in the nodes.
  datatype Tree<T> = Leaf | Node(left: Tree<T>, val: T, right: Tree<T>)

  // Size(t) = the number of nodes of t.
  function Size<T>(t: Tree<T>): nat {
    match t
    case Leaf => 0
    case Node(l, _, r) => Size(l) + 1 + Size(r)
  }

  // Mirror(t) = t with left and right swapped at every node.
  function Mirror<T>(t: Tree<T>): Tree<T> {
    match t
    case Leaf => Leaf
    case Node(l, v, r) => Node(Mirror(r), v, Mirror(l))
  }

  // Graft(t, s) = t with s hung at its leftmost leaf. It recurses on its FIRST argument only;
  // s rides along unchanged.
  function Graft<T>(t: Tree<T>, s: Tree<T>): Tree<T> {
    match t
    case Leaf => s
    case Node(l, v, r) => Node(Graft(l, s), v, r)
  }

  // ==== Part R ===============================================================================

  // R1 · `function F<T, U>(f: T -> U, t: Tree<T>): Tree<U> ensures … { match t … }` changes the
  // GOAL LIST. F has two type parameters and a function parameter f; `f(v)` applies f to v. The
  // body is checked against each `ensures`, and in that check the ensures already holds for the
  // recursive calls (smaller arguments), so a function's ensures is proved by induction for free.
  // Callers then know the ensures. Without the line, a caller cannot get Size(F(f, t)) == Size(t)
  // for an arbitrary t: that needs induction. Type arguments are inferred at each call
  // (here T = U = int), and a lambda `x => x + 1` can be passed for f.
  function R1_TMap<T, U>(f: T -> U, t: Tree<T>): Tree<U>
    ensures Size(R1_TMap(f, t)) == Size(t)   // ◀ R1
  {
    match t
    case Leaf => Leaf
    case Node(l, v, r) => Node(R1_TMap(f, l), f(v), R1_TMap(f, r))
  }

  method R1_use(t: Tree<int>)
    ensures Size(R1_TMap(x => x + 1, t)) == Size(t)
  {
    // ? assert R1_TMap(x => x + 1, Node(Leaf, 1, Leaf)) == Node(Leaf, 2, Leaf);
    // ? assert R1_TMap(x => x + 1, t).Node? == t.Node?;
  }

  // R2 · a lemma that matches on t and calls itself on the subtrees changes the CONTEXT: in the
  // case `Node(l, v, r)` the verifier knows t == Node(l, v, r), and the call `R2_size(l);` puts the
  // lemma's ensures at l into the context (the induction hypothesis). The verifier checks that l
  // is smaller than t, so the recursion is a proof by structural induction. `{:induction false}`
  // turns off Dafny's automatic induction, which would otherwise supply these calls by itself.
  lemma {:induction false} R2_size<T>(t: Tree<T>)
    ensures Size(Mirror(t)) == Size(t)
  {
    match t
    case Leaf =>
    case Node(l, v, r) =>
      // ? assert Mirror(t) == Node(Mirror(r), v, Mirror(l));
      // ? assert Size(Mirror(l)) == Size(l);
      R2_size(l);   // ◀ R2
      R2_size(r);   // ◀ R2
  }

  // ==== Part W ===============================================================================

  // W1 · R2 on a function of two trees: induct on the argument the function recurses on. Graft
  // matches on t, so the lemma matches on t, and s is passed along unchanged in the call.
  lemma {:induction false} W1_graft<T>(t: Tree<T>, s: Tree<T>)
    ensures Size(Graft(t, s)) == Size(t) + Size(s)
  {
    match t
    case Leaf =>
    case Node(l, v, r) =>
      // ? assert Graft(t, s) == Node(Graft(l, s), v, r);
      W1_graft(l, s);   // ◀ W1
  }

  // W2 · R1 + R2: mapping commutes with mirroring. The function argument f rides along in each
  // recursive call, like s in W1; both subtrees need their induction hypothesis.
  lemma {:induction false} W2_map_mirror<T, U>(f: T -> U, t: Tree<T>)
    ensures R1_TMap(f, Mirror(t)) == Mirror(R1_TMap(f, t))
  {
    match t
    case Leaf =>
    case Node(l, v, r) =>
      W2_map_mirror(f, l);   // ◀ W2
      W2_map_mirror(f, r);   // ◀ W2
  }
}
