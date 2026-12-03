/* Guide for E082 (Linear-time in-order flatten).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole lemma asks whether that lemma verifies as written.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E082_inorder_with_accumulator/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E082` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (lists).
Part W: the entries used on a tree, with a number as the accumulator (no keys, no in-order list).
Assumed: Dafny basics (`datatype`, functions defined by `match`, lemmas with `ensures`, a lemma
call puts its `ensures` into the context) and structural induction (`match` in a lemma, a call
of the lemma on each part, `{:induction false}`).
*/
module E082Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A cons list of ints: Nil, or Cons(head, tail).
  //   Rev(l)          = the elements of l in reverse order, as a seq. The spec: a ghost function
  //                     that appends at the END, Rev(t) + [h], which copies the whole list.
  //   RevAcc(l, acc)  = the same with an accumulator: each head goes in FRONT of acc, the
  //                     reversed part built so far. FastRev(l) starts it with acc = [].
  datatype List = Nil | Cons(head: int, tail: List)

  ghost function Rev(l: List): seq<int> {
    match l
    case Nil => []
    case Cons(h, t) => Rev(t) + [h]
  }

  function RevAcc(l: List, acc: seq<int>): seq<int> {
    match l
    case Nil => acc
    case Cons(h, t) => RevAcc(t, [h] + acc)
  }

  function FastRev(l: List): seq<int> {
    RevAcc(l, [])
  }

  // ==== Part R ===============================================================================

  // R1 · generalizing the accumulator changes the GOAL: instead of FastRev(l) == Rev(l) (the
  // accumulator fixed at []), prove what RevAcc(l, acc) is for EVERY acc. The recursion changes
  // the accumulator on the way down (RevAcc(Cons(h, t), acc) calls RevAcc(t, [h] + acc)), so the
  // induction hypothesis must hold at that new accumulator, and only a lemma quantified over acc
  // has one there. The step is the call at the accumulator the function passes down. The
  // R1_direct probes are the statement with acc fixed at []: their induction gets stuck, even
  // Dafny's automatic one. The R1_auto probe is the general statement with an empty body:
  // automatic induction proves it.
  lemma {:induction false} R1_rev_acc(l: List, acc: seq<int>)
    ensures RevAcc(l, acc) == Rev(l) + acc
  {
    match l
    case Nil =>
    case Cons(h, t) =>
      // ? assert RevAcc(l, acc) == RevAcc(t, [h] + acc);
      // ? assert RevAcc(t, [h] + acc) == Rev(t) + ([h] + acc);
      R1_rev_acc(t, [h] + acc);                      // ◀ R1
  }
  // ? lemma {:induction false} R1_direct(l: List) ensures FastRev(l) == Rev(l) { match l case Nil => case Cons(_, t) => R1_direct(t); }
  // ? lemma R1_direct_auto(l: List) ensures FastRev(l) == Rev(l) { }
  // ? lemma R1_auto(l: List, acc: seq<int>) ensures RevAcc(l, acc) == Rev(l) + acc { }

  // R2 · calling the general lemma at the starting accumulator changes the CONTEXT: its ensures
  // at acc = [] becomes known, RevAcc(l, []) == Rev(l) + []. FastRev(l) unfolds to RevAcc(l, [])
  // by itself, and `s + [] == s` is known for every sequence, so that is the goal. No induction
  // is needed here: the induction lives in the general lemma.
  lemma R2_fast_rev(l: List)
    ensures FastRev(l) == Rev(l)
  {
    // ? assert FastRev(l) == RevAcc(l, []);
    R1_rev_acc(l, []);                               // ◀ R2
    // ? assert Rev(l) + [] == Rev(l);
  }

  // ==== Part W ===============================================================================

  // A binary tree: a Leaf, or a Node with a left subtree, a value and a right subtree.
  //   Size(t)        = how many Nodes t has (the spec, a ghost function);
  //   SizeAcc(t, n)  = the same count added to n, with n as the accumulator: the right subtree
  //                    is counted into n first, then the node, then the left subtree.
  datatype Tree = Leaf | Node(left: Tree, val: int, right: Tree)

  ghost function Size(t: Tree): nat {
    match t
    case Leaf => 0
    case Node(l, _, r) => Size(l) + 1 + Size(r)
  }

  function SizeAcc(t: Tree, n: int): int {
    match t
    case Leaf => n
    case Node(l, _, r) => SizeAcc(l, 1 + SizeAcc(r, n))
  }

  // W1 · R1 on a tree: the general statement for every n, by induction on t. SizeAcc recurses
  // twice, so there are two calls, each at the accumulator SizeAcc passes to that subtree: n for
  // r, and 1 + SizeAcc(r, n) for l. Instantiating it at n = 0 is R2.
  lemma {:induction false} W1_size_acc(t: Tree, n: int)
    ensures SizeAcc(t, n) == Size(t) + n
  {
    match t
    case Leaf =>
    case Node(l, _, r) =>
      // ? assert SizeAcc(t, n) == SizeAcc(l, 1 + SizeAcc(r, n));
      W1_size_acc(r, n);                             // ◀ W1
      W1_size_acc(l, 1 + SizeAcc(r, n));             // ◀ W1
  }
}
