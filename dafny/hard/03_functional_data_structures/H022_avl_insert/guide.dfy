/* Guide for H022 (AVL insert with rotations).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/03_functional_data_structures/H022_avl_insert/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H022` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no search trees, no heights, no
balance condition, no rotations that keep an order).
Assumed: Dafny basics (datatypes, `match`, recursive functions, lemmas, `requires`/`ensures`,
sets), a cached field read through a total function and a smart constructor (E085), and nested
patterns (E083).
*/
module H022Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // BT is a binary tree of ints whose every node CACHES the number of nodes below and at it.
  //   Sz(t)       = the cached count (0 for Tip), read through a total function, never t.lo.size.
  //   Vals(t)     = the set of its values (a ghost function).
  //   Counted(t)  = the cache is right at every node: size == Sz(lo) + 1 + Sz(hi), all the way down.
  //   Below(t, k) = every value of t is < k.
  datatype BT = Tip | Bin(lo: BT, val: int, hi: BT, size: nat)

  function Sz(t: BT): nat { if t.Tip? then 0 else t.size }

  ghost function Vals(t: BT): set<int>
  {
    match t
    case Tip => {}
    case Bin(a, x, b, _) => Vals(a) + {x} + Vals(b)
  }

  ghost predicate Counted(t: BT)
  {
    match t
    case Tip => true
    case Bin(a, _, b, n) => Counted(a) && Counted(b) && n == Sz(a) + 1 + Sz(b)
  }

  ghost predicate Below(t: BT, k: int)
  {
    forall y :: y in Vals(t) ==> y < k
  }

  // ==== Part R ===============================================================================

  // R1 · a smart constructor whose `requires` lists what the invariants check at ONE node changes
  // the GOAL LIST of every caller: each call is one goal, "those conditions hold for these
  // arguments", and a call that fails is reported AT THAT CALL ("function precondition could not
  // be proved"), with the failing clause as related location. Its `ensures` then tell the caller
  // everything about the new node, so a call nested inside another call needs no unfolding.
  // Join builds a node of a counted tree all of whose values are below k.
  function Join(a: BT, x: int, b: BT, k: int): BT
    requires Counted(a) && Counted(b)
    requires Below(a, k) && x < k && Below(b, k)
    ensures Counted(Join(a, x, b, k)) && Below(Join(a, x, b, k), k)
    ensures Vals(Join(a, x, b, k)) == Vals(a) + {x} + Vals(b)
    ensures Sz(Join(a, x, b, k)) == Sz(a) + 1 + Sz(b)
  {
    Bin(a, x, b, Sz(a) + 1 + Sz(b))
  }

  // R1_Two(x, y, k) = the two-node tree with y at the root and x below it. The inner call needs
  // x < y; the outer one needs the inner tree's values below k, which Join's `ensures` supply.
  function R1_Two(x: int, y: int, k: int): BT
    requires x < y                 // ◀ R1
    requires y < k
    ensures Counted(R1_Two(x, y, k)) && Below(R1_Two(x, y, k), k)
  {
    // ? assert Vals(Join(Tip, x, Tip, y)) == {x};
    Join(Join(Tip, x, Tip, y), y, Tip, k)
  }

  // R2 · the set equation of a node you opened, `assert Vals(t) == Vals(a) + {x} + Vals(b);`,
  // changes the CONTEXT. A `forall y :: y in Vals(t) ==> …` fact (here inside Below(t, k)) is used
  // only at terms `… in Vals(t)` that the proof already contains. "x < k" mentions x, not
  // `x in Vals(t)`, so the fact never fires for it. Once the equation is written down, membership
  // in a piece is membership in Vals(t), and the fact applies to the node's value and to every
  // value of its subtrees.
  lemma R2_open(t: BT, k: int)
    requires t.Bin? && Below(t, k)
    ensures t.val < k && Below(t.hi, k)
  {
    match t
    case Bin(a, x, b, _) =>
      // ? assert x in Vals(t);
      // ? assert x < k;
      assert Vals(t) == Vals(a) + {x} + Vals(b);   // ◀ R2
  }

  // R3 · restating the invariant at a deeper node, `assert Counted(m);`, changes the CONTEXT. The
  // verifier unfolds a predicate it knows only a level or two below where it learned it: from
  // Counted(t) it knows Counted(g) and Counted(m) for the child g and the grandchild m, but not
  // what Counted(m) says about m's own children. The assert is proved from the level above, and
  // then Counted(m) is unfolded too. (How deep the verifier gets by itself depends on the rest of
  // the proof: in W1 the child needs the step as well. Restate the predicate at the node just
  // above the facts you miss.)
  lemma R3_deep(t: BT)
    requires Counted(t) && t.Bin? && t.lo.Bin? && t.lo.hi.Bin?
    ensures Counted(t.lo.hi.lo) && t.lo.hi.size == Sz(t.lo.hi.lo) + 1 + Sz(t.lo.hi.hi)
  {
    match t
    case Bin(g, v, e, _) =>
      match g
      case Bin(a, x, m, _) =>
        // ? assert Counted(m);
        // ? assert Counted(m.lo);
        assert Counted(m);                         // ◀ R3
  }

  // R4 · a `match` with one case is accepted when the context rules out the other constructor.
  // Comparing cached numbers can do that: Sz(b) > Sz(a) >= 0 means Sz(b) != 0, and Sz(Tip) == 0,
  // so b is a Bin. The verifier proves the match complete by itself; no step is needed.
  // R4_RightVal(t) = the value at the root of t's right subtree, when that subtree is the bigger.
  function R4_RightVal(t: BT): int
    requires t.Bin? && Sz(t.lo) < Sz(t.hi)
  {
    match t
    case Bin(a, _, b, _) =>
      // ? assert b.Bin?;
      match b
      case Bin(_, y, _, _) => y
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: lift a grandchild to the root. t = Bin(Bin(a, x, m), v, e), where m,
  // the right child of t's left child, is the bigger of the two (so it is a Bin: R4), and
  // m = Bin(c, y, d). The result puts y at the root, Join(a, x, c) on its left and Join(d, v, e)
  // on its right: same values, five pieces regrouped. Every Join call is a goal (R1):
  //   its Below clauses need the bound of Below(t, k) on x and on every piece: the set equation of
  //   t, the node where Below is known (R2). The deeper Vals unfold by themselves (the probe);
  //   its Counted clauses need Counted(c) and Counted(d), two levels below g: restate Counted at g
  //   and at m (R3).
  function W1_Lift(t: BT, k: int): BT
    requires Counted(t) && Below(t, k)
    requires t.Bin? && t.lo.Bin? && Sz(t.lo.lo) < Sz(t.lo.hi)
    ensures Counted(W1_Lift(t, k)) && Below(W1_Lift(t, k), k)
    ensures Vals(W1_Lift(t, k)) == Vals(t)
  {
    match t
    case Bin(g, v, e, _) =>
      assert Vals(t) == Vals(g) + {v} + Vals(e);   // ◀ W1
      match g
      case Bin(a, x, m, _) =>
        assert Counted(g);                          // ◀ W1
        match m
        case Bin(c, y, d, _) =>
          // ? assert Vals(m) == Vals(c) + {y} + Vals(d);
          assert Counted(m);                        // ◀ W1
          Join(Join(a, x, c, k), y, Join(d, v, e, k), k)
  }
}
