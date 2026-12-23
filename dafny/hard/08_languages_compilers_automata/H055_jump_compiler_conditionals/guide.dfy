/* Guide for H055 (Compiling conditionals with jumps).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/08_languages_compilers_automata/H055_jump_compiler_conditionals/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H055` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a one-register machine, no
stack; a conditional skip with no else part).
Assumed: Dafny basics (datatypes, recursive functions, lemmas, `requires`/`ensures`, sequences),
and structural induction with a lemma call per subterm (H054).
*/
module H055Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A tape of commands for a machine with one integer register r. Inc(k) adds k to r; Hop(off)
  // skips the next off commands; HopIfPos(off) skips them only when r > 0.
  datatype Cmd = Inc(k: int) | Hop(off: nat) | HopIfPos(off: nat)

  // Go(p, i, r): run the tape p from position i with register r; stop once i is past the end.
  // A hop at position i goes to i + 1 + off. The measure |p| - i shrinks at every command.
  function Go(p: seq<Cmd>, i: nat, r: int): int
    decreases |p| - i
  {
    if i >= |p| then r
    else
      match p[i]
      case Inc(k) => Go(p, i + 1, r + k)
      case Hop(off) => Go(p, i + 1 + off, r)
      case HopIfPos(off) => Go(p, if r > 0 then i + 1 + off else i + 1, r)
  }

  // Inside(p, i, c): the block c sits inside the tape p, starting at position i.
  ghost predicate Inside(p: seq<Cmd>, i: nat, c: seq<Cmd>)
  {
    i + |c| <= |p| && forall j :: 0 <= j < |c| ==> p[i + j] == c[j]
  }

  // A binary tree with an int key at every node; Total(t) is the sum of the keys, and Emit(t) is
  // a block of Inc commands, one per key, in order (left subtree, the node, right subtree).
  datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)

  function Total(t: Tree): int
  {
    match t
    case Leaf => 0
    case Node(l, k, rt) => Total(l) + k + Total(rt)
  }

  function Emit(t: Tree): seq<Cmd>
  {
    match t
    case Leaf => []
    case Node(l, k, rt) => Emit(l) + [Inc(k)] + Emit(rt)
  }

  // ==== Part R ===============================================================================

  // R1 · reading one command out of Inside. Inside's `forall j` is used only where its TRIGGER
  // occurs: Dafny picks the block's element `c[j]` (never `p[i + j]`: a term with arithmetic on
  // the bound variable is not a trigger). So the assert must name the block's element, `[x][0]`
  // or `[x, y][1]`: the forall then gives p[i + 0] == [x][0], and the verifier evaluates [x][0]
  // to x. Naming only `p[i + 0]` or `p[i + 1]` gives nothing (the probes). The assert changes the
  // CONTEXT.
  lemma R1_second(p: seq<Cmd>, i: nat, x: Cmd, y: Cmd)
    requires Inside(p, i, [x, y])
    ensures i + 1 < |p| && p[i + 1] == y
  {
    // ? assert p[i + 1] == y;
    assert p[i + 1] == [x, y][1];        // ◀ R1
  }

  lemma R1_first(p: seq<Cmd>, i: nat, x: Cmd)
    requires Inside(p, i, [x])
    ensures i < |p| && p[i] == x
  {
    // ? assert p[i + 0] == x;
    assert p[i] == [x][0];               // ◀ R1
  }

  // R2 · splitting Inside over a concatenation. Each half is a `forall`, so it is proved for
  // every index. The front: `(c1 + c2)[j] == c1[j]` for the indices of c1, stated for all of
  // them at once with an `assert forall`. The back: a forall STATEMENT, which proves its
  // `ensures` for every j by the body, here one index fact at position |c1| + j. That fact names
  // `(c1 + c2)[|c1| + j]`, the element of the bigger block, which is what triggers Inside's
  // forall (R1). Both change the CONTEXT; the back one is the only way to get a forall whose
  // proof needs a step per index.
  lemma R2_front(p: seq<Cmd>, i: nat, c1: seq<Cmd>, c2: seq<Cmd>)
    requires Inside(p, i, c1 + c2)
    ensures Inside(p, i, c1)
  {
    // ? assert |c1| > 0 ==> (c1 + c2)[0] == c1[0];
    assert forall j :: 0 <= j < |c1| ==> (c1 + c2)[j] == c1[j];   // ◀ R2
  }

  lemma R2_back(p: seq<Cmd>, i: nat, c1: seq<Cmd>, c2: seq<Cmd>)
    requires Inside(p, i, c1 + c2)
    ensures Inside(p, i + |c1|, c2)
  {
    forall j | 0 <= j < |c2|
      ensures p[i + |c1| + j] == c2[j]
    {
      assert (c1 + c2)[|c1| + j] == c2[j];               // ◀ R2
    }
  }

  // R3 · a function on a program counter. Where the commands are known, Go(p, i, r) unfolds by
  // itself, one command at a time, and a hop lands at i + 1 + off (the probes: two levels here).
  // Where the command comes only through Inside, it is not known (the probe in R3_inside): R1
  // must supply it first. The call changes the CONTEXT, and the unfolding follows.
  lemma R3_unfold(p: seq<Cmd>, i: nat, r: int, k: int, off: nat)
    requires i + 1 < |p| && p[i] == Inc(k) && p[i + 1] == HopIfPos(off)
  {
    // ? assert Go(p, i, r) == Go(p, i + 1, r + k);
    // ? assert r + k > 0 ==> Go(p, i, r) == Go(p, i + 2 + off, r + k);
  }

  lemma R3_inside(p: seq<Cmd>, i: nat, r: int, k: int)
    requires Inside(p, i, [Inc(k)])
    ensures Go(p, i, r) == Go(p, i + 1, r + k)
  {
    // ? assert p[i] == Inc(k);
    R1_first(p, i, Inc(k));              // ◀ R3
  }

  // R4 · a sequence as an argument. Merge replaces the top two of a list by their product. The
  // ensures compares g at two lists (g is any function of a list): the verifier proves it only
  // if it knows the two ARGUMENTS are equal, and it does not compare two sequences element by
  // element unless asked. Asking about the part that matters, the list minus its top two, changes
  // the CONTEXT; the rest follows.
  function Merge(s: seq<int>): seq<int>
    requires |s| >= 2
  {
    s[..|s| - 2] + [s[|s| - 2] * s[|s| - 1]]
  }

  lemma R4_drop(s: seq<int>, x: int, y: int, g: seq<int> -> int)
    ensures g(Merge(s + [x] + [y])) == g(s + [x * y])
  {
    var u := s + [x] + [y];
    // ? assert u[|u| - 2] == x;
    assert u[..|u| - 2] == s;            // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 and induction: a block in context. Go(Emit(t), 0, r) == r + Total(t)
  // cannot be proved by induction as stated: the block of a subtree runs in the middle of the
  // tape, at another position and with another register. Prove it for Emit(t) sitting ANYWHERE
  // in ANY tape: Node case: split the block (R2, twice, peeling from the right), read the middle
  // command (R1), and use the hypothesis for the left subtree at (i, r) and for the right one
  // after the middle command, with the register the left part leaves.
  lemma {:induction false} W1_emit(t: Tree, p: seq<Cmd>, i: nat, r: int)
    requires Inside(p, i, Emit(t))
    ensures Go(p, i, r) == Go(p, i + |Emit(t)|, r + Total(t))
  {
    match t
    case Leaf =>
    case Node(l, k, rt) =>
      R2_front(p, i, Emit(l) + [Inc(k)], Emit(rt));            // ◀ W1
      R2_back(p, i, Emit(l) + [Inc(k)], Emit(rt));             // ◀ W1
      R2_front(p, i, Emit(l), [Inc(k)]);                       // ◀ W1
      R2_back(p, i, Emit(l), [Inc(k)]);                        // ◀ W1
      R1_first(p, i + |Emit(l)|, Inc(k));                      // ◀ W1
      W1_emit(l, p, i, r);                                     // ◀ W1
      W1_emit(rt, p, i + |Emit(l)| + 1, r + Total(l) + k);     // ◀ W1
  }

  // The particular case: the block is the whole tape, at position 0.
  lemma W1_alone(t: Tree, r: int)
    ensures Go(Emit(t), 0, r) == r + Total(t)
  {
    W1_emit(t, Emit(t), 0, r);                                 // ◀ W1
  }

  // W2 · W1 behind a conditional hop. The block HopIfPos(|Emit(t)|) · Emit(t) skips the tree's
  // commands when r > 0 and runs them otherwise; both paths end just after the block. Split it
  // (R2), read the hop (R1), and use W1 on the path that runs the tree's block.
  lemma W2_guard(t: Tree, p: seq<Cmd>, i: nat, r: int)
    requires Inside(p, i, [HopIfPos(|Emit(t)|)] + Emit(t))
    ensures Go(p, i, r) == Go(p, i + 1 + |Emit(t)|, if r > 0 then r else r + Total(t))
  {
    R2_front(p, i, [HopIfPos(|Emit(t)|)], Emit(t));            // ◀ W2
    R2_back(p, i, [HopIfPos(|Emit(t)|)], Emit(t));             // ◀ W2
    R1_first(p, i, HopIfPos(|Emit(t)|));                       // ◀ W2
    if r <= 0 {
      W1_emit(t, p, i + 1, r);                                 // ◀ W2
    }
  }
}
