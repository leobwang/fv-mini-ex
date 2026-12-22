/* Guide for H117 (Tree-PLRU protects the last h accesses).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe can also be
    a piece of a declaration (an attribute): uncommenting it changes the lemma.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/17_memory_hierarchy/H117_tree_plru_height_h/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H117` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (shapes that grow).
Assumed: Dafny basics (datatypes and `match`, recursive functions, lemmas, `requires`/`ensures`,
sequences and slices), M020's slice step and M199's witness assert.
*/
module H117Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Shape: a binary shape, Dot or Fork(x, y). Size counts its Dots; Swap mirrors it.
  // Reach(s, p): how many steps a walk along p (false: x, true: y) takes before it meets a Dot
  // or p runs out.
  // Grow(s, p): walk along p; the Dot where the walk ends becomes Fork(Dot, Dot). GrowAll folds
  // Grow over a list of paths, peeling the LAST path, like the problem's fold.
  // Tick(c, k) is the larger of c and k, and Play(c, ks) folds Tick over ks, peeling the last
  // element: a running maximum that starts at c. Pick(xs) picks the positive elements of xs, in
  // order, also peeling the last element: a filter.
  datatype Shape = Dot | Fork(x: Shape, y: Shape)

  function Size(s: Shape): nat
  {
    match s
    case Dot => 1
    case Fork(x, y) => Size(x) + Size(y)
  }

  function Swap(s: Shape): Shape
  {
    match s
    case Dot => Dot
    case Fork(x, y) => Fork(Swap(y), Swap(x))
  }

  function Reach(s: Shape, p: seq<bool>): nat
  {
    match s
    case Dot => 0
    case Fork(x, y) => if |p| == 0 then 0 else 1 + Reach(if !p[0] then x else y, p[1..])
  }

  function Grow(s: Shape, p: seq<bool>): Shape
  {
    match s
    case Dot => Fork(Dot, Dot)
    case Fork(x, y) =>
      if |p| == 0 then s
      else if !p[0] then Fork(Grow(x, p[1..]), y)
      else Fork(x, Grow(y, p[1..]))
  }

  function GrowAll(s: Shape, ps: seq<seq<bool>>): Shape
    decreases |ps|
  {
    if |ps| == 0 then s else Grow(GrowAll(s, ps[..|ps| - 1]), ps[|ps| - 1])
  }

  function Tick(c: int, k: int): int { if k > c then k else c }

  function Play(c: int, ks: seq<int>): int
    decreases |ks|
  {
    if |ks| == 0 then c else Tick(Play(c, ks[..|ks| - 1]), ks[|ks| - 1])
  }

  function Pick(xs: seq<int>): seq<int>
    decreases |xs|
  {
    if |xs| == 0 then []
    else Pick(xs[..|xs| - 1]) + (if xs[|xs| - 1] > 0 then [xs[|xs| - 1]] else [])
  }

  // ==== Part R ===============================================================================

  // R1 · automatic induction changes the CONTEXT. A lemma with no attribute, about a recursive
  // function on a datatype, gets an induction from Dafny itself: the lemma's own ensures is
  // assumed for the parts of s (here x and y), so the empty body verifies. Uncomment the probe
  // in the header: {:induction false} turns that off, and the empty body fails.
  lemma
    // ? {:induction false}
    R1_auto(s: Shape)
    ensures Size(Swap(s)) == Size(s)
  {
  }

  // R2 · `{:induction false}` plus a call `L(c, ks[..|ks| - 1])` changes the CONTEXT. With the
  // automatic induction off, the only induction hypothesis is the one you call: the lemma at
  // the prefix, the argument that the fold Play recurses on. Play(c, ks) unfolds one step by
  // itself (the probe); the call then supplies the fact about Play(c, ks[..|ks| - 1]).
  // `decreases |ks|` says what shrinks.
  lemma {:induction false} R2_prefix(c: int, ks: seq<int>)
    ensures Play(c, ks) >= c
    decreases |ks|
  {
    if |ks| > 0 {
      // ? assert Play(c, ks) == Tick(Play(c, ks[..|ks| - 1]), ks[|ks| - 1]);
      R2_prefix(c, ks[..|ks| - 1]);                                // ◀ R2
    }
  }

  // R3 · `assert F(s) == F(s[..|s| - 1]);` changes the CONTEXT. When the last element adds
  // nothing to a filter, Pick(xs) unfolds to Pick(xs[..|xs| - 1]) + [] (the probe). That is a
  // different term to the verifier, so a function applied to it (here Play) is not rewritten.
  // The assert compares the two sequences element by element (extensionality); afterwards any
  // function of one is the same function of the other.
  lemma R3_skip(xs: seq<int>)
    requires |xs| > 0 && xs[|xs| - 1] <= 0
    ensures Play(0, Pick(xs)) == Play(0, Pick(xs[..|xs| - 1]))
  {
    // ? assert Pick(xs) == Pick(xs[..|xs| - 1]) + [];
    assert Pick(xs) == Pick(xs[..|xs| - 1]);                         // ◀ R3
  }

  // R4 · a call on a chosen part, `var c := if … then s.x else s.y; L(c, p[1..]);`, changes the
  // CONTEXT: the hypothesis for whichever child the walk enters, written once for both cases.
  // The lemma is stated for every p, so the call may pass a different list (here p[1..]).
  // Naming c also makes Reach's unfolding mention the same term (the probe). The call
  // terminates because c is a part of s.
  lemma {:induction false} R4_child(s: Shape, p: seq<bool>)
    ensures Reach(s, p) <= |p|
  {
    if s.Fork? && |p| > 0 {
      var c := if !p[0] then s.x else s.y;
      // ? assert Reach(s, p) == 1 + Reach(c, p[1..]);
      R4_child(c, p[1..]);                                         // ◀ R4
    }
  }

  // R5 · stepping stones change the CONTEXT. On a list held in a variable, a recursive function
  // such as Play unfolds only about two levels by itself, not to the end of a 4-element list
  // (not even when the list is written out: the first probe). Each stepping stone puts in a
  // term to unfold from: one prefix fact per level (s[..k + 1][..k] == s[..k], M020's step),
  // and the value after the first element. Each one is needed.
  lemma R5_steps()
  {
    // ? assert Play(0, [3, 1, 4, 2]) == 4;
    var ks := [3, 1, 4, 2];
    assert ks[..3][..2] == ks[..2];                                // ◀ R5
    assert ks[..2][..1] == ks[..1];                                // ◀ R5
    assert Play(0, ks[..1]) == 3;                                  // ◀ R5
    assert Play(0, ks) == 4;
  }

  // ==== Part W ===============================================================================

  // GrowSize: one Grow never shrinks a shape. No attribute: R1 proves it by itself.
  lemma GrowSize(s: Shape, p: seq<bool>)
    ensures Size(Grow(s, p)) >= Size(s)
  {
  }

  // W1 · R1 + R2: a fold keeps a property. The hypothesis at the prefix (R2) speaks about
  // GrowAll(s, ps[..|ps| - 1]); one more Grow is the last path, and the one-step lemma (R1),
  // called at that shape and that path, finishes. Two calls, in that order.
  lemma {:induction false} W1_grow(s: Shape, ps: seq<seq<bool>>)
    ensures Size(GrowAll(s, ps)) >= Size(s)
    decreases |ps|
  {
    if |ps| > 0 {
      W1_grow(s, ps[..|ps| - 1]);                                  // ◀ W1
      GrowSize(GrowAll(s, ps[..|ps| - 1]), ps[|ps| - 1]);          // ◀ W1
    }
  }
}
