/* Guide for H021 (Treap: delete by join, and unique representation).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/03_functional_data_structures/H021_treap_unique_representation/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H021` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no trees, no priorities, no
rotations: a sorted list instead of a treap).
Assumed: Dafny basics (datatypes, functions defined by `match`, lemmas with `requires` and
`ensures`, sets), structural induction with `{:induction false}` (E030), guarded induction calls
(E084), a rotation by a nested pattern (E083), and a lemma call adding its `ensures` at its
arguments.
*/
module H021Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A list of ints, for every entry.
  //   LVals(xs) = the set of xs's elements;
  //   Chain(xs) = each element is < the next one (a LOCAL order: only neighbours are compared).
  // A list with Chain is strictly increasing, so its elements are distinct, and it is the only
  // such list with its set of elements: the list analogue of a treap's unique representation.
  datatype IList = Nil | Cons(hd: int, tl: IList)

  ghost function LVals(xs: IList): set<int> {
    match xs
    case Nil => {}
    case Cons(h, t) => {h} + LVals(t)
  }

  ghost predicate Chain(xs: IList) {
    match xs
    case Nil => true
    case Cons(h, t) => (t.Cons? ==> h < t.hd) && Chain(t)
  }

  // Put(xs, x) = xs with x added in its place. Its proof needs nothing: the head of the
  // recursive result is x or t.hd, which unfolding the body shows.
  function Put(xs: IList, x: int): IList
    requires Chain(xs) && x !in LVals(xs)
    ensures Chain(Put(xs, x)) && LVals(Put(xs, x)) == LVals(xs) + {x}
  {
    match xs
    case Nil => Cons(x, Nil)
    case Cons(h, t) => if x < h then Cons(x, xs) else Cons(h, Put(t, x))
  }

  // ==== Part R ===============================================================================

  // R1 · a `forall` ensures from a LOCAL order, by induction. Chain compares only neighbours;
  // the lemma turns that into a fact about EVERY later element. The call on xs.tl changes the
  // CONTEXT: its ensures (xs.tl.hd is below all of xs.tl.tl) is known, and with the local
  // step xs.hd < xs.tl.hd the verifier proves the forall for xs. The call's requires `xs.tl.Cons?`
  // is supplied by the guard; a call outside the guard fails it. Without `{:induction false}`
  // Dafny proves this lemma by an induction of its own (the last probe).
  lemma {:induction false} R1_head_below(xs: IList)
    requires Chain(xs) && xs.Cons?
    ensures forall y :: y in LVals(xs.tl) ==> xs.hd < y
  {
    // ? R1_head_below(xs.tl);
    if xs.tl.Cons? {
      R1_head_below(xs.tl);                          // ◀ R1
      // ? assert forall y :: y in LVals(xs.tl.tl) ==> xs.tl.hd < y;
    }
  }
  // ? lemma R1_auto(xs: IList) requires Chain(xs) && xs.Cons? ensures forall y :: y in LVals(xs.tl) ==> xs.hd < y { }

  // R2 · a lemma call inside a function body, `L(x); e`, changes the CONTEXT while `e` and the
  // function's own ensures are checked: L's ensures at x is known there. R2_del removes x. When
  // the head is x the result is the tail, and "x is not in the tail" needs every element of the
  // tail, which the local order does not give: R1's lemma does.
  function R2_del(xs: IList, x: int): IList
    requires Chain(xs)
    ensures Chain(R2_del(xs, x)) && LVals(R2_del(xs, x)) == LVals(xs) - {x}
  {
    match xs
    case Nil => Nil
    case Cons(h, t) =>
      // ? assert h !in LVals(t);
      R1_head_below(xs);                             // ◀ R2
      if h == x then t else Cons(h, R2_del(t, x))
  }

  // R3 · a function of two lists by `match (xs, ys)`: the scrutinee is a pair, and each case is
  // a pattern for both (`_` matches anything). The cases are tried in order, so after
  // `(Nil, _)` and `(_, Nil)` the last case has two Cons. Termination needs no clause: Dafny's
  // default measure is the pair (xs, ys) in order, and each call makes xs smaller, or keeps xs
  // and makes ys smaller. A call that swaps the two (the probe) is not smaller in that order.
  // The functions unfold by themselves on concrete lists (the lemma's probe).
  function R3_merge(xs: IList, ys: IList): IList
  {
    match (xs, ys)
    case (Nil, _) => ys
    case (_, Nil) => xs
    case (Cons(a, s), Cons(b, t)) =>
      if a < b then Cons(a, R3_merge(s, ys)) else Cons(b, R3_merge(xs, t))
  }
  // ? function R3_swap(xs: IList, ys: IList): IList { if xs.Cons? then R3_swap(ys, xs.tl) else ys }

  lemma R3_run()
  {
    // ? assert R3_merge(Cons(1, Cons(4, Nil)), Cons(2, Nil)) == Cons(1, Cons(2, Cons(4, Nil)));
  }

  // R4 · pairs and sets of pairs. `(a, b)` is a pair; `.0` and `.1` are its components, and two
  // pairs are equal when both components are. `set q | q in s && C(q)` is the set of the pairs
  // of s that satisfy C. The verifier decides membership in these sets element by element, so
  // set equalities like the ones below need no step (the probes), except where they are false.
  lemma R4_pairs(s: set<(int, int)>, a: int, b: int)
    requires forall q :: q in s ==> q.0 != a
  {
    // ? assert (a, b).0 == a && (a, b).1 == b;
    // ? assert (a, b) !in s;
    // ? assert (set q | q in s + {(a, b)} && q.0 != a) == s;
    // ? assert (set q | q in s && q.1 != b) == s;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + induction: equal sets give equal lists. Two Chain lists with the same elements
  // are the same list. If xs is a Cons, so is ys (it holds xs.hd). R1's lemma on BOTH lists
  // says each head is below every other element of the common set, so the heads are equal,
  // and then the tails have the same elements (the set minus the head). The call on the tails
  // is the induction hypothesis. Its requires `LVals(xs.tl) == LVals(ys.tl)` needs both R1
  // calls. Without `{:induction false}`, Dafny's automatic induction supplies the call on the
  // tails (the last probe), but never the two R1 calls.
  lemma {:induction false} W1_unique(xs: IList, ys: IList)
    requires Chain(xs) && Chain(ys) && LVals(xs) == LVals(ys)
    ensures xs == ys
  {
    if xs.Cons? {
      // ? assert ys.Cons?;
      R1_head_below(xs);                             // ◀ W1
      R1_head_below(ys);                             // ◀ W1
      // ? assert xs.hd == ys.hd;
      // ? assert LVals(xs.tl) == LVals(ys.tl);
      W1_unique(xs.tl, ys.tl);                       // ◀ W1
    }
  }
  // ? lemma W1_auto(xs: IList, ys: IList) requires Chain(xs) && Chain(ys) && LVals(xs) == LVals(ys) ensures xs == ys { if xs.Cons? { R1_head_below(xs); R1_head_below(ys); } }

  // W2 · W1 as a tool: to prove that two lists are EQUAL, prove that both are Chain lists with
  // the same set, and call W1. Here: removing x after putting it in gives the list back. The
  // ensures of Put and R2_del give Chain and the sets of both sides, and the set algebra is
  // automatic (the first probe), so W1's requires hold with no step. Without
  // `{:induction false}`, Dafny proves this lemma by an induction of its own (the last probe).
  lemma {:induction false} W2_undo(xs: IList, x: int)
    requires Chain(xs) && x !in LVals(xs)
    ensures R2_del(Put(xs, x), x) == xs
  {
    // ? assert LVals(R2_del(Put(xs, x), x)) == LVals(xs);
    W1_unique(R2_del(Put(xs, x), x), xs);           // ◀ W2
  }
  // ? lemma W2_auto(xs: IList, x: int) requires Chain(xs) && x !in LVals(xs) ensures R2_del(Put(xs, x), x) == xs { }
}
