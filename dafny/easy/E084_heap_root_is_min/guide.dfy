/* Guide for E084 (Local heap order gives a global minimum).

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
  - From a terminal: `tools/check-file dafny/easy/E084_heap_root_is_min/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E084` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined with a local order, on objects that are not the exercise's (a list,
no trees).
Assumed: Dafny basics (`datatype`, functions defined by `match`, lemmas with `requires` and
`ensures`), and structural induction with `{:induction false}` (E030).
*/
module E084Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A binary tree of ints: a Tip, or a Bin with a lower subtree, a value and a higher subtree.
  //   Vals(t)        = the multiset of t's values (a value that occurs twice counts twice);
  //   AllBelow(t, b) = every value in t is < b, checked at every Bin.
  datatype BT = Tip | Bin(lo: BT, val: int, hi: BT)

  ghost function Vals(t: BT): multiset<int> {
    match t
    case Tip => multiset{}
    case Bin(a, v, c) => multiset{v} + Vals(a) + Vals(c)
  }

  ghost predicate AllBelow(t: BT, b: int) {
    match t
    case Tip => true
    case Bin(a, v, c) => v < b && AllBelow(a, b) && AllBelow(c, b)
  }

  // A list of ints, for W1.
  //   LVals(xs) = the multiset of xs's elements;
  //   Chain(xs) = each element is <= the next one (a LOCAL order: only neighbours are compared).
  datatype IList = Nil | Cons(hd: int, tl: IList)

  ghost function LVals(xs: IList): multiset<int> {
    match xs
    case Nil => multiset{}
    case Cons(h, t) => multiset{h} + LVals(t)
  }

  ghost predicate Chain(xs: IList) {
    match xs
    case Nil => true
    case Cons(h, t) => (t.Cons? ==> h <= t.hd) && Chain(t)
  }

  // ==== Part R ===============================================================================

  // R1 · multiset membership changes the CONTEXT. `x in A + B` is known to mean `x in A || x in B`,
  // `x in multiset{v}` to mean `x == v`, and `x in multiset{}` is false, all with no step. With a
  // function such as Vals that builds a multiset by `match`, membership in Vals(Bin(a, v, c))
  // unfolds to "x == v, or x in Vals(a), or x in Vals(c)". So `x in Vals(t)` with t == Tip is
  // false: a requires `x in Vals(t)` rules out the Tip case, and it makes t a Bin.
  lemma R1_members(a: BT, v: int, c: BT, x: int)
    requires x in Vals(Bin(a, v, c))
  {
    // ? assert x == v || x in Vals(a) || x in Vals(c);
    // ? assert x in Vals(a) || x in Vals(c);
    // ? assert x !in Vals(Tip);
  }

  lemma R1_not_tip(t: BT, x: int)
    requires x in Vals(t)
  {
    // ? assert t.Bin?;
  }

  // R2 · an induction whose lemma has a `requires`: split on the part that satisfies it.
  // `if x in Vals(a) { … } else if x in Vals(c) { … }` changes the CONTEXT: in each branch the
  // test is known, so the requires of the call on that part holds there. The call is the
  // induction hypothesis (E030), and gives the lemma's `ensures` at that part. The remaining case
  // (x == v, neither test true) needs no call. A call outside the `if` fails its requires: x may
  // not be in that part at all. `{:induction false}` keeps Dafny from proving the lemma alone
  // (the R2_auto probe shows that it would).
  lemma {:induction false} R2_below(t: BT, b: int, x: int)
    requires AllBelow(t, b) && x in Vals(t)
    ensures x < b
  {
    match t
    case Tip =>
      // ? assert false;
    case Bin(a, v, c) =>
      // ? R2_below(a, b, x);
      // ? assert x < b;
      if x in Vals(a) {
        R2_below(a, b, x);                           // ◀ R2
      } else if x in Vals(c) {
        R2_below(c, b, x);                           // ◀ R2
      }
  }
  // ? lemma R2_auto(t: BT, b: int, x: int) requires AllBelow(t, b) && x in Vals(t) ensures x < b { }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 with a LOCAL order. Chain only compares neighbours, yet the head is <= every
  // element. Membership splits x into the head h or the tail t (R1). For x in the tail, the call
  // on t is the induction hypothesis (R2): it gives t.hd <= x, and Chain gives h <= t.hd. The
  // call's requires `t.Cons?` comes from `x in LVals(t)` (R1). The case x == h needs nothing.
  lemma {:induction false} W1_head_is_min(xs: IList, x: int)
    requires Chain(xs) && xs.Cons? && x in LVals(xs)
    ensures xs.hd <= x
  {
    match xs
    case Cons(h, t) =>
      if x in LVals(t) {
        // ? assert t.Cons?;
        // ? assert h <= x;
        W1_head_is_min(t, x);                        // ◀ W1
        // ? assert t.hd <= x;
      }
  }
}
