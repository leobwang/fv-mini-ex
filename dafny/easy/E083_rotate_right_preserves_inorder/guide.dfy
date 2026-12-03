/* Guide for E083 (Rotate right preserves in-order).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E083_rotate_right_preserves_inorder/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E083` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a rope, no keys, no Inorder).
Assumed: Dafny basics (functions with `requires`/`ensures`, `datatype`, `match` on one value,
sequences and `+`).
*/
module E083Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // List: a linked list of ints. Items(l) is its elements as a sequence.
  datatype List = Nil | Cons(head: int, tail: List)
  ghost function Items(l: List): seq<int> {
    match l
    case Nil => []
    case Cons(x, rest) => [x] + Items(rest)
  }

  // Rope: a sequence stored as a binary tree of chunks. Flat(r) is the sequence it stands for:
  // the chunks read left to right. Many ropes stand for the same sequence. Flat is ghost, like
  // the exercise's Inorder.
  datatype Rope = Chunk(c: seq<int>) | Cat(front: Rope, back: Rope)
  ghost function Flat(r: Rope): seq<int> {
    match r
    case Chunk(c) => c
    case Cat(a, b) => Flat(a) + Flat(b)
  }

  // ==== Part R ===============================================================================

  // R1 · a nested pattern `case Cons(x, Cons(y, _)) => e` changes the CONTEXT. A constructor
  // pattern may hold another constructor pattern, so one case looks two levels down and names
  // the parts it finds there: here l == Cons(x, Cons(y, _)), so x == l.head and
  // y == l.tail.head. A value the pattern does not fit goes to the next case; in the final
  // `_` the verifier knows the nested pattern failed.
  function R1_sum2(l: List): int
    ensures l.Cons? && l.tail.Cons? ==> R1_sum2(l) == l.head + l.tail.head
  {
    match l
    case Cons(x, Cons(y, _)) => x + y     // ◀ R1
    case _ =>
      // ? assert !(l.Cons? && l.tail.Cons?);
      // ? assert l.Nil?;
      0
  }

  // R2 · `requires l.Cons? && l.tail.Cons?` on a function changes the GOAL LIST. In the body the
  // shape is known, so the match needs no case for the shapes it rules out (Nil and
  // Cons(_, Nil)): one nested case is the whole match. In exchange, every application
  // R2_swap(e), in code or in a spec, must prove the shape at e.
  function R2_swap(l: List): List
    requires l.Cons? && l.tail.Cons?
    ensures Items(R2_swap(l)) == [l.tail.head, l.head] + Items(l.tail.tail)
  {
    match l
    case Cons(x, Cons(y, rest)) =>
      // ? assert rest == l.tail.tail;
      Cons(y, Cons(x, rest))
  }

  method R2_use(l: List) returns (m: List)
    requires l.Cons? && l.tail.Cons?      // ◀ R2
  {
    m := R2_swap(l);
    // ? var bad := R2_swap(Cons(1, Nil));
    // ? assert R2_swap(Cons(1, Cons(2, Nil))) == Cons(2, Cons(1, Nil));
  }

  // R3 · an `ensures` about the abstraction, `ensures Flat(F(r)) == Flat(r)`, changes the GOAL
  // LIST: the body is proved against it. Where the verifier sees a constructor, it unfolds Flat
  // by itself (here two levels on each side), and it knows that `+` on sequences may be
  // regrouped. So a body that keeps the pieces in the same order verifies with no proof; a body
  // that reorders them does not.
  function R3_regroup(r: Rope): Rope
    requires r.Cat? && r.front.Cat?
    ensures Flat(R3_regroup(r)) == Flat(r)
  {
    match r
    case Cat(Cat(a, b), c) =>
      // ? assert Flat(r) == (Flat(a) + Flat(b)) + Flat(c);
      // ? assert Flat(Cat(a, Cat(b, c))) == Flat(a) + (Flat(b) + Flat(c));
      // ? assert Flat(Cat(b, Cat(a, c))) == Flat(r);
      Cat(a, Cat(b, c))
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3, mirrored: move the root's right child up, Cat(a, Cat(b, c)) to
  // Cat(Cat(a, b), c). There is no requires, so a final `_` returns every other rope unchanged
  // (that keeps Flat too). The second ensures says the move happens whenever it can.
  function W1_lean_left(r: Rope): Rope
    ensures Flat(W1_lean_left(r)) == Flat(r)
    ensures r.Cat? && r.back.Cat? ==> W1_lean_left(r).Cat? && W1_lean_left(r).front.Cat?
  {
    match r
    case Cat(a, Cat(b, c)) => Cat(Cat(a, b), c)   // ◀ W1
    case _ =>
      // ? assert !(r.Cat? && r.back.Cat?);
      r
  }
}
