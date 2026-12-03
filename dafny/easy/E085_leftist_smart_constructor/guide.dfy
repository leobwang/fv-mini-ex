/* Guide for E085 (Leftist smart constructor).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E085_leftist_smart_constructor/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E085` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (no heaps, no ranks).
Assumed: Dafny basics (functions with `requires`/`ensures`, `datatype` with named fields, `d.C?`,
`match`, multisets `multiset{x} + m`).
*/
module E085Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A counted list: every Cons cell CACHES the length of the list that starts at it, so the
  // length is read in one step instead of walking the list.
  //   Len(s)   = the cached length (0 for Nil). It trusts the cache: it does not count.
  //   Vals(s)  = the multiset of values in s.
  //   Valid(s) = the cache is right at every cell: s.len == Len(s.tail) + 1, all the way down.
  datatype CList = Nil | Cons(len: nat, head: int, tail: CList)

  function Len(s: CList): nat { if s.Nil? then 0 else s.len }

  ghost function Vals(s: CList): multiset<int> {
    if s.Nil? then multiset{} else multiset{s.head} + Vals(s.tail)
  }

  ghost predicate Valid(s: CList) {
    s.Nil? || (Valid(s.tail) && s.len == Len(s.tail) + 1)
  }

  // ==== Part R ===============================================================================

  // R1 · reading a cached field through a total function changes the GOAL LIST. The destructor
  // `s.len` adds the goal `s.Cons?` (Nil has no len field), so a function that may get Nil reads
  // the cache through Len, which answers 0 for Nil. Len returns whatever number is stored: on a
  // cell whose cache is wrong it returns the wrong number.
  // R1_Two(s) = the cached length of the list with two more cells in front.
  function R1_Two(s: CList): nat {
    // ? assert s.len >= 0;
    // ? assert Len(Cons(5, 1, Nil)) == 5;
    Len(s) + 2
  }

  // R2 · a representation invariant (a ghost predicate that checks the cache) changes the
  // CONTEXT. Under `requires Valid(s)` the cache of s and of every cell below it is right, so the
  // verifier may use s.len == Len(s.tail) + 1. A value whose cache is wrong is still a CList,
  // but not a Valid one.
  lemma R2_cache(s: CList)
    requires s.Cons?
    requires Valid(s)                 // ◀ R2
    ensures Len(s) == Len(s.tail) + 1
  {
    // ? assert Valid(Cons(1, 7, Nil));
    // ? assert Valid(Cons(5, 7, Nil));
  }

  // R3 · a smart constructor changes the GOAL LIST of its callers: instead of building a cell with
  // `Cons(n, x, s)` and proving the cache right every time, they call a function that computes
  // the cache, and its `ensures Valid(…)` is all they need. Its own goal: the new cell's cache
  // must be what Valid checks, Len(s) + 1, and the rest of the list must be Valid already: that
  // is the `requires`.
  function R3_Push(x: int, s: CList): CList
    requires Valid(s)                 // ◀ R3
    ensures Valid(R3_Push(x, s))
    ensures Vals(R3_Push(x, s)) == multiset{x} + Vals(s)
  {
    // ? assert Valid(Cons(Len(s), x, s));
    // ? assert Valid(Cons(Len(s) + 1, x, s));
    Cons(Len(s) + 1, x, s)
  }

  // R4 · `if c then e1 else e2` (in a function body) changes the CONTEXT of each branch: c is known
  // in e1 and !c in e2, and each branch is proved against every `ensures` on its own. That is how
  // a function picks an ORDER: compare first, then build the result in the order the `ensures`
  // wants. A multiset ignores order, so the swapped branch keeps the multiset `ensures`.
  // R4_Sort2(x, y) = the pair (x, y) in increasing order.
  function R4_Sort2(x: int, y: int): (int, int)
    ensures R4_Sort2(x, y).0 <= R4_Sort2(x, y).1
    ensures multiset{R4_Sort2(x, y).0, R4_Sort2(x, y).1} == multiset{x, y}
  {
    // ? assert multiset{y, x} == multiset{x, y};
    if y < x then (y, x) else         // ◀ R4
    // ? assert x <= y;
    (x, y)
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3 + R4: a pair of counted lists kept with the LONGER one first. PairOk is its
  // invariant: both lists Valid, and the second no longer than the first, compared through the
  // caches (R1). W1_MkPair is its smart constructor (R3): it compares the two cached lengths and
  // puts the lists in the order PairOk wants (R4).
  datatype Pair = Pair(long: CList, short: CList)

  ghost predicate PairOk(p: Pair) {
    Valid(p.long) && Valid(p.short) && Len(p.short) <= Len(p.long)
  }

  function W1_MkPair(s: CList, t: CList): Pair
    requires Valid(s) && Valid(t)                       // ◀ W1
    ensures PairOk(W1_MkPair(s, t))
    ensures Vals(W1_MkPair(s, t).long) + Vals(W1_MkPair(s, t).short) == Vals(s) + Vals(t)
  {
    if Len(s) < Len(t) then Pair(t, s) else             // ◀ W1
    Pair(s, t)
  }
}
