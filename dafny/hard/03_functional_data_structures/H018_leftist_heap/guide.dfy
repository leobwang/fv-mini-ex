/* Guide for H018 (Leftist heap: merge and the logarithmic right spine).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/03_functional_data_structures/H018_leftist_heap/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H018` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no heaps, no ranks, no powers
  of 2, no logarithms base 2).
Assumed: Dafny basics (datatypes, `match`, functions and lemmas with `requires`/`ensures`,
multisets with `multiset{x}`, `+`, `-` and `in`), and E085's cached field, representation
invariant and smart constructor.
*/
module H018Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A counted list, as in E085: every cell caches the length of the list from that cell on.
  // Len(l) reads the cache (0 for Nil); Valid(l) checks it at every cell. Vals(l) is the multiset
  // of values, and Ordered(l) says every value is <= every value after it.
  datatype CList = Nil | Cons(len: nat, head: int, tail: CList)

  function Len(l: CList): nat { if l.Nil? then 0 else l.len }

  ghost function Vals(l: CList): multiset<int> {
    match l
    case Nil => multiset{}
    case Cons(_, x, t) => multiset{x} + Vals(t)
  }

  ghost predicate Valid(l: CList) {
    match l
    case Nil => true
    case Cons(n, _, t) => Valid(t) && n == Len(t) + 1
  }

  ghost predicate Ordered(l: CList) {
    match l
    case Nil => true
    case Cons(_, x, t) => Ordered(t) && (forall z :: z in Vals(t) ==> x <= z)
  }

  // The smart constructor: it fills the cache, and its ensures say what the new cell holds.
  function Push(x: int, l: CList): CList
    requires Valid(l)
    ensures Valid(Push(x, l))
    ensures Vals(Push(x, l)) == multiset{x} + Vals(l)
  {
    Cons(Len(l) + 1, x, l)
  }

  // Walk(a, b): how many steps a walk down two lists takes, each step leaving the cell with the
  // smaller head. It calls itself on (a.tail, b) or on (a, b.tail).
  ghost function Walk(a: CList, b: CList): nat {
    if a.Nil? || b.Nil? then 0
    else if a.head <= b.head then 1 + Walk(a.tail, b)
    else 1 + Walk(a, b.tail)
  }

  // A binary tree whose nodes carry a number n, a cached count. Keys(t) is the multiset of
  // values, and MaxTop(t) says every value is >= every value below it. Cnt(t) reads the cache
  // (0 for Tip), and HiOk(t) checks at every node that n is its hi child's Cnt plus 1, so Cnt(t)
  // is the length of the path that always goes to hi. Only R2 uses HiOk.
  datatype BT = Tip | Bin(lo: BT, val: int, hi: BT, n: nat)

  function Cnt(t: BT): nat { if t.Tip? then 0 else t.n }

  ghost predicate HiOk(t: BT) {
    match t
    case Tip => true
    case Bin(lo, _, hi, n) => HiOk(lo) && HiOk(hi) && n == Cnt(hi) + 1
  }

  ghost function Keys(t: BT): multiset<int> {
    match t
    case Tip => multiset{}
    case Bin(lo, v, hi, _) => multiset{v} + Keys(lo) + Keys(hi)
  }

  ghost predicate MaxTop(t: BT) {
    match t
    case Tip => true
    case Bin(lo, v, hi, _) =>
      MaxTop(lo) && MaxTop(hi) &&
      (forall z :: z in Keys(lo) ==> z <= v) && (forall z :: z in Keys(hi) ==> z <= v)
  }

  // Height(t): the longest path from the root down to a Tip. Tips(t): how many Tips t has.
  ghost function Height(t: BT): nat {
    match t
    case Tip => 0
    case Bin(lo, _, hi, _) => 1 + (if Height(lo) <= Height(hi) then Height(hi) else Height(lo))
  }

  ghost function Tips(t: BT): nat {
    match t
    case Tip => 1
    case Bin(lo, _, hi, _) => Tips(lo) + Tips(hi)
  }

  // Pow3(n) = 3^n. Log3(n) = log base 3 of n, rounded down (0 for n < 3).
  ghost function Pow3(n: nat): nat { if n == 0 then 1 else 3 * Pow3(n - 1) }

  ghost function Log3(n: nat): nat { if n < 3 then 0 else 1 + Log3(n / 3) }

  // ==== Part R ===============================================================================

  // R1 · a function's own `ensures` changes the CONTEXT at its recursive call: the verifier
  // knows the call's result only through those ensures (an induction Dafny does by itself). Here
  // Ordered(R1_ins(x, l.tail)) under the head needs "the values below are l.tail's plus x": that
  // is the second ensures, at l.tail. Without it the recursive result's values are unknown.
  function R1_ins(x: int, l: CList): CList
    requires Valid(l) && Ordered(l)
    ensures Valid(R1_ins(x, l)) && Ordered(R1_ins(x, l))
    ensures Vals(R1_ins(x, l)) == Vals(l) + multiset{x}     // ◀ R1
  {
    if l.Nil? || x <= l.head then Push(x, l) else Push(l.head, R1_ins(x, l.tail))
  }

  // R2 · a `decreases` clause on cached counts changes the GOAL LIST of every recursive call:
  // each call must make Cnt(t) + Cnt(u) smaller, and the verifier proves that with the
  // function's requires in the context. HiOk(t) gives t.n == Cnt(t.hi) + 1, so the calls on
  // (t.hi, u) and (t, u.hi) pass; without the requires nothing links t.n to the hi child, and
  // both fail. Nothing makes Cnt(t.lo) smaller than Cnt(t), so a call on a lo child fails even
  // with the requires (the probe).
  ghost function R2_down(t: BT, u: BT): nat
    requires HiOk(t) && HiOk(u)     // ◀ R2
    decreases Cnt(t) + Cnt(u)
  {
    if t.Tip? || u.Tip? then 0
    else if t.val <= u.val then 1 + R2_down(t.hi, u)
    else 1 + R2_down(t, u.hi)
  }
  // ? ghost function R2_lo(t: BT, u: BT): nat requires HiOk(t) && HiOk(u) decreases Cnt(t) + Cnt(u) { if t.Tip? || u.Tip? then 0 else 1 + R2_lo(t.lo, u) }

  // R3 · `assert forall z :: z in Vals(b) ==> x <= z;` in a function body changes the CONTEXT.
  // Below the smaller head x goes the merge of x's tail with all of b, so Ordered needs x below
  // every value of b. The verifier knows y below every value of b (Ordered(b)) and x <= y, but it
  // does not chain the two inside the merged multiset by itself (the probe). The assert asks for
  // the chain over b alone, which it finds; afterwards the fact is known. One assert per branch.
  function R3_meld(a: CList, b: CList): CList
    requires Valid(a) && Ordered(a) && Valid(b) && Ordered(b)
    ensures Valid(R3_meld(a, b)) && Ordered(R3_meld(a, b))
    ensures Vals(R3_meld(a, b)) == Vals(a) + Vals(b)
  {
    match (a, b)
    case (Nil, _) => b
    case (_, Nil) => a
    case (Cons(_, x, s), Cons(_, y, t)) =>
      if x <= y then
        // ? assert forall z :: z in Vals(R3_meld(s, b)) ==> x <= z;
        assert forall z :: z in Vals(b) ==> x <= z;      // ◀ R3
        Push(x, R3_meld(s, b))
      else
        assert forall z :: z in Vals(a) ==> y <= z;      // ◀ R3
        Push(y, R3_meld(a, t))
  }

  // R4 · a node written out with a number in its cache field, passed where a predicate is
  // required. MaxTop(Bin(Tip, x, Tip, 1)) unfolds to two quantifiers over Keys(Tip), and there the
  // verifier does not find Keys(Tip) == multiset{} (the probe, and the precondition of R4_root
  // without the step). Asserting that fact first changes the CONTEXT, and the call verifies. A
  // smart constructor whose ensures state the new node's facts avoids the problem altogether.
  function R4_root(t: BT): int
    requires MaxTop(t) && t.Bin?
  {
    t.val
  }

  function R4_one(x: int): int
  {
    // ? assert MaxTop(Bin(Tip, x, Tip, 1));
    assert Keys(Tip) == multiset{};    // ◀ R4
    R4_root(Bin(Tip, x, Tip, 1))
  }

  // R5 · multiset facts the verifier knows by itself (CONTEXT). Membership in a `+` splits into
  // the parts, so the head is in Vals(l), and with Ordered(l) it is below every value (the head
  // itself included). Removing one copy of the head leaves exactly the tail's values.
  lemma R5_top(l: CList)
    requires Ordered(l) && l.Cons?
  {
    // ? assert l.head in Vals(l);
    // ? assert forall y :: y in Vals(l) ==> l.head <= y;
    // ? assert Vals(l) - multiset{l.head} == Vals(l.tail);
  }

  // R6 · `{:induction false}` and an induction on a number. Monotonicity of Pow3 needs one
  // induction hypothesis: the lemma at (i, j - 1), which the recursive call adds to the CONTEXT;
  // Pow3(j) then unfolds once to 3 * Pow3(j - 1). Without the attribute Dafny's automatic
  // induction proves this lemma with an empty body (the probe), and the step would teach nothing.
  lemma {:induction false} R6_mono(i: nat, j: nat)
    requires i <= j
    ensures Pow3(i) <= Pow3(j)
  {
    if i < j {
      R6_mono(i, j - 1);    // ◀ R6
    }
  }
  // ? lemma R6_auto(i: nat, j: nat) requires i <= j ensures Pow3(i) <= Pow3(j) { }

  // R7 · `{:induction false}` on a tree lemma, and lemma calls at chosen arguments. With the
  // attribute, nothing is known about lo and hi (the probe): the two induction hypotheses are
  // calls you write, on the children. They bound Tips at two different heights; the calls of
  // R6_mono, at each child's height and Height(t) - 1, add Pow3(child height) <=
  // Pow3(Height(t) - 1), which links them to the goal. Without the attribute, automatic
  // induction would supply the hypotheses by itself (the second probe).
  lemma {:induction false} R7_tips(t: BT)
    ensures Tips(t) <= Pow3(Height(t))
  {
    match t
    case Tip =>
    case Bin(lo, _, hi, _) =>
      // ? assert Tips(lo) <= Pow3(Height(lo));
      R7_tips(lo);                          // ◀ R7
      R7_tips(hi);                          // ◀ R7
      R6_mono(Height(lo), Height(t) - 1);   // ◀ R7
      R6_mono(Height(hi), Height(t) - 1);   // ◀ R7
  }
  // ? lemma R7_auto(t: BT) ensures Tips(t) <= Pow3(Height(t)) { match t case Tip => case Bin(lo, _, hi, _) => R6_mono(Height(lo), Height(t) - 1); R6_mono(Height(hi), Height(t) - 1); }

  // R8 · an induction that follows a function's own branches. Walk has three cases, so the lemma
  // has the same three; in each recursive case, the call on Walk's own recursive arguments adds
  // the hypothesis to the CONTEXT. Valid(a) gives Len(a) == Len(a.tail) + 1, so each step uses
  // up one cell. With no `decreases`, the measure is the parameters in order, compared
  // lexicographically: (a.tail, b) and (a, b.tail) are both smaller than (a, b). With
  // `{:induction false}` both calls are yours.
  lemma {:induction false} R8_walk(a: CList, b: CList)
    requires Valid(a) && Valid(b)
    ensures Walk(a, b) <= Len(a) + Len(b)
  {
    if a.Nil? || b.Nil? {
    } else if a.head <= b.head {
      R8_walk(a.tail, b);     // ◀ R8
    } else {
      R8_walk(a, b.tail);     // ◀ R8
    }
  }

  // R9 · division by a constant. Log3(n) unfolds to 1 + Log3(n / 3), so the induction call is
  // at (k - 1, n / 3), and its requires Pow3(k - 1) <= n / 3 follows from 3 * Pow3(k - 1) <= n
  // by itself (the probe): division by a literal is linear arithmetic.
  lemma {:induction false} R9_log(k: nat, n: nat)
    requires Pow3(k) <= n
    ensures k <= Log3(n)
  {
    if k > 0 {
      // ? assert Pow3(k - 1) <= n / 3;
      R9_log(k - 1, n / 3);   // ◀ R9
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R8 + R9 chained by lemma calls at chosen arguments: the walk takes at most
  // Log3(n) + Log3(m) steps when 3^Len(a) <= n and 3^Len(b) <= m. Each call adds one link:
  // Walk(a, b) <= Len(a) + Len(b), then Len(a) <= Log3(n) and Len(b) <= Log3(m). The attribute
  // matters here too: without it, automatic induction would find the first link by itself.
  lemma {:induction false} W1_chain(a: CList, b: CList, n: nat, m: nat)
    requires Valid(a) && Valid(b)
    requires Pow3(Len(a)) <= n && Pow3(Len(b)) <= m
    ensures Walk(a, b) <= Log3(n) + Log3(m)
  {
    R8_walk(a, b);          // ◀ W1
    R9_log(Len(a), n);      // ◀ W1
    R9_log(Len(b), m);      // ◀ W1
  }
}
