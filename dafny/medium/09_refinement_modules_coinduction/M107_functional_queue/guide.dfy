/* Guide for M107 (Functional queue).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/09_refinement_modules_coinduction/M107_functional_queue/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M107` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no queues, no reversed lists).
Assumed: Dafny basics (functions, methods, `requires`/`ensures`, datatypes, sequences and slices).
*/
module M107Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // An amount of money stored as two fields. Cents(m) is what it MEANS (the abstraction
  // function); Norm(m) is the data invariant that makes the representation unique.
  datatype Money = Money(dollars: int, cents: int)
  function Cents(m: Money): int { 100 * m.dollars + m.cents }
  predicate Norm(m: Money) { 0 <= m.cents < 100 }

  // A sequence with a cached length n. Its meaning is items; the invariant says the cache is right.
  datatype Sized = Sized(items: seq<int>, n: nat)
  predicate SizedOk(s: Sized) { s.n == |s.items| }

  // Twice(s) doubles every element. It recurses on s[1..].
  function Twice(s: seq<int>): seq<int> { if |s| == 0 then [] else [2 * s[0]] + Twice(s[1..]) }

  // A fact about Twice that needs induction. Dafny proves it by itself (automatic induction on s).
  lemma TwiceLength(s: seq<int>)
    ensures |Twice(s)| == |s|
  {}

  // ==== Part R ===============================================================================

  // R1 · the datatype update `d.(f := v)` changes the CONTEXT: it is the value d with field f
  // replaced by v, so the verifier knows the result's f is v and every other field is d's.
  // It is an expression: in a function body, `m.(cents := 0)` is the result.
  method R1_update(m: Money) returns (r: Money)
    ensures r.dollars == m.dollars && r.cents == 0
  {
    r := m;
    r := r.(cents := 0);            // ◀ R1
    // ? assert r.dollars == m.dollars;
    // ? assert r == m;
  }

  // R2 · a data invariant in the precondition, `requires Inv(x)`, changes the CONTEXT: inside the
  // body the verifier knows what Inv says about the fields (here: the cached n is |items|), so a
  // fact about the meaning (items is non-empty) becomes a fact about a field (n - 1 is an index).
  // Without it, the cache could be anything.
  function R2_last(s: Sized): int
    requires SizedOk(s)             // ◀ R2
    requires |s.items| > 0
    ensures R2_last(s) == s.items[|s.items| - 1]
  {
    // ? assert s.n - 1 < |s.items|;
    s.items[s.n - 1]
  }

  // R3 · a case split in a function body, `if c then e1 else e2`, changes the GOAL LIST: the
  // ensures must hold for each branch, and each branch knows its guard (or its negation). The
  // branch you add is the case in which the plain answer would break the postcondition.
  function R3_clamp(x: int, hi: int): int
    requires 0 <= hi
    ensures 0 <= R3_clamp(x, hi) <= hi
  {
    if x < 0 then 0 else            // ◀ R3
    if x > hi then hi else          // ◀ R3
    // ? assert 0 <= x <= hi;
    x
  }

  // R4 · a lemma call inside a function body, `L(a); e`, changes the CONTEXT for e: L's ensures at
  // a are known while e is checked (here: the index is in range). A function body cannot hold
  // statements, but a lemma call followed by `;` and the result expression is allowed.
  function R4_last_doubled(s: seq<int>): int
    requires |s| > 0
  {
    // ? assert |Twice(s)| == |s|;
    TwiceLength(s);                 // ◀ R4
    Twice(s)[|s| - 1]
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R1: take c cents from a normalized amount, keeping it normalized and meaning
  // c cents less.
  //   the invariant on the input bounds m.cents (R2);
  //   the plain answer, an update of cents (R1), breaks Norm when m.cents < c, so that case
  //   borrows a dollar instead (R3).
  function W1_sub(m: Money, c: int): Money
    requires Norm(m)                // ◀ W1
    requires 0 <= c < 100
    ensures Norm(W1_sub(m, c)) && Cents(W1_sub(m, c)) == Cents(m) - c
  {
    if m.cents < c then Money(m.dollars - 1, m.cents - c + 100) else   // ◀ W1
    // ? assert m.cents >= c;
    m.(cents := m.cents - c)
  }

  // W2 · R2 + R1 + R4: double every element of a Sized and keep its cache right.
  //   the update replaces items (R1); n stays, so SizedOk of the result needs |Twice(items)| == n:
  //   the input's invariant gives n == |items| (R2), the lemma call the length of Twice (R4).
  function W2_double(s: Sized): Sized
    requires SizedOk(s)             // ◀ W2
    ensures SizedOk(W2_double(s)) && W2_double(s).items == Twice(s.items)
  {
    TwiceLength(s.items);           // ◀ W2
    s.(items := Twice(s.items))
  }
}
