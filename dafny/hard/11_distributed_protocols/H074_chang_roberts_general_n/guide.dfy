/* Guide for H074 (Chang-Roberts for any ring size).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/11_distributed_protocols/H074_chang_roberts_general_n/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H074` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no nodes, rings, ids or messages).
Assumed: M131's moves (a witness for the one new member of a `forall … exists` over a set, naming
a known member's witness with `:|`, splitting a step relation with `if exists … { var … :| …; }`,
a `forall` statement with `ensures`) and E108's induction over a run.
*/
module H074Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A dial with d.size positions 0 .. d.size - 1; Turn(d, p) is the position after p (the last
  // one is followed by 0). Hops(d, a, p) counts the hops (single moves) forward from a to p,
  // 1 .. d.size: going once round the whole dial, p == a, is d.size hops.
  datatype Dial = Dial(size: nat)

  function Turn(d: Dial, p: nat): nat
  {
    if p + 1 == d.size then 0 else p + 1
  }

  function Hops(d: Dial, a: nat, p: nat): int
  {
    if a < p then p - a else p - a + d.size
  }

  // A box of capacity bx.cap holds a set b of integers. Odd(bx, x, t): x is 2t + 1 for a t below
  // the capacity (the bound sits inside the predicate). AllOdd(bx, b): every member has such a
  // t. Two kinds of step: Put(t) adds 2t + 1, and Mirror(x) adds 2 * cap - x for a member x.
  // Good(bx, b): every member is odd and below 2 * cap. Good alone is not kept by Mirror: a set
  // {-1} is Good (-1 is odd and below 2 * cap), but its mirror 2 * cap + 1 is not below 2 * cap.
  // AllOdd is kept (R2, R3), and it implies Good.
  datatype Box = Box(cap: nat)

  ghost predicate Odd(bx: Box, x: int, t: nat)
  {
    && t < bx.cap
    && x == 2 * t + 1
  }

  ghost predicate AllOdd(bx: Box, b: set<int>)
  {
    forall x :: x in b ==> exists t: nat :: Odd(bx, x, t)
  }

  ghost predicate Put(bx: Box, b: set<int>, b': set<int>, t: nat)
  {
    t < bx.cap && b' == b + {2 * t + 1}
  }

  ghost predicate Mirror(bx: Box, b: set<int>, b': set<int>, x: int)
  {
    x in b && b' == b + {2 * bx.cap - x}
  }

  ghost predicate Step(bx: Box, b: set<int>, b': set<int>)
  {
    || (exists t: nat :: Put(bx, b, b', t))
    || (exists x: int :: Mirror(bx, b, b', x))
  }

  ghost predicate Good(bx: Box, b: set<int>)
  {
    forall x :: x in b ==> x % 2 == 1 && x < 2 * bx.cap
  }

  // A run of boxes: it starts empty and each set follows from the one before by Step.
  ghost predicate IsRun(bx: Box, r: seq<set<int>>)
  {
    && |r| >= 1
    && r[0] == {}
    && (forall j :: 0 <= j < |r| - 1 ==> Step(bx, r[j], r[j + 1]))
  }

  // A counter run: starts at 0 and adds 3 at each step.
  ghost predicate Steady(r: seq<int>)
  {
    && |r| >= 1
    && r[0] == 0
    && (forall j :: 0 <= j < |r| - 1 ==> r[j + 1] == r[j] + 3)
  }

  // ==== Part R ===============================================================================

  // R1 · a linear hop count with a full turn of d.size changes the CONTEXT. With no `%`, the
  // verifier does the arithmetic by itself: moving p on by one position adds one hop, EXCEPT
  // when p leaves the start a itself (from d.size hops, once round, back to 1). So the fact
  // needs p != a. Counting once round as 0 hops instead would make a the first position
  // "passed", which is wrong for a predicate "everything strictly between a and p".
  lemma R1_hops(d: Dial, a: nat, p: nat)
    requires a < d.size && p < d.size
    requires p != a   // ◀ R1
    ensures Hops(d, a, Turn(d, p)) == Hops(d, a, p) + 1
  {
    // ? assert Hops(d, a, a) == d.size;
    // ? assert Hops(d, a, Turn(d, a)) == 1;
  }

  // R2 · `assert P(bx, y, t);` for the one new member y, where P carries the witness's bound
  // inside it, changes the CONTEXT. The goal AllOdd(bx, b + {y}) is a forall over the bigger set;
  // old members keep their witnesses (Odd does not read the set). The verifier never invents t:
  // the `exists` probe fails. Because the bound t < bx.cap is a conjunct of Odd, `exists t: nat`
  // needs nothing more than one assert at the right t.
  lemma R2_put(bx: Box, b: set<int>, t: nat)
    requires AllOdd(bx, b) && t < bx.cap
    ensures AllOdd(bx, b + {2 * t + 1})
  {
    // ? assert exists u: nat :: Odd(bx, 2 * t + 1, u);
    assert Odd(bx, 2 * t + 1, t);   // ◀ R2
  }

  // R3 · `u :| Odd(bx, x, u);` for a member x changes the CONTEXT: AllOdd(bx, b) and x in b give
  // `exists u: nat :: Odd(bx, x, u)`, and `:|` names that u; then u < bx.cap is known, so
  // bx.cap - 1 - u is a nat, and it is the witness of the mirrored member. u is declared first
  // (as 0) only so that the file still resolves with the step commented out; usually you write
  // `var u: nat :| Odd(bx, x, u);`.
  lemma R3_mirror(bx: Box, b: set<int>, x: int)
    requires AllOdd(bx, b) && x in b
    ensures AllOdd(bx, b + {2 * bx.cap - x})
  {
    var u: nat := 0;
    u :| Odd(bx, x, u);   // ◀ R3
    // ? assert u < bx.cap;
    assert Odd(bx, 2 * bx.cap - x, bx.cap - 1 - u);
  }

  // R4 · induction on a run index changes the CONTEXT: the recursive call at j - 1 is the
  // induction hypothesis, a fact about r[j - 1]; the run's forall then fires at j - 1 and links
  // it to r[j]. {:induction false} turns off Dafny's own induction, so the step is visible.
  lemma {:induction false} R4_at(r: seq<int>, j: nat)
    requires Steady(r) && j < |r|
    ensures r[j] % 3 == 0
  {
    if j > 0 {
      R4_at(r, j - 1);   // ◀ R4
      // ? assert r[j] == r[j - 1] + 3;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · split + R2/R3 lemmas: Step keeps AllOdd. One branch per kind of step; name the step's
  // parameter with :| and call that kind's lemma. A missing call is reported at its branch.
  lemma W1_step(bx: Box, b: set<int>, b': set<int>)
    requires AllOdd(bx, b) && Step(bx, b, b')
    ensures AllOdd(bx, b')
  {
    if exists t: nat :: Put(bx, b, b', t) {
      var t: nat :| Put(bx, b, b', t);
      R2_put(bx, b, t);   // ◀ W1
    } else {
      var x: int :| Mirror(bx, b, b', x);
      R3_mirror(bx, b, x);   // ◀ W1
    }
  }

  // W2 · R4 + W1 + a forall statement: every set of every run is Good. W2_at carries the
  // invariant AllOdd along the run (R4's induction, W1 for the step); W2_good turns it into Good
  // at each index. Good follows from AllOdd with no lemma (the verifier names t itself). Good
  // itself could not be carried along the run: it is not kept by Mirror (see Box above).
  lemma {:induction false} W2_at(bx: Box, r: seq<set<int>>, j: nat)
    requires IsRun(bx, r) && j < |r|
    ensures AllOdd(bx, r[j])
  {
    if j > 0 {
      W2_at(bx, r, j - 1);   // ◀ W2
      W1_step(bx, r[j - 1], r[j]);   // ◀ W2
    }
  }

  lemma W2_good(bx: Box, r: seq<set<int>>)
    requires IsRun(bx, r)
    ensures forall j :: 0 <= j < |r| ==> Good(bx, r[j])
  {
    forall j | 0 <= j < |r|
      ensures Good(bx, r[j])
    {
      W2_at(bx, r, j);   // ◀ W2
    }
  }
}
