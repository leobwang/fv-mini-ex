/* Guide for H087 (Asynchronous distance vector is loop-free (n routers)).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is not
    an `assert` shows a broken alternative on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/12_network_protocols/H087_dv_async_loop_freedom/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H087` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no routers, no distances).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, datatypes and datatype
update `d.(f := v)`, sets, `forall`/`exists`) and a protocol as a state machine (Init, one
predicate per step, Next, a safety predicate, the three obligations of an inductive invariant).
*/
module H087Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A ratchet with notes. lo only goes down (GLower). GNote writes the current lo on a note and
  // keeps every note (notes only grows). GTake(x) reads ANY note ever written, however old, and
  // sets best to it. GSafe: best is never below lo. Notes play the part of old messages.
  datatype G = G(lo: int, best: int, notes: set<int>)

  ghost predicate GInit(g: G)
  {
    g == G(100, 100, {})
  }

  ghost predicate GNote(g: G, g': G)
  {
    g' == g.(notes := g.notes + {g.lo})
  }

  ghost predicate GLower(g: G, g': G)
  {
    g' == g.(lo := g.lo - 1)
  }

  ghost predicate GTake(g: G, g': G, x: int)
  {
    x in g.notes && g' == g.(best := x)
  }

  ghost predicate GNext(g: G, g': G)
  {
    || GNote(g, g')
    || GLower(g, g')
    || (exists x: int :: GTake(g, g', x))
  }

  ghost predicate GSafe(g: G)
  {
    g.best >= g.lo
  }

  ghost predicate GTrace(t: seq<G>)
  {
    |t| >= 1 && GInit(t[0]) && forall k :: 0 <= k < |t| - 1 ==> GNext(t[k], t[k + 1])
  }

  // Fall(x, k): x after k drops. Drop subtracts 2 from a positive value and leaves the rest:
  // the value never goes up, and from x > 0 it goes strictly down.
  ghost function Drop(x: int): int
  {
    if x > 0 then x - 2 else x
  }

  ghost function Fall(x: int, k: nat): int
    decreases k
  {
    if k == 0 then x else Fall(Drop(x), k - 1)
  }

  // Up(x, k): x counted up by one, k times, but only while it is negative.
  ghost function Up(x: int, k: int): int
    decreases k
  {
    if k <= 0 || x >= 0 then x else Up(x + 1, k - 1)
  }

  // Neg(n) = {-1, -2, ..., -n}, built by recursion.
  ghost function Neg(n: int): set<int>
    decreases n
  {
    if n <= 0 then {} else Neg(n - 1) + {-n}
  }

  // ==== Part R ===============================================================================

  // R1 · a conjunct about every member of a set that only grows changes the GOAL LIST: GInv's
  // conjuncts are both assumed before a step and proved after it. GSafe alone is not kept: a
  // GTake may read any note, and GSafe says nothing about notes. The second conjunct says what
  // every note gives, compared with the CURRENT lo. It stays true because a new note is the
  // current lo and lo only goes down, so an old note is still at least lo.
  ghost predicate GInv(g: G)
  {
    && g.best >= g.lo
    && (forall x :: x in g.notes ==> x >= g.lo)   // ◀ R1
  }

  lemma R1_next(g: G, g': G)
    requires GInv(g) && GNext(g, g')
    ensures GInv(g')
  {
  }

  // R2 · a recursive lemma call at the next point `R2_le(Drop(x), k - 1);` changes the CONTEXT:
  // the bound at the next value, Fall(Drop(x), k - 1) <= Drop(x), becomes known (the induction
  // hypothesis, at a different first argument). With one unfolding, Fall(x, k) is that value,
  // and Drop(x) <= x. The claim holds from EVERY start, so the hypothesis applies wherever the
  // walk goes.
  lemma {:induction false} R2_le(x: int, k: nat)
    ensures Fall(x, k) <= x
    decreases k
  {
    if k > 0 {
      // ? assert Fall(x, k) == Fall(Drop(x), k - 1);
      R2_le(Drop(x), k - 1);   // ◀ R2
    }
  }

  // R3 · `forall x, k | R(x, k) ensures Q(x, k) { L(…); }` changes the CONTEXT: the body proves
  // Q for arbitrary x and k with R, and afterwards `forall x, k :: R ==> Q` is known. Here the
  // body uses R2 one step ahead: Fall(x, k) == Fall(Drop(x), k - 1) <= Drop(x) < x when x > 0,
  // so the bound turns strict and the walk never returns to x.
  lemma R3_never()
    ensures forall x: int, k: nat :: x > 0 && k >= 1 ==> Fall(x, k) != x
  {
    forall x: int, k: nat | x > 0 && k >= 1
      ensures Fall(x, k) != x
    {
      R2_le(Drop(x), k - 1);   // ◀ R3
    }
  }

  // R4 · a counting set as the measure changes the CONTEXT. R4_count's claim needs |S| <= k
  // steps, where S holds every point the walk can still meet. The recursive call moves one step
  // on and passes S - {x}: x was in S (the first `requires` at y = x), so the set has one member
  // fewer, |S - {x}| == |S| - 1, exactly as k goes down by one. Passing S itself fails (the
  // probe): |S| <= k - 1 is not known.
  lemma {:induction false} R4_count(x: int, k: int, S: set<int>)
    requires forall y: int :: x <= y < 0 ==> y in S
    requires |S| <= k
    ensures Up(x, k) >= 0
    decreases k
  {
    if x < 0 {
      // ? R4_count(x + 1, k - 1, S);
      R4_count(x + 1, k - 1, S - {x});   // ◀ R4
    }
  }

  // R5 · a set built by recursion, with a lemma of its facts, changes the CONTEXT. Neg(n)'s
  // members and size are not known by themselves beyond one unfolding: the lemma proves both at
  // once, by induction. Its recursive call gives them for Neg(n - 1); then -n is a new member
  // (it is not in Neg(n - 1)), so the size goes up by exactly one.
  lemma {:induction false} R5_neg(n: int)
    requires n >= 0
    ensures forall y: int :: y in Neg(n) <==> -n <= y < 0
    ensures |Neg(n)| == n
    decreases n
  {
    if n > 0 {
      R5_neg(n - 1);   // ◀ R5
    }
  }

  // R6 · induction on a run index changes the CONTEXT: the recursive call at k - 1 gives
  // GInv(t[k - 1]), and GTrace gives GNext(t[k - 1], t[k]) (the probe). From those two Dafny
  // proves GInv(t[k]) by itself, as R1_next's empty body shows; when a step needs a proof of
  // its own, call that lemma here, after the recursive call. At k == 0, GInit gives GInv
  // directly. {:induction false} makes the recursive call your own.
  lemma {:induction false} R6_at(t: seq<G>, k: nat)
    requires GTrace(t) && k < |t|
    ensures GInv(t[k])
    decreases k
  {
    if k > 0 {
      R6_at(t, k - 1);           // ◀ R6
      // ? assert GNext(t[k - 1], t[k]);
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R5 + R4: from any x <= 0, Up(x, -x) reaches 0. The counting set is Neg(-x): R5 says it
  // holds every point x .. -1 and has -x members, which are R4's two `requires`.
  lemma W1_up(x: int)
    requires x <= 0
    ensures Up(x, -x) >= 0
  {
    // ? assert |Neg(-x)| == -x;
    R5_neg(-x);                 // ◀ W1
    R4_count(x, -x, Neg(-x));
  }

  // W2 · R6 + a forall statement: every state of every run is GSafe. One forall statement over
  // the indices; in its body the run induction R6 at k (GInv implies GSafe by itself here).
  lemma W2_safe(t: seq<G>)
    requires GTrace(t)
    ensures forall k :: 0 <= k < |t| ==> GSafe(t[k])
  {
    forall k | 0 <= k < |t|
      ensures GSafe(t[k])
    {
      R6_at(t, k);   // ◀ W2
    }
  }
}
