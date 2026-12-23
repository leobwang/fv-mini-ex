/* Guide for H058 (Validating a register allocation).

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
  - From a terminal: `tools/check-file dafny/hard/08_languages_compilers_automata/H058_register_allocation_validation/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H058` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (lists of int sets searched for
a negative number; a box of three slots stored in two cells, written with constants).
Assumed: Dafny basics (datatypes, functions defined by `match`, lemmas, `requires`/`ensures`,
sequences and slices, sets), structural induction under `{:induction false}` (E099), and
induction on a sequence with the call at new states, mentioning a term, and the `forall`
statement (M097).
*/
module H058Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Found: the answer of a search, Nowhere or At(i). (The exercise declares its own Verdict.)
  datatype Found = Nowhere | At(i: nat)

  // Drop(xs, i, y): position i of xs has a smaller value y somewhere after it.
  // NoDrop(xs): no position has one, that is, xs is sorted (non-decreasing).
  ghost predicate Drop(xs: seq<int>, i: int, y: int)
  {
    0 <= i < |xs| && y in xs[i + 1..] && y < xs[i]
  }

  ghost predicate NoDrop(xs: seq<int>)
  {
    forall i, y :: !Drop(xs, i, y)
  }

  // Neg(bs, i, y): set number i of the list bs contains the negative number y.
  ghost predicate Neg(bs: seq<set<int>>, i: int, y: int)
  {
    0 <= i < |bs| && y in bs[i] && y < 0
  }

  // A box of three int slots A, B, C (as in M097's guide: Rd reads a slot, Wr writes one), and
  // a pair of two int cells Lo, Hi (PRd reads a cell, PWr writes one). A map f: Slot -> Side
  // says which cell stores which slot; two slots may share a cell.
  datatype Slot = A | B | C
  datatype Box = Box(a: int, b: int, c: int)

  function Rd(m: Box, k: Slot): int
  {
    match k
    case A => m.a
    case B => m.b
    case C => m.c
  }

  function Wr(m: Box, k: Slot, n: int): Box
  {
    match k
    case A => m.(a := n)
    case B => m.(b := n)
    case C => m.(c := n)
  }

  datatype Side = Lo | Hi
  datatype Pair = Pair(lo: int, hi: int)

  function PRd(q: Pair, d: Side): int
  {
    match d
    case Lo => q.lo
    case Hi => q.hi
  }

  function PWr(q: Pair, d: Side, n: int): Pair
  {
    match d
    case Lo => q.(lo := n)
    case Hi => q.(hi := n)
  }

  // ==== Part R ===============================================================================

  // R1 · a quantifier in compiled code changes the GOAL LIST: a non-ghost function (one that
  // can run) may use `exists y | y in S :: P(y)` or `forall …` only when every bound variable
  // ranges over something finite the program has in hand: a set or sequence (`y in S`), an
  // integer range (`0 <= i < n`), or a datatype with finitely many plain values (Slot). Several
  // bound variables are fine when each is bounded (the probe R1_Pair). A quantifier over all
  // ints, or a call of a ghost predicate (NoDrop), is rejected before verification (the probes
  // R1_Unbounded and R1_Ghost). With literal arguments, the verifier evaluates such a function
  // by itself (the probes inside the lemma).
  function R1_AnyNeg(S: set<int>): bool
  {
    exists y | y in S :: y < 0
  }

  lemma R1_Try()
  {
    // ? assert R1_AnyNeg({3, -1});
    // ? assert !R1_AnyNeg({3, 1});
  }
  // ? function R1_Pair(S: set<int>): bool { exists y, z | y in S && z in S :: y != z && y + z == 0 }
  // ? function R1_Unbounded(k: int): bool { exists y: int :: y * y == k }
  // ? function R1_Ghost(xs: seq<int>): bool { NoDrop(xs) }

  // R2 · `var y :| P(y);` then `assert Q(y);` changes the CONTEXT twice. An `exists` fact (here
  // the requires) does not name its witness; `var y :| P(y);` names one, and afterwards P(y) is
  // known. An `exists z :: Q(z)` goal is proved only from a witness the verifier sees: it tries
  // terms already in the proof, and `Drop(xs, 0, y)` is not one (the probe) until you assert it.
  // The assert unfolds Drop at y, and the `exists` goal then has its witness.
  lemma R2_Witness(xs: seq<int>)
    requires |xs| > 0 && exists y | y in xs[1..] :: y < xs[0]
    ensures exists z :: Drop(xs, 0, z)
  {
    var y :| y in xs[1..] && y < xs[0];
    // ? assert exists z :: Drop(xs, 0, z);
    assert Drop(xs, 0, y);   // ◀ R2
  }

  // R3 · mentioning the hypothesis at a SHIFTED index changes the CONTEXT. Position i of xs[1..]
  // is position i + 1 of xs: the verifier knows `xs[1..][i] == xs[i + 1]` and that the part
  // after it, `xs[1..][i + 1..]`, is `xs[i + 2..]` (first probe). But the hypothesis NoDrop(xs)
  // is a forall over Drop(xs, _, _), used only at instances that occur in the proof, and the
  // goal mentions Drop(xs[1..], i, y), a different term. Mention the instance at i + 1: that is
  // the position of xs that position i of xs[1..] is about.
  lemma {:induction false} R3_Tail(xs: seq<int>)
    requires |xs| > 0 && NoDrop(xs)
    ensures NoDrop(xs[1..])
  {
    forall i, y ensures !Drop(xs[1..], i, y) {
      // ? assert 0 <= i < |xs| - 1 ==> xs[1..][i] == xs[i + 1] && xs[1..][i + 1..] == xs[i + 2..];
      assert !Drop(xs, i + 1, y);   // ◀ R3
    }
  }

  // R4 · a write through a map changes the CONTEXT: after PWr(q, f(j), n), the cell f(j) holds
  // n (the probe), and the cell f(k) of another slot k keeps its value ONLY IF f(k) != f(j).
  // Two different slots may share a cell, so k != j is not enough: the fact the verifier needs
  // is the inequality of the cells, here a requires.
  lemma R4_Frame(q: Pair, f: Slot -> Side, j: Slot, k: Slot, n: int)
    requires f(k) != f(j)   // ◀ R4
    ensures PRd(PWr(q, f(j), n), f(k)) == PRd(q, f(k))
  {
    // ? assert PRd(PWr(q, f(j), n), f(j)) == n;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: a search that reports WHERE. FirstNeg(bs) is At(i) when set i of bs holds
  // a negative number (the first such i), Nowhere when no set does. It tests bs[0] with a
  // compiled `exists` (R1), and otherwise searches bs[1..] and shifts the answer by one.
  // W1_FirstNegOk proves both cases, by induction on bs with the recursive call first (M097):
  //   bs[0] has one: name it with :| and assert the witness (R2);
  //   Nowhere: a forall statement over i, y; the instance about bs[1..] at i - 1 (R3, shifted
  //            the other way; for i = 0 the failed test of bs[0] already rules it out);
  //   At(j): the recursive call gives a witness at j in bs[1..]; it is one at j + 1 in bs.
  function FirstNeg(bs: seq<set<int>>): Found
  {
    if |bs| == 0 then Nowhere
    else if exists y | y in bs[0] :: y < 0 then At(0)
    else match FirstNeg(bs[1..])
         case Nowhere => Nowhere
         case At(i) => At(i + 1)
  }

  lemma {:induction false} W1_FirstNegOk(bs: seq<set<int>>)
    ensures FirstNeg(bs) == Nowhere ==> forall i, y :: !Neg(bs, i, y)
    ensures FirstNeg(bs).At? ==> exists y :: Neg(bs, FirstNeg(bs).i, y)
  {
    if |bs| > 0 {
      W1_FirstNegOk(bs[1..]);
      if exists y | y in bs[0] :: y < 0 {
        var y :| y in bs[0] && y < 0;
        assert Neg(bs, 0, y);   // ◀ W1
      } else {
        match FirstNeg(bs[1..])
        case Nowhere =>
          forall i, y ensures !Neg(bs, i, y) {
            assert !Neg(bs[1..], i - 1, y);   // ◀ W1
          }
        case At(j) =>
          var y :| Neg(bs[1..], j, y);
          assert Neg(bs, j + 1, y);   // ◀ W1
      }
    }
  }

  // W2 · R4 + a forall statement (M097): one write keeps a box mirrored in a pair of cells.
  // Mirrors(m, q, f, S): for every slot k in S, the cell f(k) of q holds slot k of m.
  // SameCell(f, S, j, k): a slot k of S other than j is stored in the same cell as j.
  // If no slot of S shares j's cell, writing n into slot j and into cell f(j) keeps the mirror.
  // For k == j both sides are n; for every other k, R4's inequality f(k) != f(j) is what is
  // needed, and it sits inside the hypothesis about SameCell: mention the instance at k.
  predicate Mirrors(m: Box, q: Pair, f: Slot -> Side, S: set<Slot>)
  {
    forall k :: k in S ==> PRd(q, f(k)) == Rd(m, k)
  }

  ghost predicate SameCell(f: Slot -> Side, S: set<Slot>, j: Slot, k: Slot)
  {
    k in S && k != j && f(k) == f(j)
  }

  lemma W2_Put(m: Box, q: Pair, f: Slot -> Side, S: set<Slot>, j: Slot, n: int)
    requires Mirrors(m, q, f, S)
    requires forall k :: !SameCell(f, S, j, k)
    ensures Mirrors(Wr(m, j, n), PWr(q, f(j), n), f, S)
  {
    forall k | k in S ensures PRd(PWr(q, f(j), n), f(k)) == Rd(Wr(m, j, n), k) {
      // ? assert k != j ==> f(k) != f(j);
      assert !SameCell(f, S, j, k);   // ◀ W2
    }
  }
}
