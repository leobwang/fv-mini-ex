/* Guide for M097 (Liveness analysis is sound).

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
  - From a terminal: `tools/check-file dafny/medium/08_languages_compilers_automata/M097_liveness_analysis_sound/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M097` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a box of three slots written
with constants, so no expressions and no free variables).
Assumed: Dafny basics (datatypes, functions defined by `match`, lemmas, `requires`/`ensures`,
sequences and slices, sets with `{k}`, `+`, `-` and `in`), and structural induction under
`{:induction false}` (E099).
*/
module M097Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A box of three int slots A, B, C. Rd(m, k) reads slot k, Wr(m, k, n) writes n into slot k.
  // An Op Put(k, n) writes the constant n into slot k; Exec(ops, m) runs a sequence of them from
  // the front. Written(ops) is the set of slots some op writes. Same(m1, m2, S): the boxes agree
  // on every slot in S. Need(ops, S): the slots that must agree BEFORE ops so that the boxes
  // agree on S after them (a slot written with a constant need not agree beforehand).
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

  datatype Op = Put(k: Slot, n: int)

  function Exec(ops: seq<Op>, m: Box): Box
  {
    if |ops| == 0 then m else Exec(ops[1..], Wr(m, ops[0].k, ops[0].n))
  }

  function Written(ops: seq<Op>): set<Slot>
  {
    if |ops| == 0 then {} else {ops[0].k} + Written(ops[1..])
  }

  predicate Same(m1: Box, m2: Box, S: set<Slot>)
  {
    forall k :: k in S ==> Rd(m1, k) == Rd(m2, k)
  }

  function Need(ops: seq<Op>, S: set<Slot>): set<Slot>
  {
    if |ops| == 0 then S else Need(ops[1..], S) - {ops[0].k}
  }

  // ==== Part R ===============================================================================

  // R1 · induction on a sequence, with the recursive call at NEW arguments, changes the
  // CONTEXT. Exec(ops, m) runs ops[0] first and then the rest FROM THE BOX AFTER ops[0], so the
  // induction hypothesis needed is the lemma for ops[1..] at Wr(m, ops[0].k, ops[0].n), not at
  // m. A lemma holds for every value of its parameters, so the call may pick any box: pick the
  // one the rest starts from. Its requires is a goal at the call (here j !in Written(ops[1..]),
  // which follows from j !in Written(ops) by itself). Inside `if |ops| > 0`, Exec(ops, m)
  // unfolds one level by itself (first probe). The second probe is the same lemma with the call
  // at the OLD box m: it fails, because the facts about m say nothing about the box after ops[0].
  lemma {:induction false} R1_Keep(ops: seq<Op>, m: Box, j: Slot)
    requires j !in Written(ops)
    ensures Rd(Exec(ops, m), j) == Rd(m, j)
  {
    if |ops| > 0 {
      // ? assert Exec(ops, m) == Exec(ops[1..], Wr(m, ops[0].k, ops[0].n));
      R1_Keep(ops[1..], Wr(m, ops[0].k, ops[0].n), j);   // ◀ R1
    }
  }
  // ? lemma {:induction false} R1_Bad(ops: seq<Op>, m: Box, j: Slot) requires j !in Written(ops) ensures Rd(Exec(ops, m), j) == Rd(m, j) { if |ops| > 0 { R1_Bad(ops[1..], m, j); } }

  // R2 · mentioning a term changes the CONTEXT: a `forall` fact (here the body of the requires
  // Same(m1, m2, S - {j})) is used only at terms already in the proof that match its trigger,
  // `k in S - {j}` or Rd(m1, k). The goal is about Rd(Wr(m1, j, n), k): the verifier evaluates
  // that by cases on j and k by itself (second probe: no frame lemma is needed), but that
  // never produces the term Rd(m1, k) or `k in S - {j}`, so the requires stays unused (first
  // probe). The step asserts the membership for k != j (for k == j both sides are n), and
  // the requires then fires at k. Asserting the wanted fact Rd(m1, k) == Rd(m2, k) mentions a
  // trigger term too, and works as well (third probe).
  lemma R2_Use(m1: Box, m2: Box, S: set<Slot>, j: Slot, n: int, k: Slot)
    requires Same(m1, m2, S - {j})
    requires k in S
    ensures Rd(Wr(m1, j, n), k) == Rd(Wr(m2, j, n), k)
  {
    // ? assert Rd(Wr(m1, j, n), k) == Rd(Wr(m2, j, n), k);
    // ? assert Rd(Wr(m1, j, n), k) == Rd(m1, k) || k == j;
    // ? assert k != j ==> Rd(m1, k) == Rd(m2, k);
    if k != j { assert k in S - {j}; }   // ◀ R2
  }

  // R3 · `forall k | R(k) ensures Q(k) { … }` (a forall statement) changes the CONTEXT: it proves
  // Q(k) for an arbitrary k with R(k), using its body (here a call of R2's lemma at that k), and
  // afterwards `forall k :: R(k) ==> Q(k)` is known. That is the body of Same(w1, w2, S), so the
  // ensures follows. Without it the verifier would have to prove the quantified goal alone, and
  // it cannot (the probe). In the exercise the body is written inline, as in W1.
  lemma R3_Same(m1: Box, m2: Box, S: set<Slot>, j: Slot, n: int)
    requires Same(m1, m2, S - {j})
    ensures Same(Wr(m1, j, n), Wr(m2, j, n), S)
  {
    var w1, w2 := Wr(m1, j, n), Wr(m2, j, n);
    // ? assert Same(w1, w2, S);
    forall k | k in S ensures Rd(w1, k) == Rd(w2, k) { R2_Use(m1, m2, S, j, n, k); }   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: Need is sound. Boxes that agree on Need(ops, S) before ops agree on S
  // after them. Induction on ops with the call at the two boxes after ops[0] (R1); its requires,
  // agreement on Need(ops[1..], S), comes from a forall statement (R3) whose body mentions the
  // membership the requires is about (R2): a slot other than the written one that is needed
  // after ops[0] is needed before it. For the written slot both boxes hold the same constant.
  // The exercise has one more ingredient: x := e writes VALUES THAT DEPEND ON THE STATE, so the
  // case of the written variable needs a lemma call too (EvalAgree), and Live adds FV(e).
  lemma {:induction false} W1_NeedSound(ops: seq<Op>, S: set<Slot>, m1: Box, m2: Box)
    requires Same(m1, m2, Need(ops, S))
    ensures Same(Exec(ops, m1), Exec(ops, m2), S)
  {
    if |ops| > 0 {
      var j := ops[0].k;
      var w1, w2 := Wr(m1, j, ops[0].n), Wr(m2, j, ops[0].n);
      forall k | k in Need(ops[1..], S) ensures Rd(w1, k) == Rd(w2, k) {
        if k != j { assert k in Need(ops, S); }   // ◀ W1
      }
      W1_NeedSound(ops[1..], S, w1, w2);   // ◀ W1
    }
  }
}
