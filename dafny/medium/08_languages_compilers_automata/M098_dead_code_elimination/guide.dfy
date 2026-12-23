/* Guide for M098 (Dead-code elimination).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/08_languages_compilers_automata/M098_dead_code_elimination/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M098` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a two-slot box and a fixed set
of watched slots, not variables, expressions and liveness).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and `match`, sequences
and slices), a recursive lemma call from a new start (E100), a lemma call whose `requires` is a
goal (E099), and M097 (a two-run induction and the `forall` statement; R3 below recaps it).
*/
module M098Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A walker on the integer line reads a word of moves: 'R' is one step right, any other
  // character one step left. Walk(p, w) is where it ends when it starts at p and reads w front
  // first: Walk(p, w) is defined from Walk(Step(p, w[0]), w[1..]), so the start position changes
  // as the word is read. CountR(w) counts the 'R's in w, also front first.
  // `decreases |w|`: the default measure is the parameters in order, and p (an int) comes first.
  function Step(p: int, c: char): int { if c == 'R' then p + 1 else p - 1 }

  function Walk(p: int, w: seq<char>): int
    decreases |w|
  {
    if |w| == 0 then p else Walk(Step(p, w[0]), w[1..])
  }

  function CountR(w: seq<char>): nat {
    if |w| == 0 then 0 else (if w[0] == 'R' then 1 else 0) + CountR(w[1..])
  }

  // RAhead(w): every move that is not an 'R' has an 'R' somewhere after it.
  predicate RAhead(w: seq<char>) {
    forall i :: 0 <= i < |w| ==> w[i] == 'R' || CountR(w[i + 1..]) > 0
  }

  // A box has two slots, P and Q, each holding an int. Rd(b, t) reads slot t, Wr(b, t, n) is b
  // with slot t set to n. Same(b1, b2, T): the boxes hold the same value in every slot in T.
  datatype Slot = P | Q

  datatype Box = Box(p: int, q: int)

  function Rd(b: Box, t: Slot): int {
    match t
    case P => b.p
    case Q => b.q
  }

  function Wr(b: Box, t: Slot, n: int): Box {
    match t
    case P => b.(p := n)
    case Q => b.(q := n)
  }

  predicate Same(b1: Box, b2: Box, T: set<Slot>) {
    forall t :: t in T ==> Rd(b1, t) == Rd(b2, t)
  }

  // ==== Part R ===============================================================================

  // R1 · `assert ([h] + r)[1..] == r;` changes the CONTEXT. For a sequence built as [h] + r,
  // the first element is known (first probe), and a function that recurses on the tail, such
  // as CountR, unfolds on [h] + r by itself (second probe). A predicate that quantifies over
  // SUFFIXES, ([h] + r)[i + 1..], is different: each suffix equation is provable when you ask
  // (third probe), but while proving RAhead([h] + r) the verifier does not connect those
  // suffixes with the suffixes of r that the hypothesis RAhead(r) is about, so even position 1
  // fails (fourth probe). The step asserts that the tail is r (extensionality: the two
  // sequences are compared element by element). With that one equation known, the suffixes of
  // [h] + r are matched with those of r, and the lemma verifies.
  lemma R1_cons(h: char, r: seq<char>)
    requires RAhead(r) && (h == 'R' || CountR(r) > 0)
    ensures RAhead([h] + r)
  {
    // ? assert ([h] + r)[0] == h;
    // ? assert CountR([h] + r) == (if h == 'R' then 1 else 0) + CountR(r);
    // ? assert forall i :: 1 <= i < |r| + 1 ==> ([h] + r)[i + 1..] == r[i..];
    // ? assert |r| > 0 ==> ([h] + r)[1] == 'R' || CountR(([h] + r)[2..]) > 0;
    assert ([h] + r)[1..] == r;   // ◀ R1
  }

  // R2 · a more general lemma, used at one instance, changes the GOAL: the statement you want
  // (here, from start 0) is not one an induction can prove, because Walk(0, w) unfolds to a
  // walk from Step(0, w[0]), and a hypothesis about walks from 0 says nothing about it (the
  // probe: that induction, written out, fails). So prove the statement for every start p
  // (R2_gen, whose recursive call moves the start), then the wanted one is the call at p = 0.
  lemma {:induction false} R2_gen(p: int, w: seq<char>)
    ensures Walk(p, w) == p + 2 * CountR(w) - |w|
    decreases |w|
  {
    if |w| > 0 {
      R2_gen(Step(p, w[0]), w[1..]);   // ◀ R2
    }
  }

  lemma R2_zero(w: seq<char>)
    ensures Walk(0, w) == 2 * CountR(w) - |w|
  {
    R2_gen(0, w);   // ◀ R2
  }
  // ? lemma {:induction false} R2_direct(w: seq<char>) ensures Walk(0, w) == 2 * CountR(w) - |w| { if |w| > 0 { R2_direct(w[1..]); } }

  // R3 (recap of M097's R3) · `forall t | t in T ensures G(t) { … }` changes the CONTEXT: it proves
  // G(t) for an arbitrary t in T, and afterwards `forall t :: t in T ==> G(t)` is known, which is
  // what Same(..., T) unfolds to. Its body may split cases and assert the fact a hypothesis needs.
  // Here the requires is about the set T - {u}, and the verifier uses it at a slot t only once the
  // proof mentions `t in T - {u}` or Rd(b1, t). Reading slot t of Wr(b1, u, n) unfolds to a field
  // of b1, never to Rd(b1, t), so on its own the goal at t is not known (first probe). The step
  // names the membership for t != u. Mentioning Rd(b1, t) works too (second probe).
  lemma R3_write(b1: Box, b2: Box, T: set<Slot>, u: Slot, n: int)
    requires Same(b1, b2, T - {u})
    ensures Same(Wr(b1, u, n), Wr(b2, u, n), T)
  {
    forall t | t in T ensures Rd(Wr(b1, u, n), t) == Rd(Wr(b2, u, n), t) {
      // ? assert Rd(Wr(b1, u, n), t) == Rd(Wr(b2, u, n), t);
      // ? assert t != u ==> Rd(b1, t) == Rd(b2, t);
      if t != u { assert t in T - {u}; }   // ◀ R3
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 on two DIFFERENT programs. A box program is a sequence of Put(t, n): write the
  // constant n into slot t. Go(ops, b) runs it front first. Strip(ops, T) deletes every Put to a
  // slot outside T (the watched slots). Claim: from the same box, Strip(ops, T) and ops end
  // agreeing on T. Induction with the same box on both sides fails after one deleted Put: one
  // run wrote the slot, the other did not. So generalize (R2) to two boxes that agree on T, and
  // give each recursive call the two NEW boxes: (Wr(b1, ..), Wr(b2, ..)) when the Put is kept,
  // (b1, Wr(b2, ..)) when it is deleted. The claim is then the call with b, b. R3 is not needed
  // here (the probe): the hypothesis and the goal are about the same set T, so the goal at a
  // slot t already mentions `t in T`. When the two sets differ, R3 supplies the link.
  datatype Op = Put(t: Slot, n: int)

  function Go(ops: seq<Op>, b: Box): Box {
    if |ops| == 0 then b else Go(ops[1..], Wr(b, ops[0].t, ops[0].n))
  }

  function Strip(ops: seq<Op>, T: set<Slot>): seq<Op> {
    if |ops| == 0 then []
    else if ops[0].t in T then [ops[0]] + Strip(ops[1..], T)
    else Strip(ops[1..], T)
  }

  lemma {:induction false} W1_sim(ops: seq<Op>, T: set<Slot>, b1: Box, b2: Box)
    requires Same(b1, b2, T)
    ensures Same(Go(Strip(ops, T), b1), Go(ops, b2), T)
  {
    if |ops| > 0 {
      var o := ops[0];
      if o.t in T {
        // ? assert Same(Wr(b1, o.t, o.n), Wr(b2, o.t, o.n), T);
        W1_sim(ops[1..], T, Wr(b1, o.t, o.n), Wr(b2, o.t, o.n));   // ◀ W1
      } else {
        W1_sim(ops[1..], T, b1, Wr(b2, o.t, o.n));                 // ◀ W1
      }
    }
  }

  lemma W1_strip(ops: seq<Op>, T: set<Slot>, b: Box)
    ensures Same(Go(Strip(ops, T), b), Go(ops, b), T)
  {
    W1_sim(ops, T, b, b);   // ◀ W1
  }
}
