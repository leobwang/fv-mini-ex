/* Guide for H130 (Race-free phases are order-independent (GPUVerify reduction)).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/19_gpu_kernels/H130_race_free_phase_reduction/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H130` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on a notice board (no Phase, no RunSeq, no RunSync).
Assumed: Dafny basics (lemmas, datatypes, sets and set comprehensions, sequences and slices,
recursive functions, `forall` statements, lambdas and function types such as `int -> int`).
*/
module H130Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // (1) M223's race stand-in. N = 90 workers. An Op is (who, cell, store): which worker, which
  // cell, a store or a load. Two Ops Clash when different workers touch the same cell and at
  // least one stores; a set of Ops is Clean when no two of them clash. In OneStep(k), worker t
  // stores into Lo(k, t) and loads Hi(k, t); both are opaque (their bodies are never needed).
  const N: int := 90

  datatype Op = Op(who: int, cell: int, store: bool)

  predicate Clash(x: Op, y: Op) { x.who != y.who && x.cell == y.cell && (x.store || y.store) }

  ghost predicate Clean(ops: set<Op>) { forall x, y :: x in ops && y in ops ==> !Clash(x, y) }

  opaque function Lo(k: int, t: int): int { 3 * k * t }
  opaque function Hi(k: int, t: int): int { 3 * k * t + k }

  ghost function OneStep(k: int): set<Op> {
    (set t | 0 <= t < N && Hi(k, t) < N :: Op(t, Lo(k, t), true))
    + (set t | 0 <= t < N && Hi(k, t) < N :: Op(t, Hi(k, t), false))
  }

  // (2) A notice board b: seq<int>, one number per slot. Volunteers queue up in q (a seq<int> of
  // volunteer numbers) and go to the board one at a time, q[0] first. Volunteer v looks at slot
  // Look(v) = 2v and writes what it sees plus v into slot Slot(v) = 2v + 1. Post(b, q) is the
  // board after the whole queue. It peels off the LAST volunteer, like the exercise's RunSeq.
  function Look(v: int): int { 2 * v }
  function Slot(v: int): int { 2 * v + 1 }

  ghost predicate Fits(b: seq<int>, q: seq<int>) {
    forall i :: 0 <= i < |q| ==> 0 <= Look(q[i]) && Slot(q[i]) < |b|
  }

  ghost function Post(b: seq<int>, q: seq<int>): seq<int>
    requires Fits(b, q)
    ensures |Post(b, q)| == |b|
    decreases |q|
  {
    if |q| == 0 then b
    else
      var cur := Post(b, q[..|q| - 1]);
      var v := q[|q| - 1];
      cur[Slot(v) := cur[Look(v)] + v]
  }

  // (3) Copies and pickers. Same(x, y, A): the boards x and y agree on the slots in A.
  // ReadsOnly(g, A): the function g on boards gives the same answer on any two boards that agree
  // on A. Its quantifier has an explicit trigger: it is used only where a term Same(x, y, A)
  // appears. Pick(f, n, x): a volunteer v in 0..n-1 with f(v) == x, chosen with :|, or -1 if
  // there is none.
  ghost predicate Same(x: seq<int>, y: seq<int>, A: set<int>) {
    forall i :: i in A && 0 <= i < |x| && 0 <= i < |y| ==> x[i] == y[i]
  }

  ghost predicate ReadsOnly(g: seq<int> -> int, A: set<int>) {
    forall x, y {:trigger Same(x, y, A)} :: Same(x, y, A) ==> g(x) == g(y)
  }

  ghost function Pick(f: int -> int, n: int, x: int): int {
    if exists v :: 0 <= v < n && f(v) == x then (var v :| 0 <= v < n && f(v) == x; v) else -1
  }

  // ==== Part R ===============================================================================

  // R1 · `assert Op(t, Lo(k, t), true) in OneStep(k);` changes the CONTEXT. Clean(OneStep(k)) is
  // a fact about every pair of members, and the verifier uses it only at members it has seen.
  // Asserting that a particular Op is a member (a goal it proves from the comprehension, with t
  // as the witness) puts that Op into the proof; with two such Ops named, Clean says they do not
  // clash, which here gives an address fact with no arithmetic at all. The member must be
  // written with the same terms as the comprehension: Lo(k, t), not its body.
  lemma R1_witness(k: int, t: int, u: int)
    requires Clean(OneStep(k))
    requires 0 <= t < N && 0 <= u < N && t != u && Hi(k, t) < N && Hi(k, u) < N
    ensures Lo(k, t) != Hi(k, u)
  {
    // ? assert Op(t, 3 * k * t, true) in OneStep(k);
    assert Op(t, Lo(k, t), true) in OneStep(k);    // ◀ R1
    assert Op(u, Hi(k, u), false) in OneStep(k);   // ◀ R1
  }

  // R2 · `{:induction false}` with a recursive call `L(.., q[..|q| - 1], ..);` changes the
  // CONTEXT. With automatic induction off, the lemma's own ensures for a shorter queue is not
  // assumed; the recursive call on the queue without its last volunteer brings it in (the
  // induction hypothesis), and Post(b, q) unfolds to exactly that shorter queue. Here: a slot
  // nobody in q writes keeps its value.
  lemma {:induction false} R2_untouched(b: seq<int>, q: seq<int>, a: int)
    requires Fits(b, q) && 0 <= a < |b|
    requires forall i :: 0 <= i < |q| ==> Slot(q[i]) != a
    ensures Post(b, q)[a] == b[a]
    decreases |q|
  {
    if |q| > 0 {
      // ? assert Post(b, q[..|q| - 1])[a] == b[a];
      R2_untouched(b, q[..|q| - 1], a);           // ◀ R2
    }
  }

  // R3 · `assert q[..k][..k - 1] == q[..k - 1];` changes the CONTEXT. Post(b, q[..k]) unfolds to
  // Post(b, q[..k][..k - 1]), a prefix of a prefix; the verifier does not see by itself that this
  // is q[..k - 1]. The assert compares the two element by element (extensionality), and then the
  // unfolded term and every fact about Post(b, q[..k - 1]) line up.
  lemma R3_prefix(b: seq<int>, q: seq<int>, k: int)
    requires Fits(b, q) && 0 < k <= |q|
    ensures Post(b, q[..k]) == Post(b, q[..k - 1])[Slot(q[k - 1]) := Post(b, q[..k - 1])[Look(q[k - 1])] + q[k - 1]]
  {
    assert q[..k][..k - 1] == q[..k - 1];         // ◀ R3
  }

  // R4 · `assert Same(x, y, A);` changes the CONTEXT. ReadsOnly(g, A) is a forall whose trigger is
  // Same(x, y, A): it is used only at boards x, y for which that term appears in the proof.
  // Knowing x and y agree slot by slot is not enough; the assert names the term (and proves it,
  // a goal of its own), and then g(x) == g(y) follows.
  lemma R4_fire(g: seq<int> -> int, x: seq<int>, y: seq<int>)
    requires ReadsOnly(g, {0, 1})
    requires |x| == 4 && |y| == 4 && x[0] == y[0] && x[1] == y[1]
    ensures g(x) == g(y)
  {
    assert Same(x, y, {0, 1});                    // ◀ R4
  }

  // R5 · `var v :| P(v); e` in a ghost function changes the CONTEXT of every use. About the
  // chosen v the verifier knows P(v) and nothing else: which v it is, when several qualify, is
  // unknown. A uniqueness fact (here: f is one-to-one on 0..n-1) pins it to the v you have.
  lemma R5_choice(f: int -> int, n: int, v: int)
    requires 0 <= v < n
    requires forall v1, v2 :: 0 <= v1 < n && 0 <= v2 < n && f(v1) == f(v2) ==> v1 == v2   // ◀ R5
    ensures Pick(f, n, f(v)) == v
  {
    // ? assert 0 <= Pick(f, n, f(v)) < n;
    // ? assert f(Pick(f, n, f(v))) == f(v);
  }

  // R6 · `if i :| P(i) { A } else { B }` changes the CONTEXT of each branch. In A, i is a fresh
  // name with P(i). In B, no value satisfies P: `forall i :: !P(i)` is known, which is often
  // exactly the requires of a frame lemma. (The lemma is not recursive, but Dafny's automatic
  // induction would still prove it on its own: {:induction false} keeps the experiment honest.)
  lemma {:induction false} R6_split(b: seq<int>, q: seq<int>, a: int)
    requires Fits(b, q) && 0 <= a < |b|
    ensures (exists i :: 0 <= i < |q| && Slot(q[i]) == a) || Post(b, q)[a] == b[a]
  {
    // ? R2_untouched(b, q, a);
    if i :| 0 <= i < |q| && Slot(q[i]) == a {
      // ? assert Slot(q[i]) == a;
    } else {
      // ? assert forall i :: 0 <= i < |q| ==> Slot(q[i]) != a;
      R2_untouched(b, q, a);                      // ◀ R6
    }
  }

  // R7 · `assert v in q;` changes the CONTEXT. `v in q` means some index j has q[j] == v, and
  // asserting it puts such a q[j] into the proof. A forall fact about every entry q[j] of the
  // queue then applies to v. The assert is also a goal: here "every volunteer below n is in q".
  lemma R7_member(b: seq<int>, q: seq<int>, n: int, v: int)
    requires Fits(b, q) && 0 <= v < n && Slot(v) < |b|
    requires forall u :: 0 <= u < n ==> u in q
    requires forall j :: 0 <= j < |q| ==> Post(b, q)[Slot(q[j])] == b[Look(q[j])] + q[j]
    ensures Post(b, q)[Slot(v)] == b[Look(v)] + v
  {
    assert v in q;                                // ◀ R7
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: after the first k volunteers, each of them has posted what it saw on the
  // ORIGINAL board plus its number. Induction on k: the recursive call at k - 1, the prefix step
  // (R3), and the fact that the last volunteer's Look slot is even, so nobody wrote it (R2).
  // Earlier posts survive the new write by themselves: Slot(v) == Slot(w) only when v == w, and
  // then the value is the same. No step.
  lemma {:induction false} W1_posted(b: seq<int>, q: seq<int>, k: int)
    requires Fits(b, q) && 0 <= k <= |q|
    ensures forall j :: 0 <= j < k ==> Post(b, q[..k])[Slot(q[j])] == b[Look(q[j])] + q[j]
    decreases k
  {
    if k > 0 {
      W1_posted(b, q, k - 1);                     // ◀ W1
      assert q[..k][..k - 1] == q[..k - 1];       // ◀ W1
      R2_untouched(b, q[..k - 1], Look(q[k - 1]));   // ◀ W1
    }
  }
}
