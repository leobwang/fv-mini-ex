/* Guide for M257 (Extent map insert with merge).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/21_file_systems/M257_extent_insert_merge/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M257` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no extents, no block maps).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, sequences and slices, datatypes,
`if`, `forall` and `exists`).
*/
module M257Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A print queue: a sequence of jobs, each with an owner and a number of pages.
  datatype Job = Job(owner: int, pages: nat)

  // Has(q, o): some job in q belongs to owner o.
  ghost predicate Has(q: seq<Job>, o: int) {
    exists i: nat :: i < |q| && q[i].owner == o
  }

  // Count(q, o2): how many jobs of q belong to o2, peeled from the FRONT.
  function Count(q: seq<Job>, o2: int): nat {
    if |q| == 0 then 0 else (if q[0].owner == o2 then 1 else 0) + Count(q[1..], o2)
  }

  // Drop(q, o): q without any job of o. No requires: it recurses down the whole queue.
  function Drop(q: seq<Job>, o: int): seq<Job> {
    if |q| == 0 then []
    else if q[0].owner == o then Drop(q[1..], o)
    else [q[0]] + Drop(q[1..], o)
  }

  // Cancel(q, o): q without o's FIRST job. It needs a job of o, and it stops at that job: the
  // rest of the queue is kept as it is, with no recursive call.
  function Cancel(q: seq<Job>, o: int): seq<Job>
    requires Has(q, o)
  {
    if q[0].owner == o then q[1..] else [q[0]] + Cancel(q[1..], o)
  }

  // ==== Part R ===============================================================================

  // R1 · a `requires` on a recursive function changes the GOAL LIST: every recursive call
  // R1_wait(q[1..], o) must meet the requires at its own arguments, proved from the requires and
  // the conditions of the branch the call sits in. The requires is also known in the body: an
  // owner with a job means q is not empty, so q[0] is defined (first probe). In the else branch
  // the verifier knows q[0] is not o's, so o's job is in q[1..] (second probe). The case where
  // the call's requires could fail (o's job is q[0], so q[1..] may have none) is answered without
  // a recursive call: the stop case on the step line. R1_wait(q, o) is the number of pages printed
  // before o's first job starts.
  function R1_wait(q: seq<Job>, o: int): nat
    requires Has(q, o)
  {
    // ? assert |q| > 0;
    if q[0].owner == o then 0 else    // ◀ R1
    // ? assert q[0].owner != o && Has(q[1..], o);
    q[0].pages + R1_wait(q[1..], o)
  }

  // R2 · a recursive lemma call `R2_drop(q[1..], o);` in an {:induction false} lemma changes the
  // CONTEXT: the lemma's ensures at q[1..] becomes known (the induction hypothesis). When that
  // ensures is a `forall o2 ::`, so is the hypothesis, and the verifier uses it at every o2 it
  // needs (the second probe picks one). With it, Count and Drop unfold one job by themselves on
  // each branch. {:induction false} turns off Dafny's automatic induction, which would otherwise
  // supply this call by itself (and the step would teach nothing).
  lemma {:induction false} R2_drop(q: seq<Job>, o: int)
    ensures forall o2: int :: Count(Drop(q, o), o2) == if o2 == o then 0 else Count(q, o2)
  {
    if |q| > 0 {
      // ? assert Count(Drop(q[1..], o), o) == 0;
      R2_drop(q[1..], o);   // ◀ R2
      // ? assert Count(Drop(q[1..], o), o + 1) == Count(q[1..], o + 1);
    }
  }

  // R3 · an early `return;` in a lemma changes the GOAL LIST: on that path every ensures is a goal
  // right there, and the code after it knows the test was false. Here the requires is an
  // `exists`: some job of o. If it is q[0], Cancel stops there and the goal needs no step, so the
  // lemma returns. After the return q[0] is not o's, so o's job is further on, and the verifier
  // finds that witness in q[1..] (one index lower) by itself: the recursive call's requires holds
  // (second probe). Without the return, the call would need a job of o in q[1..] even when o's
  // only job is q[0]. Naming the witness is possible too (third probe), but not needed.
  lemma {:induction false} R3_shorter(q: seq<Job>, o: int)
    requires Has(q, o)
    ensures |Cancel(q, o)| == |q| - 1
  {
    // ? assert q[0].owner != o;
    if q[0].owner == o { return; }   // ◀ R3
    // ? assert Has(q[1..], o);
    // ? var k: nat :| k < |q| && q[k].owner == o;
    R3_shorter(q[1..], o);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: cancelling o's first job lowers o's count by one and leaves every other
  // owner's count alone, stated for every owner o2 at once (R2's forall). Cancel needs a job of o
  // and stops at it (R1), so the recursive call goes only where Cancel itself recurses: q[0] is
  // not o's (R3). Here the test guards the call instead of returning early; both forms work.
  lemma {:induction false} W1_cancel(q: seq<Job>, o: int)
    requires Has(q, o)
    ensures forall o2: int :: Count(Cancel(q, o), o2) + (if o2 == o then 1 else 0) == Count(q, o2)
  {
    if q[0].owner != o {
      W1_cancel(q[1..], o);   // ◀ W1
    }
    // ? assert Count(Cancel(q, o), o) + 1 == Count(q, o);
  }
}
