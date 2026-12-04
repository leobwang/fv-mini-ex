// H062 | Merging timestamped event streams | 45-90 min | greatest lemma, case split, induction on a position, exists witness, lexicographic decreases, bounded response
// GOAL
//   A stream processor (Kafka, Flink) merges two partitions of events by timestamp. A partition
//   is a Stream<int> of timestamps: a codatatype value Cons(head, tail) that never ends, and
//   Nth(s, n) is the value at position n (head at 0). Merge(a, b) is the two-way step of a k-way
//   merge: it emits the smaller head tagged with its partition, as an Ev (FromA(t) or FromB(t),
//   with t its .ts), and advances that partition; on a tie a goes first. Sorted(s): every
//   timestamp is <= the next one. Incr(s): every timestamp is < the next one, so no two events
//   of the partition share a timestamp, and FromA(Nth(a, i)) is event i of a and no other event.
//   InOrder(s): the timestamps of a tagged stream never go down. Bound(a, b, i) is a position:
//   i (the events of a before event i), plus Nth(a, i) - b.head + 1 when Nth(a, i) >= b.head. At
//   most Nth(a, i) - b.head events of b come before event i of a; the + 1 is there for
//   CompleteB, where a tie puts a's event first.
//   Prove four lemmas. MergeSorted: merging two sorted partitions gives an InOrder stream.
//   NoInvent: every output is FromA of an event of a or FromB of an event of b. CompleteA: if
//   both partitions are Incr, event i of a comes out, as FromA(Nth(a, i)), at some position
//   n <= Bound(a, b, i), so no event of a is starved; the bound is explicit, never "eventually".
//   CompleteB: the same for event j of b, as FromB(Nth(b, j)), by position Bound(b, a, j).
//   Every lemma carries {:induction false}, which turns off Dafny's automatic induction and
//   coinduction (it would prove MergeSorted with an empty body), so each recursive call is
//   yours. CompleteA and CompleteB need a termination measure: write a `decreases` line between
//   their frozen header and the body, and nothing else there. The frozen lemma Clients calls all
//   four lemmas at arbitrary arguments under exactly their stated premises, so a `requires`
//   added in that slot fails there ("a precondition for this call could not be proved").
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
codatatype Stream<T> = Cons(head: T, tail: Stream<T>)

function Nth<T>(s: Stream<T>, n: nat): T
{
  if n == 0 then s.head else Nth(s.tail, n - 1)
}

datatype Ev = FromA(ts: int) | FromB(ts: int)

function Merge(a: Stream<int>, b: Stream<int>): Stream<Ev>
{
  if a.head <= b.head then Cons(FromA(a.head), Merge(a.tail, b)) else Cons(FromB(b.head), Merge(a, b.tail))
}

greatest predicate Sorted(s: Stream<int>)
{
  s.head <= s.tail.head && Sorted(s.tail)
}

greatest predicate Incr(s: Stream<int>)
{
  s.head < s.tail.head && Incr(s.tail)
}

greatest predicate InOrder(s: Stream<Ev>)
{
  s.head.ts <= s.tail.head.ts && InOrder(s.tail)
}

function Bound(a: Stream<int>, b: Stream<int>, i: nat): int
{
  i + (if Nth(a, i) >= b.head then Nth(a, i) - b.head + 1 else 0)
}
// END SPEC

/* SKELETON · MergeSorted
  1. InOrder unfolds once. The head part, Merge(a, b).head.ts <= Merge(a, b).tail.head.ts, the
     verifier proves by itself: it unfolds Merge two levels, and Sorted(a), Sorted(b) one level.
     What is left is InOrder of the tail.                                                     R1
  2. The tail is Merge again, at a next state that depends on which head was emitted. Split on
     Merge's own test and, in each branch, call the lemma at that branch's next state: the two
     streams the tail merges. No decreases clause.                                           R1
  Checkpoints. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", with the related locations the ensures and "this proposition could not be
  proved" at InOrder(s.tail) in the predicate's body. A call in one branch only: the same error,
  reported at the branch without the call. One call at the same arguments (a, b), or at
  (a.tail, b.tail): the same error.
*/

// BEGIN SPEC
greatest lemma {:induction false} MergeSorted(a: Stream<int>, b: Stream<int>)
  requires Sorted(a) && Sorted(b)
  ensures InOrder(Merge(a, b))
// END SPEC
{
  if a.head <= b.head {
    MergeSorted(a.tail, b);
  } else {
    MergeSorted(a, b.tail);
  }
}

/* SKELETON · NoInvent
  1. Induction on the position n (R2's shape, no greatest predicate needed). n == 0: the output
     is FromA(a.head) or FromB(b.head), that is FromA(Nth(a, 0)) or FromB(Nth(b, 0)). The
     `exists` goal needs that witness term written in an assert.                              R3
  2. n > 0: split on Merge's test, as in MergeSorted. In the a-branch, Nth(Merge(a, b), n) is
     Nth(Merge(a.tail, b), n - 1) (the verifier unfolds that by itself), so the call at
     (a.tail, b, n - 1) says: the value is FromA of an event of a.tail, or FromB of an event of
     b. The second half is already the goal's second half. The first needs its witness moved one
     position, from a.tail to a: that is the InTail milestone, called at a and the value's
     timestamp, Nth(Merge(a, b), n).ts.                                                    R2, R3
  3. The b-branch is the mirror image: the call at (a, b.tail, n - 1), then InTail at b.        R2
  4. InTail: inside `if exists i :: …`, take the witness with `var i :| …`, then assert the
     witness i + 1 for s.                                                                     R3
  Checkpoints. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", related location the ensures. Without the n == 0 assert, or without the
  recursive call or the InTail call of one branch: the same error, reported at that branch.
  InTail without its witness assert: the same error, in InTail, at `if exists`.
*/

// BEGIN SPEC
lemma {:induction false} NoInvent(a: Stream<int>, b: Stream<int>, n: nat)
  ensures (exists i: nat :: Nth(Merge(a, b), n) == FromA(Nth(a, i)))
       || (exists j: nat :: Nth(Merge(a, b), n) == FromB(Nth(b, j)))
// END SPEC
{
  if n == 0 {
    assert Nth(Merge(a, b), 0) == FromA(Nth(a, 0)) || Nth(Merge(a, b), 0) == FromB(Nth(b, 0));
  } else if a.head <= b.head {
    NoInvent(a.tail, b, n - 1);
    InTail(a, Nth(Merge(a, b), n).ts);
  } else {
    NoInvent(a, b.tail, n - 1);
    InTail(b, Nth(Merge(a, b), n).ts);
  }
}

/* SKELETON · CompleteA
  1. Split on Merge's test. a-branch (a.head <= b.head): FromA(a.head) comes out first. If
     i == 0 that is the event: witness position 0 (R3). Otherwise event i of a is event i - 1 of
     a.tail: call at (a.tail, b, i - 1).                                                   R2, R3
  2. b-branch: FromB(b.head) comes out and a is unchanged: call at (a, b.tail, i), with the
     SAME i.
  3. Termination. Write a decreases line between END SPEC and the body. It is a pair (R4, W1):
     first i, which the a-branch lowers; then an int that the b-branch lowers while i stays,
     the gap from b's head up to the event's timestamp Nth(a, i). It shrinks because b is
     strictly increasing (Incr(b) unfolds to b.head < b.tail.head).                           R4, W1
  4. In the b-branch that gap must be >= 0. There b.head < a.head, and a.head <= Nth(a, i)
     because a is increasing: that needs induction on i, the HeadLe milestone (R2's shape).
     Call it before the recursive call.                                                       R2, W1
  5. Each recursive call gives an `exists`: name its witness with `var n: nat :| …` (copy the
     call's ensures at its arguments), then assert the goal's witness n + 1:
     Nth(Merge(a, b), n + 1) == FromA(Nth(a, i)). The bound n + 1 <= Bound(a, b, i) then
     follows from the call's bound by itself.                                                 R3
  Checkpoints. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", related location the ensures. No decreases line: "cannot prove termination; try
  supplying a decreases clause" at the call CompleteA(a, b.tail, i). Only `decreases i`:
  "decreases clause might not decrease" at that call. Without the HeadLe call: "decreases
  expression at index 1 must be bounded below by 0" at that call, related location the
  decreases clause. Without a witness assert: the postcondition error, at that branch. Without
  a recursive call: the postcondition error and "cannot establish the existence of LHS values
  that satisfy the such-that predicate" at the `var n :|` after it.
*/

// BEGIN SPEC
lemma {:induction false} CompleteA(a: Stream<int>, b: Stream<int>, i: nat)
  requires Incr(a) && Incr(b)
  ensures exists n: nat :: n <= Bound(a, b, i) && Nth(Merge(a, b), n) == FromA(Nth(a, i))
// END SPEC
  decreases i, Nth(a, i) - b.head  // WHY: in the b-branch i stays and b's head climbs
{
  if a.head <= b.head {
    if i == 0 {
      assert Nth(Merge(a, b), 0) == FromA(Nth(a, 0));
    } else {
      CompleteA(a.tail, b, i - 1);
      var n: nat :| n <= Bound(a.tail, b, i - 1) && Nth(Merge(a.tail, b), n) == FromA(Nth(a.tail, i - 1));
      assert Nth(Merge(a, b), n + 1) == FromA(Nth(a, i));
    }
  } else {
    HeadLe(a, i);  // WHY: b.head < a.head <= Nth(a, i) keeps the second component >= 0
    CompleteA(a, b.tail, i);
    var n: nat :| n <= Bound(a, b.tail, i) && Nth(Merge(a, b.tail), n) == FromA(Nth(a, i));
    assert Nth(Merge(a, b), n + 1) == FromA(Nth(a, i));
  }
}

/* SKELETON · CompleteB
  1. CompleteA with the roles of a and b swapped: event j of b, the tag FromB, the bound
     Bound(b, a, j). The branches are Merge's, so they swap too: the branch where b's event can
     come out (j == 0, or the call at (a, b.tail, j - 1)) is now the else-branch, and the branch
     that keeps j and moves a (call at (a.tail, b, j)) is the then-branch, a.head <= b.head.  R2, R3
  2. The measure: j, then the gap from a's head up to Nth(b, j). It is >= 0 in the then-branch
     because a.head <= b.head <= Nth(b, j): HeadLe at b.                                     R4, W1
  3. Witnesses as in CompleteA: var n :| from each call, then the witness n + 1.               R3
  Checkpoints. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", related location the ensures. No decreases line: "cannot prove termination; try
  supplying a decreases clause" at the call CompleteB(a.tail, b, j). Without the HeadLe call:
  "decreases expression at index 1 must be bounded below by 0" at that call. Without the
  j == 0 assert: the postcondition error, at `if j == 0`.
*/

// BEGIN SPEC
lemma {:induction false} CompleteB(a: Stream<int>, b: Stream<int>, j: nat)
  requires Incr(a) && Incr(b)
  ensures exists n: nat :: n <= Bound(b, a, j) && Nth(Merge(a, b), n) == FromB(Nth(b, j))
// END SPEC
  decreases j, Nth(b, j) - a.head
{
  if a.head <= b.head {
    HeadLe(b, j);
    CompleteB(a.tail, b, j);
    var n: nat :| n <= Bound(b, a.tail, j) && Nth(Merge(a.tail, b), n) == FromB(Nth(b, j));
    assert Nth(Merge(a, b), n + 1) == FromB(Nth(b, j));
  } else {
    if j == 0 {
      assert Nth(Merge(a, b), 0) == FromB(Nth(b, 0));
    } else {
      CompleteB(a, b.tail, j - 1);
      var n: nat :| n <= Bound(b.tail, a, j - 1) && Nth(Merge(a, b.tail), n) == FromB(Nth(b.tail, j - 1));
      assert Nth(Merge(a, b), n + 1) == FromB(Nth(b, j));
    }
  }
}

// BEGIN SPEC
lemma Clients(a: Stream<int>, b: Stream<int>, n: nat)
{
  if Sorted(a) && Sorted(b) {
    MergeSorted(a, b);
  }
  NoInvent(a, b, n);
  if Incr(a) && Incr(b) {
    CompleteA(a, b, n);
    CompleteB(a, b, n);
  }
}
// END SPEC

// MILESTONE (optional: change or delete)
lemma {:induction false} HeadLe(s: Stream<int>, i: nat)
  requires Incr(s)
  ensures s.head <= Nth(s, i)
{
  if i > 0 {
    HeadLe(s.tail, i - 1);
  }
}

// MILESTONE (optional: change or delete)
lemma {:induction false} InTail(s: Stream<int>, x: int)
  ensures (exists i: nat :: x == Nth(s.tail, i)) ==> (exists i: nat :: x == Nth(s, i))
{
  if exists i: nat :: x == Nth(s.tail, i) {
    var i: nat :| x == Nth(s.tail, i);
    assert x == Nth(s, i + 1);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every lemma follows Merge's own test: one branch emits FromA(a.head) and moves a, the other
    emits FromB(b.head) and moves b (R1). MergeSorted is coinduction; the other three are
    inductions on a position, with an `exists` to name at each step (R2, R3). In CompleteA, the
    branch that emits b's head keeps i, so i alone cannot be the measure (R4).
H2. MergeSorted: one co-call per branch, at that branch's next state, like R1_tally. NoInvent:
    call at n - 1 on the branch's streams, then InTail on the stream that moved, at the output's
    .ts. CompleteA: the measure is i, then the gap from b.head to Nth(a, i), and HeadLe keeps the
    gap >= 0 where i stays (W1). Each call's witness n gives the witness n + 1. CompleteB: the
    mirror image.
H3. CompleteA:  decreases i, Nth(a, i) - b.head
      a-branch, i > 0:  CompleteA(a.tail, b, i - 1);
                        var n: nat :| n <= Bound(a.tail, b, i - 1) && Nth(Merge(a.tail, b), n) == FromA(Nth(a.tail, i - 1));
                        assert Nth(Merge(a, b), n + 1) == FromA(Nth(a, i));
      b-branch:         HeadLe(a, i); CompleteA(a, b.tail, i); then the same two lines.
    HeadLe: if i > 0 { HeadLe(s.tail, i - 1); }
    InTail: if exists i: nat :: x == Nth(s.tail, i) { var i: nat :| x == Nth(s.tail, i); assert x == Nth(s, i + 1); }
    NoInvent, a-branch: NoInvent(a.tail, b, n - 1); InTail(a, Nth(Merge(a, b), n).ts);
*/
