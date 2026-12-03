// M107 | Functional queue | 12-18 min | abstraction function, data invariant
// GOAL
//   A queue as two seqs: pop from front, push onto back (stored reversed). Implement the
//   operations so they keep the queue well formed (Valid) and act on its meaning (Model, the
//   queue as one seq) like a FIFO queue (first in, first out: Pop removes the oldest element).
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Push
  The queue's meaning is Model(q) = q.front + Rev(q.back): back holds the newest element first.
  Valid(q) says front is empty only if the whole queue is, so the head is always front's first.
  1. A case split on whether the queue is empty (q.front == []; by Valid, back is then [] too). R3
  2. Empty: x must go into front, not back, or the result breaks Valid.                         R3
  3. Otherwise: put x at the newest end of back with a datatype update; front is unchanged.   R1
     The Model half then holds by itself: the verifier unfolds Rev one level on the new back.
  Checkpoints. Step 3 alone, without the case split: one error, "a postcondition could not be
  proved on this return path", related locations Valid(Push(q, x)) and Valid's `q.back == []`.
  The empty case written as an update of back only: the same error, on that branch. x appended
  at the wrong end of back (q.back + [x]): the same error, on the Model half `==`.
*/

// BEGIN SPEC
datatype Queue = Queue(front: seq<int>, back: seq<int>)

function Rev(s: seq<int>): seq<int> { if |s| == 0 then [] else Rev(s[1..]) + [s[0]] }

function Model(q: Queue): seq<int> { q.front + Rev(q.back) }

predicate Valid(q: Queue) { q.front == [] ==> q.back == [] }

function Push(q: Queue, x: int): Queue
  requires Valid(q)
  ensures Valid(Push(q, x)) && Model(Push(q, x)) == Model(q) + [x]
// END SPEC
{
  if q.front == [] then Queue([x], [])
  else q.(back := [x] + q.back)
}

/* SKELETON · Peek
  1. Valid and Model(q) != [] together say q.front is non-empty: if it were [], back would be []
     too, and the model empty. So the head of the queue is front's first element.               R2
  Checkpoint. Front's last element (q.front[|q.front| - 1]) instead: "a postcondition could not
  be proved on this return path", related location Peek(q) == Model(q)[0].
*/

// BEGIN SPEC
function Peek(q: Queue): int
  requires Valid(q) && Model(q) != []
  ensures Peek(q) == Model(q)[0]
// END SPEC
{
  q.front[0]
}

/* SKELETON · Pop
  1. A case split on whether front has more than one element.                                  R3
  2. Yes: drop front's first element with a datatype update; back is unchanged, and front
     stays non-empty, so Valid holds.                                                         R1
  3. No (front is exactly its head): the rest of the queue is Rev(q.back). Make it the new
     front, with an empty back, so Valid holds again.                                         R3
  4. Not needed here: a length fact from a lemma called inline before step 3's result (R4),
     e.g. `lemma RevLength(s: seq<int>) ensures |Rev(s)| == |s| {}` and `RevLength(q.back);`.
     Measured: Pop verifies without it.
  Checkpoints. Step 2 in every case: "a postcondition could not be proved on this return path",
  related locations Valid(Pop(q)) and Valid's `q.back == []`. Step 3 with q.back instead of
  Rev(q.back): the same error, related location the Model half `==`.
*/

// BEGIN SPEC
function Pop(q: Queue): Queue
  requires Valid(q) && Model(q) != []
  ensures Valid(Pop(q)) && Model(Pop(q)) == Model(q)[1..]
// END SPEC
{
  if |q.front| > 1 then q.(front := q.front[1..])
  else
    RevLength(q.back);
    Queue(Rev(q.back), [])
}

lemma RevLength(s: seq<int>)
  ensures |Rev(s)| == |s|
{}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Push and Pop each need one case split (R3) that keeps Valid. Peek needs none: what do Valid
    and Model(q) != [] together say about q.front (R2)?
H2. Push: an empty queue takes x into front; otherwise update back (R1). Peek: front's first
    element. Pop: if front still has an element after dropping its head, drop it with an update
    (R1); when front is a single element, the rest of the queue is Rev(q.back), so it becomes the
    new front (the same shape as W1's borrow). No length lemma for Rev (R4) is needed here.
H3. Push: if q.front == [] then Queue([x], []) else q.(back := [x] + q.back)
    Pop:  if |q.front| > 1 then q.(front := q.front[1..]) else Queue(Rev(q.back), [])
*/
