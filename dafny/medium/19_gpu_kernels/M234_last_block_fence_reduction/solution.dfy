// M234 | Last-block-done reduction needs a threadfence | 10-15 min | lemma, recursive function, induction, forall statement, sequence extensionality, witness, exists, permutation, atomicInc, __threadfence, CUDA reduction
// GOAL
//   A single-pass sum over a grid of G >= 1 blocks (the CUDA Programming Guide's
//   __threadfence() example, also the CUDA sample threadFenceReduction). Block b stores its
//   partial sum partial[b] in global memory; then its thread 0 runs __threadfence() and takes a
//   ticket with atomicInc (an indivisible read-and-increment: the k-th call, counting from 0,
//   returns k; count starts at 0, and atomicInc(&count, gridDim.x) wraps to 0 only once count
//   has reached gridDim.x, which these G calls never see). The block that draws ticket G - 1 is
//   the last one done, and it adds up all G slots. The atomics run in an arbitrary order:
//   order[k] is the block that drew ticket k, IsPerm(order, G) says order lists each of
//   0 .. G - 1 exactly once, Ticket(order, b) is b's position in order, and
//   Last(order) = order[G - 1]. Visibility is a frozen toy rule, not the PTX memory model: with
//   the fence, a reader block r is guaranteed block b's partial when b == r or b's ticket is
//   below r's; without the fence, only its own. A slot that is not guaranteed may still show
//   its pre-kernel value stale[b]. view[b] says whether the reader got the new value, Allowed
//   says the view honours the rule, Seen(partial, stale, view) is what the reader reads, and
//   Sum adds up a sequence. Prove (a) OneLast: the block with ticket G - 1 is exactly
//   Last(order); (b) FenceSum: with the fence, every allowed view of Last(order) sums to
//   Sum(partial); (c) NoFenceFails: without it, some launch has an allowed view with a wrong
//   total (WrongTotal). The in-block reduction that produces each partial is not modeled (no
//   threads, no phases); only the hand-off between blocks is. CUDA subset: __threadfence,
//   atomicInc, __syncthreads. Values are int.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// order[k] is the block whose atomicInc returned k: each of 0 .. n - 1 exactly once.
predicate IsPerm(order: seq<int>, n: int) {
  |order| == n
  && (forall k :: 0 <= k < n ==> 0 <= order[k] < n)
  && (forall i, j :: 0 <= i < j < n ==> order[i] != order[j])
  && (forall t :: 0 <= t < n ==> t in order)
}

function Sum(a: seq<int>): int { if |a| == 0 then 0 else Sum(a[..|a| - 1]) + a[|a| - 1] }

// CUDA C++ Programming Guide, memory fence functions (the sum kernel); CUDA sample
// threadFenceReduction does the same:
//   result[blockIdx.x] = partialSum;                         -> partial[b]
//   __threadfence();                                         -> fence == true in Visible
//   unsigned int value = atomicInc(&count, gridDim.x);       -> Ticket(order, b)
//   isLastBlockDone = (value == (gridDim.x - 1));            -> Ticket(order, b) == G - 1
//   __syncthreads();  if (isLastBlockDone) ... sums result[0 .. gridDim.x - 1]
//                                                            -> Sum(Seen(partial, stale, view))
function Ticket(order: seq<int>, b: int): int
  requires b in order
{
  if order[0] == b then 0 else 1 + Ticket(order[1..], b)
}

function Last(order: seq<int>): int
  requires |order| >= 1
{
  order[|order| - 1]
}

// The toy visibility rule: reader block r is guaranteed block b's partial.
predicate Visible(order: seq<int>, b: int, r: int, fence: bool)
  requires b in order && r in order
{
  b == r || (fence && Ticket(order, b) < Ticket(order, r))
}

// view[b]: reader r got partial[b] (true) or the stale value (false). Guaranteed slots are true.
ghost predicate Allowed(order: seq<int>, view: seq<bool>, r: int, fence: bool)
  requires IsPerm(order, |view|) && 0 <= r < |view|
{
  forall b :: 0 <= b < |view| && Visible(order, b, r, fence) ==> view[b]
}

// What the reader reads in slot b.
function Seen(partial: seq<int>, stale: seq<int>, view: seq<bool>): seq<int>
  requires |partial| == |stale| == |view|
{
  seq(|view|, b requires 0 <= b < |view| => if view[b] then partial[b] else stale[b])
}
// END SPEC

lemma TicketOk(order: seq<int>, b: int)
  requires b in order
  ensures 0 <= Ticket(order, b) < |order| && order[Ticket(order, b)] == b
{
  if order[0] != b { TicketOk(order[1..], b); }
}

/* SKELETON · OneLast
  Ticket is a recursive search with no ensures: the verifier unfolds it about two levels and
  knows nothing else about its value. Give it the facts once, as a helper lemma of your own
  (outside the spec regions).
  1. Helper: for b in order, Ticket(order, b) is an index of order (0 <= it < |order|) and
     order holds b there. Induction on order: when order[0] != b, call the helper on
     order[1..]. (Without {:induction false} on your helper, Dafny does this induction by
     itself, so even an empty body verifies; the call writes it out.)                           R1
  2. In OneLast: call the helper at b. Both directions follow by themselves: ==> because
     order[G - 1] is then b; <== because order has no repeats, and order holds b both at
     Ticket(order, b) and at G - 1.                                                             R2
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The stub's
  empty body: "a postcondition could not be proved on this return path" (related location:
  the ensures). Your helper marked {:induction false} without the recursive call: the same
  error on the helper's ensures.
*/

// BEGIN SPEC
lemma OneLast(order: seq<int>, G: int, b: int)
  requires G >= 1 && IsPerm(order, G) && 0 <= b < G
  ensures Ticket(order, b) == G - 1 <==> b == Last(order)
// END SPEC
{
  TicketOk(order, b);
}

/* SKELETON · FenceSum
  The reader is Last(order). With the fence, Allowed makes view[b] true wherever b's ticket is
  below Last(order)'s, and at Last(order) itself. Show that this is every slot, then the sum is
  a sequence equation.
  1. Every slot was read fresh: for every block b < G, view[b]. A forall statement over b,
     with the step-1 helper at b inside its body, and the helper at Last(order) inside the body
     or just before the forall: then Last(order)'s ticket is G - 1, and any other block's ticket
     is below G and not G - 1. OneLast alone does not do it: it says whether a ticket is G - 1,
     not that the others are below it.                                                      R3, W1
  2. One extensionality step: Seen(partial, stale, view) is partial.                        R4, W1
  Checkpoints. The stub's empty body, or step 1 without step 2: "a postcondition could not be
  proved on this return path" (related location: the ensures). Step 2 without step 1:
  "assertion might not hold" on the step-2 assert. Step 1 with the helper only at b, or with
  OneLast at b and at Last(order) in place of the helper: "possible violation of postcondition
  of forall statement".
*/

// BEGIN SPEC
lemma FenceSum(G: int, order: seq<int>, partial: seq<int>, stale: seq<int>, view: seq<bool>)
  requires G >= 1 && IsPerm(order, G)
  requires |partial| == G && |stale| == G && |view| == G
  requires Allowed(order, view, Last(order), true)
  ensures Sum(Seen(partial, stale, view)) == Sum(partial)
// END SPEC
{
  // WHY: the helper at Last(order) gives its ticket G - 1, and at b gives a ticket below G; the
  // iff of OneLast alone would leave "below G - 1" unproved.
  forall b | 0 <= b < G ensures view[b] { TicketOk(order, b); TicketOk(order, Last(order)); }
  assert Seen(partial, stale, view) == partial;
}

/* SKELETON · NoFenceFails
  Without the fence, Last(order) is guaranteed only its own slot; every other slot may be stale.
  One concrete launch is enough.
  1. Choose the smallest launch where that matters: how many blocks, which order, which view
     (true at Last(order)), and partials that differ from the stale values. Then assert
     WrongTotal at those values, written as literals, in one line. The verifier evaluates
     IsPerm, Ticket, Allowed, Seen and Sum on literals by itself.                               R5
  Checkpoints. The stub's empty body: "a postcondition could not be proved on this return
  path" (related location: the exists). A witness with G = 1: "assertion might not hold"
  (related location: the Sum line of WrongTotal); one block reads only its own slot, which is
  always fresh. Asserting each conjunct of WrongTotal separately instead of WrongTotal itself:
  every assert verifies, and the postcondition error stays.
*/

// BEGIN SPEC
// A launch without the fence where Last(order) has an allowed view with the wrong total.
ghost predicate WrongTotal(G: int, order: seq<int>, partial: seq<int>, stale: seq<int>, view: seq<bool>) {
  G >= 1 && IsPerm(order, G) && |partial| == G && |stale| == G && |view| == G
  && Allowed(order, view, Last(order), false)
  && Sum(Seen(partial, stale, view)) != Sum(partial)
}

lemma NoFenceFails()
  ensures exists G, order, partial, stale, view :: WrongTotal(G, order, partial, stale, view)
// END SPEC
{
  assert WrongTotal(2, [0, 1], [1, 1], [0, 0], [false, true]);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Ticket has no ensures, so first prove once, by induction, what it returns: an index of order
    that holds b (R1). Everything about tickets then comes from calling that helper (R2, R3).
    FenceSum is W1's shape; NoFenceFails is one witness (R5).
H2. OneLast: the helper at b. FenceSum: a forall statement over b < G with the helper at b and
    at Last(order) in its body, then a sequence equation for Seen (R3, R4, as in W1).
    NoFenceFails: the smallest G that can go wrong; the reader's own slot is fresh, and one
    other slot is stale, with a stale value that differs from its partial.
H3. The helper's statement (call it TicketOk), proved by the recursive call on order[1..]:
      lemma TicketOk(order: seq<int>, b: int)
        requires b in order
        ensures 0 <= Ticket(order, b) < |order| && order[Ticket(order, b)] == b
    step 1 of FenceSum:
      forall b | 0 <= b < G ensures view[b] { TicketOk(order, b); TicketOk(order, Last(order)); }
    and the witness of NoFenceFails (block 1 draws the last ticket, block 0's slot is stale):
      assert WrongTotal(2, [0, 1], [1, 1], [0, 0], [false, true]);
*/
