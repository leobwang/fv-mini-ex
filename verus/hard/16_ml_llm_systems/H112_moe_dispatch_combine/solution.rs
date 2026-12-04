// H112 | MoE dispatch and combine | 1-1.5 h | trait with an abstract spec fn, generic X: Experts, capacity buffer with a variable stride, nonlinear bound by a literal, nonlinear disjointness and division, assert forall with a lemma per index, Vec::set frame, loop isolation of callee ensures
// GOAL
//   A mixture-of-experts (MoE) layer with Switch Transformer top-1 routing and expert capacity,
//   as in M202: token t has hidden value x[t] (one i32 per token), the router sent it to expert
//   e[t] < ne, every expert takes at most c tokens per batch (its capacity), and rank(e, t) is
//   the number of earlier tokens t' < t with e[t'] == e[t]. Token t is kept when
//   rank(e, t) < c, and dropped otherwise. assigned(e, c, slot) is M202's postcondition: slot
//   has one entry per token, rank(e, t) for a kept token and u32::MAX for a dropped one. The
//   experts are abstract: a type X: Experts has a spec fn f(ex, v) and an exec fn apply whose
//   ensures says it returns f(ex, v). f(ex, v) is the layer's output for a token of value v sent
//   to expert ex, after the residual add: v + gate * E_ex(v) in a real layer, where E_ex is
//   expert ex's network and gate the router's weight.
//   1. dispatch: copy every kept token into the capacity buffer buf of ne*c entries, which is
//      expert-major: expert a owns buf[a*c .. a*c + c), and kept token t lands in its slot
//      e[t]*c + rank(e, t). (Empty slots hold padding; the spec says nothing about them.)
//   2. moe_layer: the GPU route. Assign the slots, dispatch, run every buffer entry k through
//      its expert k / c (padding included), then gather each kept token's result from its
//      slot. It returns the three arrays a training step saves for the backward pass: buf,
//      the expert outputs out, and the output y. A kept token's y[t] is out at its slot, which
//      is f(e[t], x[t]). A dropped token gets no expert output (0), so after the residual add
//      y[t] == x[t]. The ensures pin all three arrays, so every route has to dispatch, run the
//      expert pass and find each token's slot; a per-token loop over apply alone does not
//      meet them.
//   Model: one MoE layer on one batch, hidden size 1, router choices given, one thread. Bounds:
//   at most 2^16 tokens, ne <= 256 experts, 1 <= c <= 4096, so ne*c <= 2^20.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1, W2: one per construct, each an experiment
//   (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below have SKELETONs: the order in which those entries are used. The four
//   MILESTONEs above them are optional helpers that the SKELETONs use.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// An expert network, known only through its contract.
pub trait Experts {
    spec fn f(&self, ex: u32, v: i32) -> i32;

    fn apply(&self, ex: u32, v: i32) -> (r: i32)
        ensures
            r == self.f(ex, v),
    ;
}

spec fn count(s: Seq<u32>, x: u32) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        count(s.drop_last(), x) + if s.last() == x { 1nat } else { 0nat }
    }
}

spec fn rank(e: Seq<u32>, t: int) -> nat {
    count(e.subrange(0, t), e[t])
}

spec fn assigned(e: Seq<u32>, c: int, slot: Seq<u32>) -> bool {
    &&& slot.len() == e.len()
    &&& forall|t: int| 0 <= t < e.len() ==> if rank(e, t) < c {
            slot[t] == rank(e, t)
        } else {
            slot[t] == u32::MAX
        }
}
// END SPEC

// MILESTONE (optional: change or delete)
// M202's assign, with its postcondition written as assigned.
fn assign(e: &Vec<u32>, ne: u32, c: u32) -> (slot: Vec<u32>)
    requires
        e.len() <= 65536,
        ne <= 256,
        forall|t: int| 0 <= t < e.len() ==> e[t] < ne,
    ensures
        assigned(e@, c as int, slot@),
{
    let mut counts: Vec<u32> = vec![0u32; ne as usize];
    let mut slot: Vec<u32> = Vec::new();
    for t in 0..e.len()
        invariant
            e.len() <= 65536,
            forall|i: int| 0 <= i < e.len() ==> e[i] < ne,
            counts.len() == ne,
            forall|x: int| 0 <= x < ne ==> counts[x] == count(e@.subrange(0, t as int), x as u32),
            forall|x: int| 0 <= x < ne ==> counts[x] <= t,
            slot.len() == t,
            forall|i: int| 0 <= i < t ==> if rank(e@, i) < c {
                slot[i] == rank(e@, i)
            } else {
                slot[i] == u32::MAX
            },
    {
        assert(e@.subrange(0, t + 1).drop_last() =~= e@.subrange(0, t as int));
        let x = e[t] as usize;
        let r = counts[x];
        if r < c {
            slot.push(r);
        } else {
            slot.push(u32::MAX);
        }
        counts.set(x, r + 1);
    }
    slot
}

// MILESTONE (optional: change or delete)
// M202's helper: a longer prefix holds more copies of e[t1] than e[..t1].
proof fn lemma_count_grows(e: Seq<u32>, t1: int, k: int)
    requires
        0 <= t1 < k <= e.len(),
    ensures
        count(e.subrange(0, k), e[t1]) > count(e.subrange(0, t1), e[t1]),
    decreases k,
{
    assert(e.subrange(0, k).drop_last() =~= e.subrange(0, k - 1));
    if k > t1 + 1 {
        lemma_count_grows(e, t1, k - 1);
    }
}

// MILESTONE (optional: change or delete)
// Two kept tokens never share a slot of the buffer.
proof fn lemma_slot_injective(e: Seq<u32>, c: int, t1: int, t2: int)
    requires
        0 <= t1 < t2 < e.len(),
        rank(e, t1) < c,
        rank(e, t2) < c,
    ensures
        e[t1] * c + rank(e, t1) != e[t2] * c + rank(e, t2),
{
    if e[t1] == e[t2] {
        // WHY: same expert, so the slots differ exactly when the ranks do.
        lemma_count_grows(e, t1, t2);
    } else {
        // WHY: e[t1] != e[t2] is known only in this branch; nonlinear_arith sees only its requires.
        assert(e[t1] * c + rank(e, t1) != e[t2] * c + rank(e, t2)) by (nonlinear_arith)
            requires e[t1] != e[t2], 0 <= rank(e, t1) < c, 0 <= rank(e, t2) < c;
    }
}

// MILESTONE (optional: change or delete)
// The expert phase: every buffer entry k goes through its expert k / c (padding included).
fn expert_pass<X: Experts>(ex: &X, buf: &Vec<i32>, c: u32) -> (out: Vec<i32>)
    requires
        c >= 1,
    ensures
        out.len() == buf.len(),
        forall|k: int| 0 <= k < buf.len() ==> out[k] == ex.f((k / c as int) as u32, buf[k]),
{
    let mut out: Vec<i32> = Vec::new();
    for k in 0..buf.len()
        invariant
            c >= 1,
            out.len() == k,
            forall|j: int| 0 <= j < k ==> out[j] == ex.f((j / c as int) as u32, buf[j]),
    {
        out.push(ex.apply((k / c as usize) as u32, buf[k]));
    }
    out
}

/* SKELETON · dispatch
  1. The buffer: buf = vec![0i32; n] with n = ne as usize * c as usize (0 is the padding). A
     product of two variables overflows unless a nonlinear assert first bounds it by a literal.
                                                                                               R1
  2. One loop, for t in 0..e.len(). Invariants:
       the `requires` the body uses, restated (loop isolation): e.len() == x.len(), the bounds
         on ne and c, every e[i] < ne, and assigned(e@, c as int, slot@)
       buf.len() == ne * c
       every kept token before t is in its slot: the second ensures with e.len() replaced by t
  3. Body: r = slot[t]. When r < c the token is kept and r is rank(e@, t) (assigned says so;
     a dropped token has u32::MAX, which is >= c). Its slot s = e[t] * c + r in usize needs one
     nonlinear assert, a chain ending in a literal: s < ne * c (the index), and ne * c <=
     0x10_0000 (the overflow). Then buf.set(s, x[t]).                                          R1
  4. Still in the kept branch, the slots invariant at t + 1: an assert forall over every i < t + 1
     that is kept, "buf at i's slot is x[i]". For i == t it is the set itself; for i < t, call the
     milestone lemma_slot_injective(e@, c as int, i, t as int): i's slot is not s, so the set
     left it alone.                                                                        R3, W1
  Milestones (above). assign and lemma_count_grows are M202's: copy your solutions (assign's
  ensures is now the spec fn assigned). Without them: assign is a counter per expert, counts[x]
  == count(e@.subrange(0, t), x), and lemma_count_grows an induction on k that recurses at k - 1
  while k > t1 + 1. Both unfold count one level on a prefix, which needs R7's drop_last assert
  (at the top of assign's body, and before lemma_count_grows' recursive call).                 R7
  lemma_slot_injective: split on e[t1] == e[t2]. Same
  expert: lemma_count_grows at k = t2 gives rank(e, t1) < rank(e, t2). Different experts: one
  nonlinear assert whose `requires` hold the branch fact e[t1] != e[t2] and both ranks in
  [0, c).                                                                                      R2
  Checkpoints. Without the step-1 assert: "possible arithmetic underflow/overflow" on
  `ne as usize * c as usize`, with ✘ clip(usize, ne) * clip(usize, c) < 4294967296 (and the
  same for 2^64). Without the step-3 assert: the same message twice on `let s = …` (the
  product and the sum). Without the assert forall: "invariant not satisfied at end of loop
  body" on the slots invariant. With the assert forall but no lemma call inside: "assertion
  failed" on the assert forall. Without the restated assigned(…): "precondition not satisfied"
  on slot[t] and at the lemma call. In lemma_slot_injective, without the lemma_count_grows
  call: "postcondition not satisfied"; without e[t1] != e[t2] in the nonlinear `requires`:
  "assertion failed" on that assert. Without R7's assert in lemma_count_grows: "postcondition
  not satisfied" on its ensures, and the same with a step lemma whose forall is triggered on
  count(e.subrange(0, j + 1), x) called at j = k - 1 instead (R7). Without it in assign:
  "invariant not satisfied at end of loop body" on the counts invariant.
*/
// BEGIN SPEC
fn dispatch(x: &Vec<i32>, e: &Vec<u32>, slot: &Vec<u32>, ne: u32, c: u32) -> (buf: Vec<i32>)
    requires
        e.len() == x.len(),
        ne <= 256,
        1 <= c <= 4096,
        forall|t: int| 0 <= t < e.len() ==> e[t] < ne,
        assigned(e@, c as int, slot@),
    ensures
        buf.len() == ne * c,
        forall|t: int| 0 <= t < e.len() && rank(e@, t) < c ==> buf[e[t] * c + rank(e@, t)] == x[t],
// END SPEC
{
    // WHY: bound the product by a literal, or `ne as usize * c as usize` may overflow.
    assert(ne * c <= 0x10_0000) by (nonlinear_arith) requires ne <= 256, c <= 4096;
    let mut buf: Vec<i32> = vec![0i32; ne as usize * c as usize];
    for t in 0..e.len()
        invariant
            e.len() == x.len(),
            ne <= 256,
            1 <= c <= 4096,
            forall|i: int| 0 <= i < e.len() ==> e[i] < ne,
            assigned(e@, c as int, slot@),
            buf.len() == ne * c,
            forall|i: int| 0 <= i < t && rank(e@, i) < c ==> buf[e[i] * c + rank(e@, i)] == x[i],
    {
        let r = slot[t];
        if r < c {
            let a = e[t];
            // WHY: one chain gives the index bound (ne * c is buf.len()) and the overflow bound.
            assert(a * c + r < ne * c <= 0x10_0000) by (nonlinear_arith)
                requires a < ne, r < c, ne <= 256, c <= 4096;
            let s = a as usize * c as usize + r as usize;
            buf.set(s, x[t]);
            // WHY: the set kept every earlier kept token's entry only because their slots differ.
            assert forall|i: int| 0 <= i < t + 1 && rank(e@, i) < c implies buf[e[i] * c + rank(e@, i)] == x[i] by {
                if i < t {
                    lemma_slot_injective(e@, c as int, i, t as int);
                }
            }
        }
    }
    buf
}

/* SKELETON · moe_layer
  1. Three calls, the GPU route: slot = assign(e, ne, c), then buf = dispatch(x, e, &slot, ne, c),
     then out = expert_pass(ex, &buf, c). After each call, its ensures is all you know about its
     result. dispatch's and expert_pass's ensures are moe_layer's first four ensures, and they
     are known again after the gather loop, which does not change buf or out.                  R4
  2. Gather: y = Vec::new(), and one loop, for t in 0..x.len(). Invariants:
       the `requires` the body uses, restated
       every callee fact the body uses, restated too: loop isolation forgets a call's ensures
         inside the loop like the `requires`. That is assigned(…), buf's length and dispatch's
         slot facts, and out's length and expert_pass's entries                                R6
       y.len() == t, and every entry pushed so far is right: the last ensures with x.len()
         replaced by t and r.out, r.y by out, y (M202's pushed-entries invariant with an `if`)
  3. Body: r = slot[t]. Kept (r < c): s = e[t] * c + r, with dispatch's step-3 assert (R1). Then
     a second nonlinear assert: slot s belongs to expert e[t], that is s / c == e[t] (R5), so
     out[s] is f(e[t], buf[s]), and dispatch's fact makes buf[s] x[t]. Push out[s]. Dropped:
     push x[t].                                                                        R1, R5, W2
  4. Return Activations { buf, out, y }.
  Milestone expert_pass: for k in 0..buf.len(), push ex.apply((k / c as usize) as u32, buf[k]).
  Invariants: c >= 1, out.len() == k, and every entry so far is the ensures' value.            R4
  Checkpoints. Without the s / c assert: "invariant not satisfied at end of loop body" on the
  pushed-entries invariant. Without dispatch's restated slot facts, or without expert_pass's
  restated entries: the same. Without out.len() == buf.len() in the invariant: "precondition not
  satisfied" on out[s]. Without the bound assert: "possible arithmetic underflow/overflow" on
  `let s = …`. Without y.len() == t: "postcondition not satisfied" on r.y.len() == x.len(), and
  "invariant not satisfied at end of loop body" on the pushed-entries invariant. With the
  pushed-entries invariant saying only y[i] == ex.f(e[i], x[i]) for a kept token: "postcondition
  not satisfied" on the last ensures, with ✘ r.y.view().index(t) == r.out.view().index(…).
*/
// BEGIN SPEC
// The layer's activations, as a training step saves them for the backward pass.
pub struct Activations {
    pub buf: Vec<i32>,
    pub out: Vec<i32>,
    pub y: Vec<i32>,
}

fn moe_layer<X: Experts>(ex: &X, x: &Vec<i32>, e: &Vec<u32>, ne: u32, c: u32) -> (r: Activations)
    requires
        x.len() <= 65536,
        e.len() == x.len(),
        ne <= 256,
        1 <= c <= 4096,
        forall|t: int| 0 <= t < e.len() ==> e[t] < ne,
    ensures
        r.buf.len() == ne * c,
        forall|t: int| 0 <= t < e.len() && rank(e@, t) < c ==> r.buf[e[t] * c + rank(e@, t)] == x[t],
        r.out.len() == r.buf.len(),
        forall|k: int| 0 <= k < r.buf.len() ==> r.out[k] == ex.f((k / c as int) as u32, r.buf[k]),
        r.y.len() == x.len(),
        forall|t: int| 0 <= t < x.len() ==> if rank(e@, t) < c {
            r.y[t] == r.out[e[t] * c + rank(e@, t)] && r.y[t] == ex.f(e[t], x[t])
        } else {
            r.y[t] == x[t]
        },
// END SPEC
{
    let slot = assign(e, ne, c);
    let buf = dispatch(x, e, &slot, ne, c);
    let out = expert_pass(ex, &buf, c);
    let mut y: Vec<i32> = Vec::new();
    for t in 0..x.len()
        invariant
            e.len() == x.len(),
            ne <= 256,
            1 <= c <= 4096,
            forall|i: int| 0 <= i < e.len() ==> e[i] < ne,
            // WHY: loop isolation forgets the callees' ensures too, not only the requires.
            assigned(e@, c as int, slot@),
            buf.len() == ne * c,
            forall|i: int| 0 <= i < e.len() && rank(e@, i) < c ==> buf[e[i] * c + rank(e@, i)] == x[i],
            out.len() == buf.len(),
            forall|k: int| 0 <= k < buf.len() ==> out[k] == ex.f((k / c as int) as u32, buf[k]),
            y.len() == t,
            forall|i: int| 0 <= i < t ==> if rank(e@, i) < c {
                y[i] == out[e[i] * c + rank(e@, i)] && y[i] == ex.f(e[i], x[i])
            } else {
                y[i] == x[i]
            },
    {
        let r = slot[t];
        if r < c {
            let a = e[t];
            assert(a * c + r < ne * c <= 0x10_0000) by (nonlinear_arith)
                requires a < ne, r < c, ne <= 256, c <= 4096;
            // WHY: the slot's expert, as expert_pass computed it, is the token's own expert.
            assert((a * c + r) / (c as int) == a) by (nonlinear_arith)
                requires r < c, c >= 1;
            let s = a as usize * c as usize + r as usize;
            y.push(out[s]);
        } else {
            y.push(x[t]);
        }
    }
    Activations { buf, out, y }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. dispatch is W1 with tokens for items: the expert e[t] is the shelf and the rank (read as
    slot[t]) is the bin. Distinct slots are not given, as W1's pairs are: they follow from M202's
    rank lemma, which is why lemma_slot_injective replaces R2 in the assert forall (R3).
    moe_layer is three calls, then a gather loop that does W2 for each kept token, with every
    callee fact restated (R6), then the three arrays returned in one Activations.
H2. dispatch: invariants = the restated requires, buf.len() == ne * c, and the slots ensures up
    to t. Body: if slot[t] < c, the chain assert (R1), buf.set, then an assert forall over
    i < t + 1 whose body calls lemma_slot_injective(e@, c as int, i, t as int) when i < t.
    lemma_slot_injective: if e[t1] == e[t2] call lemma_count_grows(e, t1, t2), else R2's assert.
    assign and lemma_count_grows (if you have not done M202): R7's assert, inline, in each.
    moe_layer's gather: the restated requires, the three callees' ensures (R6), y.len() == t and
    the pushed entries (a kept one is both out at its slot and f of its expert); in the kept
    branch the chain assert and (a * c + r) / c == a (R5). Return Activations { buf, out, y }.
H3. dispatch loop, kept branch, with a = e[t] and r = slot[t]:
      assert(a * c + r < ne * c <= 0x10_0000) by (nonlinear_arith) requires a < ne, r < c, ne <= 256, c <= 4096;
      let s = a as usize * c as usize + r as usize;  buf.set(s, x[t]);
      assert forall|i: int| 0 <= i < t + 1 && rank(e@, i) < c implies buf[e[i] * c + rank(e@, i)] == x[i] by {
          if i < t { lemma_slot_injective(e@, c as int, i, t as int); } }
    lemma_count_grows, the whole body (assign's loop starts with the same assert at t + 1, t):
      assert(e.subrange(0, k).drop_last() =~= e.subrange(0, k - 1));
      if k > t1 + 1 { lemma_count_grows(e, t1, k - 1); }
    lemma_slot_injective, different experts:
      assert(e[t1] * c + rank(e, t1) != e[t2] * c + rank(e, t2)) by (nonlinear_arith)
          requires e[t1] != e[t2], 0 <= rank(e, t1) < c, 0 <= rank(e, t2) < c;
    moe_layer gather invariant (besides the restated requires and y's entries):
      assigned(e@, c as int, slot@), buf.len() == ne * c,
      forall|i: int| 0 <= i < e.len() && rank(e@, i) < c ==> buf[e[i] * c + rank(e@, i)] == x[i],
      out.len() == buf.len(),
      forall|k: int| 0 <= k < buf.len() ==> out[k] == ex.f((k / c as int) as u32, buf[k]),
      forall|i: int| 0 <= i < t ==> if rank(e@, i) < c {
          y[i] == out[e[i] * c + rank(e@, i)] && y[i] == ex.f(e[i], x[i]) } else { y[i] == x[i] },
    kept branch: the same chain assert, then
      assert((a * c + r) / (c as int) == a) by (nonlinear_arith) requires r < c, c >= 1;
      let s = a as usize * c as usize + r as usize;  y.push(out[s]);
*/
