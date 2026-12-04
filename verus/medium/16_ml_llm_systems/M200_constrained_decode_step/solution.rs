// M200 | Grammar-constrained greedy step | 15-20 min | Option<(usize, u32)> result, matches and is in invariants, exec match on a pair, masked argmax, flat row base, nonlinear_arith
// GOAL
//   Grammar-constrained decoding as in Outlines (one of the backends of vLLM's structured outputs)
//   compiles a grammar into a token automaton: a DFA (deterministic finite automaton) with nq states, read one token id at a
//   time. Its transition table delta is stored state by state in one flat Vec<u32> of nq * nv
//   entries, nv being the vocabulary size: for a state q < nq and a token id t < nv,
//     next_state(delta, nv, q, t) = delta[q * nv + t]
//   is the state reached from q by t, or DEAD (= u32::MAX) when the grammar forbids t in state q.
//   logits[t] is the model's score of token t at this step (an i32: no floats).
//   One greedy decoding step from state q: return Some((t, s)), where t is an allowed token
//   (next_state(.., q, t) != DEAD) whose logit is >= that of every allowed token (ties: any of
//   them), and s = next_state(.., q, t) is the state after it. Return None only when every token
//   is DEAD in state q. So the chosen token never drives the automaton to DEAD, and (since
//   Outlines keeps only states that can still reach an accepting one) the output stays a prefix
//   of some string of the grammar.
//   Model: one decoding step (one row of the logits tensor, one state's row of delta), one thread.
//
// GUIDE
//   Entries R1–R4 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · constrained_step
  1. The row of state q starts at base = q * nv. Before computing it, one nonlinear assert that
     the whole row lies inside delta: q * nv + nv <= nq * nv. Its `requires` needs only q < nq.
     As nq * nv == delta.len(), a usize, the same fact also bounds the product q * nv, so it
     cannot overflow: no literal is needed in this chain.                                    R3
  2. let mut best: Option<(usize, u32)> = None; (the best allowed token so far and its next
     state), then one loop for t in 0..nv.
  3. Invariants. Loop isolation drops the `requires` and the step-1 assert, so restate:
       base == q * nv,  base + nv <= delta.len(),  logits.len() == nv                         W1
       shape:     best matches Some((b, s)) ==> b < t, s is next_state at b, s != DEAD    R1, W1
       none yet:  best is None ==> every token u < t is DEAD in state q                   R2, W1
       maximum:   best matches Some((b, s)) ==> logits[b] >= the logit of every allowed u < t
                  (you write this one: the first ensures' forall, with nv replaced by the loop
                  variable t and the returned token t renamed to b, the payload of best)
  4. Body: let s = delta[base + t]; and when s != DEAD, a match on best: None takes (t, s);
     Some((b, _)) takes (t, s) only when logits[t] beats logits[b].                           R4
  5. After the loop return best: the invariants at t == nv are the ensures.
  Checkpoints. Without the step-1 assert: "possible arithmetic underflow/overflow" on q * nv
  (✘ q * nv < 4294967296 and ✘ q * nv < 18446744073709551616), and "invariant not satisfied
  before loop" on base + nv <= delta.len(). Without base == q * nv: "invariant not satisfied at
  end of loop body" on the shape and the none-yet invariants. Without base + nv <= delta.len():
  "precondition not satisfied" on delta[base + t] and "possible arithmetic underflow/overflow"
  on base + t. Without logits.len() == nv: "precondition not satisfied" on logits[t] and on
  logits[b]. Without the shape invariant: "postcondition not satisfied" on the first ensures,
  and "precondition not satisfied" on logits[b]. Without the none-yet invariant: "postcondition
  not satisfied" on the second ensures, and "invariant not satisfied at end of loop body" on the
  maximum. Without the maximum: "postcondition not satisfied" on the first ensures, with
  ✘ logits[t] >= logits[u] in the tree.
*/
// BEGIN SPEC
const DEAD: u32 = 0xFFFF_FFFF;

spec fn next_state(delta: Seq<u32>, nv: usize, q: usize, t: int) -> u32 {
    delta[q * nv + t]
}

fn constrained_step(delta: &Vec<u32>, nq: usize, nv: usize, q: usize, logits: &Vec<i32>)
    -> (r: Option<(usize, u32)>)
    requires
        delta.len() == nq * nv,
        q < nq,
        logits.len() == nv,
    ensures
        r matches Some((t, s)) ==> t < nv && s == next_state(delta@, nv, q, t as int) && s != DEAD
            && forall|u: int| 0 <= u < nv && #[trigger] next_state(delta@, nv, q, u) != DEAD
                ==> logits[t as int] >= logits[u],
        r is None ==> forall|u: int| 0 <= u < nv ==> #[trigger] next_state(delta@, nv, q, u) == DEAD,
// END SPEC
{
    // WHY: nq * nv == delta.len() is a usize, so this one bound also rules out overflow of q * nv.
    assert(q * nv + nv <= nq * nv) by (nonlinear_arith) requires q < nq;
    let base = q * nv;
    let mut best: Option<(usize, u32)> = None;
    for t in 0..nv
        invariant
            // WHY: loop isolation drops the requires and the assert above; restate what is used.
            base == q * nv,
            base + nv <= delta.len(),
            logits.len() == nv,
            best matches Some((b, s)) ==> b < t && s == next_state(delta@, nv, q, b as int) && s != DEAD,
            best matches Some((b, s)) ==> forall|u: int| 0 <= u < t && #[trigger] next_state(delta@, nv, q, u) != DEAD
                ==> logits[b as int] >= logits[u],
            best is None ==> forall|u: int| 0 <= u < t ==> #[trigger] next_state(delta@, nv, q, u) == DEAD,
    {
        let s = delta[base + t];
        if s != DEAD {
            match best {
                None => { best = Some((t, s)); }
                Some((b, _)) => {
                    if logits[t] > logits[b] {
                        best = Some((t, s));
                    }
                }
            }
        }
    }
    best
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. W1 is this function with another selection rule: there the latest booked hour wins, here the
    allowed token with the largest logit. Keep W1's row base, its restated facts and its shape and
    none-yet invariants; change the selection invariant and the test in the body (R4's match).
H2. Step 1 is R3's assert with q, nq, nv. Invariants: base == q * nv, base + nv <= delta.len(),
    logits.len() == nv, the shape (R1), none yet (R2), and the maximum. Body: read
    s = delta[base + t]; if s != DEAD, match best: None => take (t, s); Some((b, _)) => take
    (t, s) when logits[t] > logits[b]. Nothing is needed after the loop.
H3. assert(q * nv + nv <= nq * nv) by (nonlinear_arith) requires q < nq;
    The maximum invariant:
      best matches Some((b, s)) ==> forall|u: int| 0 <= u < t && #[trigger] next_state(delta@, nv, q, u) != DEAD
          ==> logits[b as int] >= logits[u],
    The body:
      let s = delta[base + t];
      if s != DEAD {
          match best {
              None => { best = Some((t, s)); }
              Some((b, _)) => { if logits[t] > logits[b] { best = Some((t, s)); } }
          }
      }
*/
