// M198 | Top-k token selection | 15-20 min | Vec<bool> mask, nested loops, masked argmax with a sentinel, separation invariant, no_duplicates, Seq::contains, broadcast use, exists from a lemma
// GOAL
//   Top-k sampling (vLLM's sampler, Hugging Face's TopKLogitsWarper) keeps only the k most likely
//   next tokens. The model's output for one decoding step is a row of logits: logits[t] is the
//   score of token id t, for t < n = logits.len() (an i32 here: no floats). Return idx, the ids
//   of k tokens with the largest logits, best first:
//     idx.len() == k, every idx[j] < n, no id twice (idx@.no_duplicates()),
//     descending: logits[idx[i]] >= logits[idx[j]] whenever i < j,
//     separation: every selected logit is >= the logit of every id u < n not in idx.
//   Ties are broken any way. The intended algorithm is the small-k one: k rounds, each a masked
//   argmax (the largest logit among the ids not yet taken), O(n k).
//   some_free (given, proved) is the pigeonhole step: fewer than n distinct ids below n leave
//   some id u < n out.
//   Model: one decoding step's logit row (one row of the sampler's logits tensor), one thread.
//
// GUIDE
//   Entries R1–R3 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::seq_lib::lemma_seq_contains_after_push;
use vstd::set_lib::lemma_len_subset;

verus! {

/* SKELETON · top_k
  1. Let n = logits.len(). A mask taken = vec![false; n] (taken[u]: id u is already selected),
     an empty idx: Vec<usize>, and one outer loop for r in 0..k: each round appends one id.
  2. Outer invariants. Loop isolation drops the `requires`, so restate n == logits.len() and
     k <= n. Then:
       taken.len() == n, idx.len() == r, every idx[j] < n           shapes, as in the ensures
       the mask mirrors idx:
         forall|u: usize| u < n ==> (taken[u as int] <==> idx@.contains(u))                R1, W1
       idx@.no_duplicates()                                                                    W1
       descending among the r ids chosen so far                    the 4th ensures, up to r
       separation: every logit chosen so far is >= every logit not chosen yet
                                                     (you write this one: the last ensures,
                                                      with the mask or contains, up to r)
     Quantify ids as u: usize, not u: int with u as usize: contains(u as usize) is no trigger.
  3. First lines of the outer loop body: broadcast use lemma_seq_contains_after_push; (R1;
     at file level works too, at the top of the fn body does not reach the loop), then
     proof { some_free(idx@, n); }: an id u < n outside idx exists, since r < k <= n.          R3
  4. Inner loop for u in 0..n: a masked argmax with the sentinel best = n ("none yet"), as in
     R2 with the mask taken. Restate n == logits.len() and taken.len() == n.                    R2
  5. After the scan, assert(best < n): the sentinel case would mean every id is taken, which
     step 3's id contradicts (R3). Then idx.push(best); taken.set(best, true);.               R3
     Descending is kept because best was not chosen before this round, so separation already
     says every earlier logit is >= logits[best]: separation is what keeps the order.
  Checkpoints. Without the broadcast use: "invariant not satisfied at end of loop body" on the
  mask invariant and on separation. Without the some_free call: "assertion failed" on
  assert(best < n); if you left out that assert too, the same gap shows as "invariant not
  satisfied at end of loop body" on every idx[j] < n and "precondition not satisfied" on
  taken.set(best, true). Without separation: "invariant not satisfied at end of loop body" on the
  descending invariant, and "postcondition not satisfied" on the last ensures. Without the
  inner invariant "best == n ==> every id below u is taken": "assertion failed" on
  assert(best < n), and "invariant not satisfied at end of loop body" on the inner max
  invariant. Without the inner max invariant: "invariant not satisfied at end of loop body" on
  separation.
*/
// BEGIN SPEC
proof fn some_free(sel: Seq<usize>, n: usize)
    requires
        sel.no_duplicates(),
        sel.len() < n,
    ensures
        exists|u: usize| u < n && !sel.contains(u),
{
    if forall|u: usize| u < n ==> sel.contains(u) {
        let all = Seq::new(n as nat, |i: int| i as usize);
        assert(all.no_duplicates());
        all.unique_seq_to_set();
        sel.unique_seq_to_set();
        assert(all.to_set().subset_of(sel.to_set()));
        lemma_len_subset(all.to_set(), sel.to_set());
    }
}

fn top_k(logits: &Vec<i32>, k: usize) -> (idx: Vec<usize>)
    requires
        1 <= k <= logits.len(),
    ensures
        idx.len() == k,
        forall|j: int| 0 <= j < k ==> idx[j] < logits.len(),
        idx@.no_duplicates(),
        forall|i: int, j: int| 0 <= i < j < k ==> logits[idx[i] as int] >= logits[idx[j] as int],
        forall|u: usize| u < logits.len() && !idx@.contains(u)
            ==> forall|j: int| 0 <= j < k ==> logits[idx[j] as int] >= logits[u as int],
// END SPEC
{
    let n = logits.len();
    let mut taken: Vec<bool> = vec![false; n];
    let mut idx: Vec<usize> = Vec::new();
    for r in 0..k
        invariant
            n == logits.len(),
            k <= n,
            taken.len() == n,
            idx.len() == r,
            forall|j: int| 0 <= j < r ==> idx[j] < n,
            forall|u: usize| u < n ==> (taken[u as int] <==> idx@.contains(u)),
            idx@.no_duplicates(),
            forall|i: int, j: int| 0 <= i < j < r ==> logits[idx[i] as int] >= logits[idx[j] as int],
            // WHY: separation also keeps the order: best was unselected, so every earlier logit is >= it.
            forall|u: usize| u < n && !idx@.contains(u)
                ==> forall|j: int| 0 <= j < r ==> logits[idx[j] as int] >= logits[u as int],
    {
        // WHY: without it, idx.push(best).contains(u) is not linked to idx.contains(u).
        broadcast use lemma_seq_contains_after_push;
        proof {
            some_free(idx@, n);
        }
        let mut best: usize = n;
        for u in 0..n
            invariant
                n == logits.len(),
                taken.len() == n,
                best == n || (best < u && !taken[best as int]),
                best == n ==> forall|v: int| 0 <= v < u ==> taken[v],
                best < n ==> forall|v: int| 0 <= v < u && !taken[v] ==> logits[best as int] >= logits[v],
        {
            if !taken[u] && (best == n || logits[u] > logits[best]) {
                best = u;
            }
        }
        // WHY: best == n would mean every id is taken, and some_free gave an id that is not.
        assert(best < n);
        idx.push(best);
        taken.set(best, true);
    }
    idx
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run the masked argmax of R2 k times, as W1 does one round of it, and keep in the outer
    invariant everything the ensures say, with k replaced by the round number r.
H2. Outer invariants: the shapes (lengths, ids < n), the mask mirror (R1, W1), no_duplicates
    (W1), descending, and separation. Each round: broadcast use the push lemma (R1), get a free
    id from some_free (R3), scan with the sentinel (R2), assert(best < n), push, mark. The new
    pair (i, r) in descending comes from separation at u = best.
H3. Separation and descending as invariants:
      forall|u: usize| u < n && !idx@.contains(u)
          ==> forall|j: int| 0 <= j < r ==> logits[idx[j] as int] >= logits[u as int],
      forall|i: int, j: int| 0 <= i < j < r ==> logits[idx[i] as int] >= logits[idx[j] as int],
    Inner loop, with best: usize = n before it:
      invariant n == logits.len(), taken.len() == n,
        best == n || (best < u && !taken[best as int]),
        best == n ==> forall|v: int| 0 <= v < u ==> taken[v],
        best < n ==> forall|v: int| 0 <= v < u && !taken[v] ==> logits[best as int] >= logits[v],
      body: if !taken[u] && (best == n || logits[u] > logits[best]) { best = u; }
*/
