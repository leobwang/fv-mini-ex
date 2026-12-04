// M201 | Greedy speculative decoding round | 15-20 min | Ghost<spec_fn> model, recursive spec over a growing context, induction (helper lemma or loop invariant), proof call from exec, Seq equality invariant
// GOAL
//   Greedy speculative decoding (Leviathan et al., greedy case only). The target model is a black
//   box next: given a token context (a Seq<u32> of token ids) it returns its greedy next token.
//   Plain greedy decoding from the prompt ctx produces greedy(next, ctx, n), its first n new
//   tokens: token j is next(ctx followed by tokens [0..j)), where s[0..i) means the first i
//   entries s[0], ..., s[i - 1] of a sequence s (none when i == 0).
//   One round: a small draft model proposes d = draft.len() tokens, and one batched forward pass
//   of the target model scores every draft prefix at once: target[i] == next(ctx followed by
//   draft[0..i)) for every i <= d, so target.len() == d + 1. verify_round returns out: the
//   accepted draft tokens draft[0..k), where k is the first i with draft[i] != target[i] (k = d
//   if there is none), followed by the target's own token target[k]. With k = out.len() - 1, the
//   ensures state the acceptance rule (k <= d, draft[i] == target[i] for every i < k, and k == d
//   or draft[k] != target[k]) and that out is exactly what plain greedy decoding produces:
//   out@ == greedy(next, ctx, out.len()). Speculation changes the speed, never the output.
//   Model: one sequence, one verification round, greedy decoding only (no sampling, no rejection
//   probabilities), one thread. next and ctx are Ghost parameters: next is a spec_fn that the
//   proof knows only through `requires`.
//
// GUIDE
//   Entries R1–R4 and worked combinations W1, W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn greedy(next: spec_fn(Seq<u32>) -> u32, ctx: Seq<u32>, n: nat) -> Seq<u32>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        let g = greedy(next, ctx, (n - 1) as nat);
        g.push(next(ctx + g))
    }
}
// END SPEC

// The first k accepted draft tokens are greedy decoding's first k tokens.
proof fn accepted_is_greedy(next: spec_fn(Seq<u32>) -> u32, ctx: Seq<u32>, draft: Seq<u32>, target: Seq<u32>, k: nat)
    requires
        k <= draft.len(),
        forall|i: int| 0 <= i <= draft.len() ==> #[trigger] target[i] == next(ctx + draft.subrange(0, i)),
        forall|i: int| 0 <= i < k ==> draft[i] == target[i],
    ensures
        // WHY: a whole-Seq `==`, so callers can replace greedy(.., k) inside next(ctx + ..).
        greedy(next, ctx, k) == draft.subrange(0, k as int),
    decreases k,
{
    if k > 0 {
        // WHY: greedy at k unfolds one level to greedy at k - 1; this call says what that is.
        accepted_is_greedy(next, ctx, draft, target, (k - 1) as nat);
    }
}

/* SKELETON · verify_round
  1. Above verify_round (outside the spec), write your own helper lemma: when the first k draft
     tokens all agree with the target, greedy decoding's first k tokens are those draft tokens.
     Parameters: next, ctx, draft and target as plain spec values (Seqs, not Vecs), k: nat.
     requires    k <= draft.len(); verify_round's target forall, restated over the Seqs; the
                 agreement forall for every i < k.
     ensures     a Seq equality between greedy(next, ctx, k) and a subrange of draft: work out
                 which. It must be `==` on whole Seqs, so that next sees equal arguments (R1).
     Add `decreases k`.                                                                       R1
  2. The helper's proof is an induction on k: when k > 0, call the helper on k - 1. greedy at k
     unfolds one level by itself, and the requires at k - 1 give the new token.          R2, R3, W1
  3. In verify_round: an empty Vec out, a counter k: usize = 0, and the accepted-prefix scan: a
     while loop with the two-part guard, bounds test first, k < draft.len() && draft[k] ==
     target[k]. The body pushes draft[k], then increments k; decreases draft.len() - k.
     Invariants (loop isolation: the requires are not known inside the loop):
       target.len() == draft.len() + 1    restated, so target[k] in the guard is in bounds
       k <= draft.len()                    with the negated guard, it gives the last acceptance
                                           ensures
       every draft token before k agrees with the target (the ensures' forall, up to k)
       out holds the draft prefix scanned so far, as one Seq equality                        W2
  4. After the loop: call the helper in a `proof { }` block with next@, ctx@, draft@, target@ and
     k as nat. Then push target[k] and return out. The last ensures unfolds greedy one level at
     out.len() == k + 1; the helper supplies greedy at k.                                R2, R4, W2
  Checkpoints. Without the recursive call in the helper: "postcondition not satisfied" on the
  helper's ensures. Without the step-4 helper call: "postcondition not satisfied" on
  out@ == greedy(next@, ctx@, out.len() as nat), with ✘ out.view() =~= greedy(old(next),
  old(ctx), spec_vec_len(out)). Without the restated target.len(): "precondition not satisfied"
  on target[k] in the guard. Without k <= draft.len(): "precondition not satisfied" on the
  helper call and on target[k] in the push. Without the agreement invariant: "postcondition not
  satisfied" on the ensures' forall, and "precondition not satisfied" on the helper call.
  Without the out invariant: "postcondition not satisfied" on 1 <= out.len() <= draft.len() + 1
  and on the ensures' forall, and the ✘ tree marks the last two ensures as well (after the loop
  nothing is known about out, not even its length).
*/
// BEGIN SPEC
fn verify_round(
    next: Ghost<spec_fn(Seq<u32>) -> u32>,
    ctx: Ghost<Seq<u32>>,
    draft: &Vec<u32>,
    target: &Vec<u32>,
) -> (out: Vec<u32>)
    requires
        target.len() == draft.len() + 1,
        forall|i: int| 0 <= i <= draft.len() ==> #[trigger] target[i] == (next@)(ctx@ + draft@.subrange(0, i)),
    ensures
        1 <= out.len() <= draft.len() + 1,
        forall|i: int| 0 <= i < out.len() - 1 ==> draft[i] == target[i],
        out.len() - 1 == draft.len() || draft[out.len() - 1] != target[out.len() - 1],
        out@ == greedy(next@, ctx@, out.len() as nat),
// END SPEC
{
    let mut out: Vec<u32> = Vec::new();
    let mut k: usize = 0;
    // WHY: the bounds test comes first, so draft[k] and target[k] are read only when k < d.
    while k < draft.len() && draft[k] == target[k]
        invariant
            target.len() == draft.len() + 1,
            k <= draft.len(),
            forall|i: int| 0 <= i < k ==> draft[i] == target[i],
            out@ == draft@.subrange(0, k as int),
        decreases draft.len() - k,
    {
        out.push(draft[k]);
        k = k + 1;
    }
    proof {
        accepted_is_greedy(next@, ctx@, draft@, target@, k as nat);
    }
    // WHY: the bonus token: the target's own choice after the accepted prefix.
    out.push(target[k]);
    out
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. out is the accepted draft prefix plus one target token. That this equals greedy decoding is
    an induction on the number of accepted tokens (R3, W1), proved once in your helper lemma and
    called after the loop (R4, as in W2).
H2. Helper: the agreement forall up to k and the target forall give, by induction on k, that
    greedy at k is the first k draft tokens; the proof is one recursive call on k - 1 (R3). Loop:
    the accepted-prefix scan with four invariants: the restated length, k <= draft.len(), the
    agreement forall, and out as a Seq equality with the scanned draft prefix (W2). After the
    loop: the helper call (R4), then push target[k].
H3. proof fn accepted_is_greedy(next: spec_fn(Seq<u32>) -> u32, ctx: Seq<u32>, draft: Seq<u32>,
            target: Seq<u32>, k: nat)
        requires k <= draft.len(),
            forall|i: int| 0 <= i <= draft.len() ==> #[trigger] target[i] == next(ctx + draft.subrange(0, i)),
            forall|i: int| 0 <= i < k ==> draft[i] == target[i],
        ensures greedy(next, ctx, k) == draft.subrange(0, k as int),
        decreases k,
    proved by R3's induction on k. Loop invariant: target.len() == draft.len() + 1,
        k <= draft.len(), forall|i: int| 0 <= i < k ==> draft[i] == target[i],
        out@ == draft@.subrange(0, k as int),
    after the loop: proof { accepted_is_greedy(next@, ctx@, draft@, target@, k as nat); }
*/
