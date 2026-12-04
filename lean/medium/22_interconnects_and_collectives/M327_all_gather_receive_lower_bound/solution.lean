/- M327 | All-gather: every node must receive n−1 blocks | 15-20 min | all-gather, receive lower bound, List.foldl traces, induction generalizing, Function.update, Finset.card, split_ifs, omega, casts to ℚ, mathlib
GOAL
  `n` nodes `Fin n` each start with one block of a vector, node `b` with block `b`. A message
  `⟨src, dst, blk⟩` copies block `blk` from `src` to `dst`, and only works if `src` holds it.
  `run tr v` is the set of blocks node `v` holds after the message list `tr`, and `Done tr` says
  every node then holds all `n` blocks. Links are reliable: every message in the list is delivered
  (no losses). Prove that for EVERY trace with `Done tr`, each node `v` is the destination of at
  least `n − 1` messages, so it receives at least `(n − 1) · M / n` bytes of an `M`-byte vector
  cut into `n` blocks.

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M327

/- MODEL: the all-gather phase of NCCL (and of ring all-reduce), reduced to this subset.
  · Nodes and blocks are both `Fin n`. The state `k : Fin n → Finset (Fin n)` is the set of blocks
    each node holds; at the start node `v` holds block `v` only (`init n v = {v}`).
  · Links join every ordered pair of nodes (a ring or a tree is a subset of them), reliable. A trace
    is a `List` of the messages delivered, applied left to right with `List.foldl`; it fixes the
    order, so step numbers and timing play no part. Duplicates and any order are allowed (the
    links are reliable, so a delivered list replaces a lossy message pool). No crashes, no
    losses. `src = dst` is allowed and changes nothing, but it still counts as a message to
    `dst`: the bound counts messages addressed to `v`.
  · A message carries exactly ONE block. If the sender holds that block, the receiver INSERTS it
    into its set; otherwise the message CHANGES NOTHING. Network coding (one message mixing several
    blocks) is outside the model.
  · No step count: the bound is for every trace that ends in `Done`, not for one schedule.
  · The only freedom is the trace: which messages, between which nodes, in which order.
-/

-- BEGIN SPEC
structure Msg (n : ℕ) where
  src : Fin n
  dst : Fin n
  blk : Fin n

def init (n : ℕ) : Fin n → Finset (Fin n) := fun v => {v}

def deliver {n : ℕ} (k : Fin n → Finset (Fin n)) (m : Msg n) : Fin n → Finset (Fin n) :=
  if m.blk ∈ k m.src then Function.update k m.dst (insert m.blk (k m.dst)) else k

def run {n : ℕ} (tr : List (Msg n)) : Fin n → Finset (Fin n) := tr.foldl deliver (init n)

def Done {n : ℕ} (tr : List (Msg n)) : Prop := ∀ v, run tr v = Finset.univ
-- END SPEC

-- One message raises the count at `v` by at most 1, and only if it is addressed to `v`.
theorem deliver_card {n : ℕ} (k : Fin n → Finset (Fin n)) (m : Msg n) (v : Fin n) :
    (deliver k m v).card ≤ (k v).card + (if m.dst = v then 1 else 0) := by
  unfold deliver
  split_ifs with hb hd hd
  · rw [← hd, Function.update_self]
    exact Finset.card_insert_le _ _
  · rw [Function.update_of_ne (Ne.symm hd)]
    omega
  · omega
  · omega

-- The whole trace, from ANY start state `k`.
theorem foldl_card {n : ℕ} (tr : List (Msg n)) (k : Fin n → Finset (Fin n)) (v : Fin n) :
    (tr.foldl deliver k v).card ≤ (k v).card + (tr.filter (fun m => m.dst = v)).length := by
  -- WHY: `generalizing k`: the rest of the trace runs from `deliver k m`, not from `k`,
  -- so `ih` must hold for every start state.
  induction tr generalizing k with
  | nil => simp
  | cons m tr ih =>
    rw [List.foldl_cons, List.filter_cons]
    have h1 := ih (deliver k m)
    have h2 := deliver_card k m v
    by_cases hd : m.dst = v
    · simp [hd] at h2 ⊢
      omega
    · simp [hd] at h2 ⊢
      omega

/- SKELETON · receive_lower_bound
  In this theorem and in `receive_bytes`, `:=` ends the spec and the hole is the `sorry` on the
  line after `-- END SPEC`: replace it with `by` and indented tactics. Without `by`, Lean reads the
  first tactic as a term: a bare `omega` gives "Unknown identifier `omega`". A leading `have` is
  worse: terms have a `have` too, so it still parses, and the error appears only at the first
  tactic that is not a term, for example "Unknown identifier `unfold`".
  The argument is a potential: count the blocks node `v` holds. It starts at 1, ends at n, and one
  message raises it by at most 1, and only if the message is addressed to `v`.
  1. A helper lemma above this theorem (outside the spec) for one message:
       (deliver k m v).card ≤ (k v).card + (if m.dst = v then 1 else 0)
     Unfold `deliver` and split both `if`s, four goals:                    R1, R2
       the sender holds the block, sent to v: write v as m.dst, read the
       update at its own point, one insert adds at most one:    rw [← hd], R3, R5
       the sender holds it, sent elsewhere: the update does not touch v:   R4, R6
       the sender lacks it (two goals): nothing changed:                       R6
  2. A helper lemma for a whole trace: the count at the end is at most the count at the start
     plus the number of messages to v. State it for an ARBITRARY start state k, not for
     `init n`: the first message changes the state the rest of the trace starts from.
     Induction on the trace, generalizing k:                                   R7
       nil:                                                                  simp
       cons m tr: peel the first message off the fold and off the filter;
       take `ih` at the state after m, and step 1 for m; split on whether
       m is addressed to v, simplify the `if`s, finish:      R8, R9, R10, R11, R6
  3. Here: step 2 at k := init n, as `h1`. `Done` says what the end state is at v; bring it
     into the shape of h1, put it in, and count `univ` and `{v}`:    R1, R12, R13
       checkpoint   h1 : n ≤ 1 + (List.filter (fun m => decide (m.dst = v)) tr).length
     finish:                                                                   R6
-/
-- BEGIN SPEC
theorem receive_lower_bound {n : ℕ} (tr : List (Msg n)) (h : Done tr) (v : Fin n) :
    n - 1 ≤ (tr.filter (fun m => m.dst = v)).length :=
-- END SPEC
  by
    have h1 := foldl_card tr (init n) v
    have hv : run tr v = Finset.univ := h v
    unfold run at hv
    rw [hv, Finset.card_fin] at h1
    simp [init] at h1
    omega

/- SKELETON · receive_bytes
  Bytes are blocks times M / n, so this is `receive_lower_bound` multiplied by M / n ≥ 0. Do not
  cast `n - 1`: ℕ subtraction stops at 0, so in general `((n - 1 : ℕ) : ℚ)` is not `(n : ℚ) - 1`
  (and push_cast will not do it for you).
  1. From `receive_lower_bound`, a ℕ fact without `-`:  n ≤ (count) + 1        R6
  2. The same fact in ℚ:                                                      R14
  3. Split the product inequality into its two premises:                      R15
       checkpoint   ⊢ ↑n - 1 ≤ ↑(List.filter (fun m => decide (m.dst = v)) tr).length
                    ⊢ 0 ≤ M / ↑n
  4. The first from step 2, the second from hM:                          R16, R17
-/
-- BEGIN SPEC
theorem receive_bytes {n : ℕ} (tr : List (Msg n)) (h : Done tr) (v : Fin n) (M : ℚ) (hM : 0 ≤ M) :
    ((n : ℚ) - 1) * (M / n) ≤ (tr.filter (fun m => m.dst = v)).length * (M / n) :=
-- END SPEC
  by
    -- WHY: no `n - 1` here: ℕ subtraction does not cast to ℚ subtraction.
    have h1 : n ≤ (tr.filter (fun m => m.dst = v)).length + 1 := by
      have := receive_lower_bound tr h v
      omega
    have h2 : (n : ℚ) ≤ (tr.filter (fun m => m.dst = v)).length + 1 := by exact_mod_cast h1
    apply mul_le_mul_of_nonneg_right
    · linarith
    · positivity

end M327

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Count what node `v` holds, `(k v).card`. It is 1 at the start and n when `Done`. Which
    messages can change it, and by how much (R5)? Then it is enough to bound the count after a
    whole trace by the count before plus the messages to `v`.
H2. Prove that bound for every start state,
    `∀ k, (tr.foldl deliver k v).card ≤ (k v).card + (tr.filter (fun m => m.dst = v)).length`,
    by `induction tr generalizing k` (R7, W1). With a fixed start state `ih` would be about the
    wrong state: after the first message the rest of the trace runs from `deliver k m` (R8). For
    `receive_bytes`, state `n ≤ … + 1` in ℕ first and cast that (W3).
H3. Cons case: `rw [List.foldl_cons, List.filter_cons]`, `have h1 := ih (deliver k m)`, the
    one-message lemma as `h2`, then `by_cases hd : m.dst = v` and in both goals
    `simp [hd] at h2 ⊢; omega`. Main theorem: `have h1 := <trace lemma> tr (init n) v` and
    `have hv : run tr v = Finset.univ := h v`, then `unfold run at hv`,
    `rw [hv, Finset.card_fin] at h1`, `simp [init] at h1`, `omega`.
-/
