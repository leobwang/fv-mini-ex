/- H194 | Reduce-scatter: every node must send n−1 chunks | 45-75 min | reduce-scatter, send lower bound, provenance invariant, List.foldl traces, snoc induction, List.reverseRecOn, generalizing, existential witnesses, rcases, obtain, Finset.card, List.toFinset, card_le_card, omega, casts to ℚ, mathlib
GOAL
  `n` nodes `Fin n` each hold a vector cut into `n` chunks (also `Fin n`); node `c` owns chunk `c`.
  `supp w c`, the support, is the set of nodes whose data the partial sum of chunk `c` at node `w`
  contains; at the start it is `{w}`. A message `⟨src, dst, chunk⟩` sends src's partial of that chunk
  to dst, which adds it to its own, so dst's support becomes the union of both. `run tr` is the
  support after the message list `tr`, and `Done tr` says every owner `c` then holds chunk `c` summed
  over all nodes (`run tr c c = univ`). Prove that for EVERY trace with `Done tr`, each node `u` sends
  at least `n − 1` messages to OTHER nodes (`m.src = u ∧ m.dst ≠ u`; a message to itself changes
  nothing and is not counted), so it sends at least `(n − 1) · M / n` bytes of an `M`-byte vector.
  A message carries one chunk: mixing several chunks in one message is outside the model.

GUIDE
  Entries R1–R33: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H194

/- MODEL: the reduce-scatter phase of NCCL (and of ring all-reduce), reduced to this subset.
  · Nodes and chunks are both `Fin n`; node `c` owns chunk `c`. The state
    `supp : Fin n → Fin n → Finset (Fin n)`, read (node, chunk), is the set of nodes whose input the
    partial sum of that chunk at that node contains; at the start `init n w c = {w}`.
  · Links join every ordered pair of nodes (a ring or a tree is a subset of them). A trace is the
    `List` of DELIVERED messages, applied left to right with `List.foldl`; it fixes the order, so
    step numbers and timing play no part. A lost message would only add a send that is not in the
    trace, so the bound holds on a lossy network too. No crashes. `Msg` allows `src = dst`; such a
    message adds a partial to itself, changes nothing, and the count leaves it out.
  · A message carries exactly ONE chunk: the sender's partial of it. The receiver ADDS it to its own
    partial of that chunk, so its support becomes the UNION of the two; every other entry is
    unchanged. Network coding (one message mixing several chunks) is outside the model.
  · No step count: the bound is for every trace that ends in `Done`, not for one schedule.
  · The only freedom is the trace: which messages, between which nodes, in which order.
-/

-- BEGIN SPEC
structure Msg (n : ℕ) where
  src : Fin n
  dst : Fin n
  chunk : Fin n

def init (n : ℕ) : Fin n → Fin n → Finset (Fin n) := fun w _ => {w}

def deliver {n : ℕ} (supp : Fin n → Fin n → Finset (Fin n)) (m : Msg n) :
    Fin n → Fin n → Finset (Fin n) :=
  fun w c => if w = m.dst ∧ c = m.chunk then supp w c ∪ supp m.src c else supp w c

def run {n : ℕ} (tr : List (Msg n)) : Fin n → Fin n → Finset (Fin n) := tr.foldl deliver (init n)

def Done {n : ℕ} (tr : List (Msg n)) : Prop := ∀ c, run tr c c = Finset.univ
-- END SPEC

/- SKELETON · mem_deliver   (milestone 1: used by provenance)
  One message, from ANY state `supp`: a node in the new support of (w, c) was already in the
  support of (w, c), or w was the receiver, the message carried chunk c, and the node was in the
  sender's support.
  The milestones below already start with `:= by`; replace each `sorry` with tactics.
  1. Unfold `deliver` in h; it becomes an `if` on "w is the receiver and c the chunk":      R1
  2. Split that `if` in h, two goals; hd is the guard or its negation:                      R2
  3. Guard true: membership in a union is an `∨`; split it, two goals:                       R3, R4
       in w's own support: the left side                                                     R5
       in the sender's support: the right side, w = m.dst and c = m.chunk from the guard     R5, R6
  4. Guard false: h is already the left side                                                 R5
-/
-- MILESTONE (optional: change or delete)
theorem mem_deliver {n : ℕ} (supp : Fin n → Fin n → Finset (Fin n)) (m : Msg n) (w c u : Fin n)
    (h : u ∈ deliver supp m w c) :
    u ∈ supp w c ∨ (w = m.dst ∧ c = m.chunk ∧ u ∈ supp m.src c) := by
  unfold deliver at h
  split_ifs at h with hd
  · rw [Finset.mem_union] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hd.1, hd.2, h⟩
  · exact Or.inl h

/- SKELETON · provenance   (milestone 2: used by erase_subset)
  Prove mem_deliver first. If u's data is in the partial of chunk c at another node w, then u
  itself sent chunk c to another node at some point of the trace. The argument follows the data
  backwards: the message that brought u into (w, c) came from m.src, and either m.src = u (found
  it) or u was already in (m.src, c), one message earlier. So the induction peels the LAST
  message off the trace, and its hypothesis must hold for EVERY node w (it is used at m.src, not
  at w). The receiver of that message is w ≠ u, so it went to another node.
  1. Induction on the trace from its end, generalizing w:                                    R7
  2. nil: the support is the start state, so hu says u = w; contradiction with hw:
       `simp [run, init] at hu` (it applies R8 by itself)                                    R8, R9
  3. l ++ [m]: unfold `run` in hu, peel the last message off the fold:                        R1, R10
       checkpoint   hu : u ∈ deliver (List.foldl deliver (init n) l) m w c
     (`List.foldl deliver (init n) l` is `run l` by definition, so `ih` accepts it.)
  4. Apply mem_deliver to hu and split the `∨` and both `∧` in one pattern:                  R11
       u was in (w, c): ih at w; lift its witness from l to l ++ [m]                    R12, R13, R15
       u was in (m.src, c), w = m.dst and c = m.chunk: split on whether m.src = u             R16
         yes: the witness is m itself, the last message; `rw [hd] at hw` turns
              hw : w ≠ u into the fact m.dst ≠ u                                         R14, R15
         no: ih at m.src; lift its witness from l to l ++ [m]                           R12, R13, R15
-/
-- MILESTONE (optional: change or delete)
theorem provenance {n : ℕ} (tr : List (Msg n)) (w c u : Fin n) (hu : u ∈ run tr w c)
    (hw : w ≠ u) : ∃ m ∈ tr, m.src = u ∧ m.dst ≠ u ∧ m.chunk = c := by
  -- WHY: `generalizing w`: the message that brought u into (w, c) may have come from m.src,
  -- so `ih` is needed at m.src, not at w.
  induction tr using List.reverseRecOn generalizing w with
  | nil =>
    simp [run, init] at hu
    exact absurd hu.symm hw
  | append_singleton l m ih =>
    unfold run at hu
    rw [List.foldl_concat] at hu
    rcases mem_deliver _ m w c u hu with hu | ⟨hd, hc, hu⟩
    · obtain ⟨m', hm', h1, h2, h3⟩ := ih w hu hw
      exact ⟨m', List.mem_append_left _ hm', h1, h2, h3⟩
    · by_cases hs : m.src = u
      · -- WHY: the count is of sends to OTHER nodes; w = m.dst and w ≠ u give m.dst ≠ u.
        rw [hd] at hw
        exact ⟨m, List.mem_append_right _ (List.mem_singleton_self m), hs, hw, hc.symm⟩
      · obtain ⟨m', hm', h1, h2, h3⟩ := ih m.src hu hs
        exact ⟨m', List.mem_append_left _ hm', h1, h2, h3⟩

/- SKELETON · erase_subset   (milestone 3: used by send_lower_bound)
  Prove provenance first. Every chunk except u's own was sent by u to another node: the list of
  the chunks u sends to other nodes contains every c ≠ u.
  1. A subset of finite sets: introduce c and its membership hc:                             R17
  2. Unfold the membership in `univ.erase u`:                                                 R18
       checkpoint   hc : c ≠ u ∧ c ∈ Finset.univ
  3. `Done` at c: the owner c ends with every node, u among them:
       h1 : u ∈ run tr c c          proof: rw [h c], then R19
  4. provenance at w := c (c ≠ u is hc.1); name the message and its four facts:              R12
  5. Unfold the goal: membership in a toFinset, then in a map:                               R20, R21
       checkpoint   ⊢ ∃ a ∈ List.filter (fun m => decide (m.src = u ∧ m.dst ≠ u)) tr, a.chunk = c
  6. The witness is the message from step 4. R15's shape with ONE fact after the membership:
     `⟨m, membership, fact⟩`. Membership in the filter is a pair: in tr, and the guard
     `decide (m.src = u ∧ m.dst ≠ u) = true`, which `by simp [hs, hd]` proves:
                                                                                R15, R22, R23
-/
-- MILESTONE (optional: change or delete)
theorem erase_subset {n : ℕ} (tr : List (Msg n)) (h : Done tr) (u : Fin n) :
    Finset.univ.erase u ⊆
      ((tr.filter (fun m => m.src = u ∧ m.dst ≠ u)).map (fun m => m.chunk)).toFinset := by
  intro c hc
  rw [Finset.mem_erase] at hc
  have h1 : u ∈ run tr c c := by
    rw [h c]
    exact Finset.mem_univ u
  obtain ⟨m, hm, hs, hd, hch⟩ := provenance tr c c u h1 hc.1
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨m, List.mem_filter.mpr ⟨hm, by simp [hs, hd]⟩, hch⟩

/- SKELETON · card_chunks_le   (milestone 4: used by send_lower_bound)
  A list has at least as many entries as distinct entries, and `map` keeps the length.
  1. The bound for this list of chunks, as `have h`:                                         R24
  2. Its right side is the length of a `map`; rewrite it to the length of the filter:         R25
  3. h is now the goal.
-/
-- MILESTONE (optional: change or delete)
theorem card_chunks_le {n : ℕ} (tr : List (Msg n)) (u : Fin n) :
    ((tr.filter (fun m => m.src = u ∧ m.dst ≠ u)).map (fun m => m.chunk)).toFinset.card ≤
      (tr.filter (fun m => m.src = u ∧ m.dst ≠ u)).length := by
  have h :=
    List.toFinset_card_le ((tr.filter (fun m => m.src = u ∧ m.dst ≠ u)).map (fun m => m.chunk))
  rw [List.length_map] at h
  exact h

/- SKELETON · send_lower_bound
  In this theorem and in `send_bytes`, `:=` ends the spec and the hole is the `sorry` on the line
  after `-- END SPEC`: replace it with `by` and indented tactics (the milestones already start
  with `:= by`). Without `by`, Lean reads the first tactic as a term: `rw […] at h1` gives
  "Unknown identifier `rw`", `apply …` gives "Unknown identifier `apply`".
  Prove milestones 3 and 4 first. The chain is
    n - 1 = #(univ.erase u) ≤ #(chunks u sends, as a set) ≤ (messages u sends).length.
  1. A subset has at most as many elements: from erase_subset, as `have h1`:                 R26
  2. card_chunks_le, as `have h2`
  3. Count `univ.erase u` in h1: erasing a member removes one; `univ` has n:            R27, R19, R28
       checkpoint   h1 : n - 1 ≤ (List.map (fun m => m.chunk)
                      (List.filter (fun m => decide (m.src = u ∧ m.dst ≠ u)) tr)).toFinset.card
  4. Chain h1 and h2:                                                                         R29
-/
-- BEGIN SPEC
theorem send_lower_bound {n : ℕ} (tr : List (Msg n)) (h : Done tr) (u : Fin n) :
    n - 1 ≤ (tr.filter (fun m => m.src = u ∧ m.dst ≠ u)).length :=
-- END SPEC
  by
    have h1 := Finset.card_le_card (erase_subset tr h u)
    have h2 := card_chunks_le tr u
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin] at h1
    omega

/- SKELETON · send_bytes
  Bytes are chunks times M / n, so this is `send_lower_bound` multiplied by M / n ≥ 0. Do not cast
  `n - 1`: ℕ subtraction stops at 0, so `((n - 1 : ℕ) : ℚ)` is not `(n : ℚ) - 1` when n = 0.
  1. From `send_lower_bound`, a ℕ fact without `-`:  n ≤ (count) + 1                          R29
  2. The same fact in ℚ:                                                                      R30
  3. Split the product inequality into its two premises:                                      R31
       checkpoint   ⊢ ↑n - 1 ≤ ↑(List.filter (fun m => decide (m.src = u ∧ m.dst ≠ u)) tr).length
                    ⊢ 0 ≤ M / ↑n
  4. The first from step 2, the second from hM:                                               R32, R33
-/
-- BEGIN SPEC
theorem send_bytes {n : ℕ} (tr : List (Msg n)) (h : Done tr) (u : Fin n) (M : ℚ) (hM : 0 ≤ M) :
    ((n : ℚ) - 1) * (M / n) ≤ (tr.filter (fun m => m.src = u ∧ m.dst ≠ u)).length * (M / n) :=
-- END SPEC
  by
    -- WHY: no `n - 1` here: ℕ subtraction does not cast to ℚ subtraction.
    have h1 : n ≤ (tr.filter (fun m => m.src = u ∧ m.dst ≠ u)).length + 1 := by
      have := send_lower_bound tr h u
      omega
    have h2 : (n : ℚ) ≤ (tr.filter (fun m => m.src = u ∧ m.dst ≠ u)).length + 1 := by
      exact_mod_cast h1
    apply mul_le_mul_of_nonneg_right
    · linarith
    · positivity

end H194

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Counting what u holds cannot work here: a node's support never shrinks, and sending does not
    change what the sender holds. Ask instead, for each chunk c ≠ u: how did u's data reach the
    owner c? Someone sent it, and following the senders back must end at a message FROM u, to
    another node, carrying chunk c. So u sends at least one such message per chunk c ≠ u, n − 1
    chunks in all (W3).
H2. Prove the provenance milestone by induction from the END of the trace,
    `induction tr using List.reverseRecOn generalizing w` (R7, W1): the last message m brought u
    into (w, c) either from w's own old support or from m.src's, and in the second case `ih` is
    needed at m.src, so w must be generalized. Peel the last message with `List.foldl_concat`
    (R10), and reduce it to the one-message milestone.
H3. Snoc case: `unfold run at hu`, `rw [List.foldl_concat] at hu`, then
    `rcases mem_deliver _ m w c u hu with hu | ⟨hd, hc, hu⟩`. Left:
    `obtain ⟨m', hm', h1, h2, h3⟩ := ih w hu hw` and
    `exact ⟨m', List.mem_append_left _ hm', h1, h2, h3⟩`. Right: `by_cases hs : m.src = u`; if so,
    `rw [hd] at hw` and
    `exact ⟨m, List.mem_append_right _ (List.mem_singleton_self m), hs, hw, hc.symm⟩`, else
    `ih m.src hu hs` as before. Main theorem: `have h1 := Finset.card_le_card (erase_subset tr h u)`,
    `have h2 := card_chunks_le tr u`,
    `rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin] at h1`, `omega`.
-/
