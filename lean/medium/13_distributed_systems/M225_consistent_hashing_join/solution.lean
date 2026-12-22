/- M225 | Consistent hashing: a join moves keys only to the new node | 15-20 min | distributed, consistent hashing, Finset, insert, Finset.exists_min_image, Finset.forall_mem_insert, Nat.add_mod_right, Nat.mod_eq_of_lt, split_ifs, le_antisymm, mathlib
GOAL
  A store spreads its keys over nodes. Keys and nodes are hashed to positions `0, …, m - 1` on a ring:
  after `m - 1` comes `0` again. `N : Finset ℕ` is the set of node positions, `p` is the position of a
  key. The clockwise distance `cw m p q` counts the steps from `p` forward to `q`, and the owner of `p`
  is the node with the smallest one: the first node you meet going clockwise from `p` (a node at `p`
  itself counts). Example: `m = 10`, `N = {2, 7}`. Key 5 is owned by 7; key 8 goes past 9 and 0 to 2.
  Prove:
  (1) if there is a node, every key has an owner;                (2) a key has only one owner;
  (3) when a node `n` joins (`insert n N` is `N` with `n` added), a key keeps its owner or goes to `n`;
  (4) it goes to `n` exactly when `n` is strictly closer, clockwise, than its old owner.
  So a join never moves data between two old nodes.
BANNED: grind, try?, aesop

GUIDE
  Entries R1–R21: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M225

-- BEGIN SPEC
-- Clockwise distance from position `p` to position `q` on a ring of `m` positions.
-- `+ m` comes before `- p`, so the subtraction on `ℕ` is never cut off at 0 (for `p < m`).
def cw (m p q : ℕ) : ℕ := (q + m - p) % m

-- Node `q` owns the key at `p`: it is a node, and no node is closer to `p` clockwise.
def IsOwner (m : ℕ) (N : Finset ℕ) (p q : ℕ) : Prop :=
  q ∈ N ∧ ∀ q' ∈ N, cw m p q ≤ cw m p q'
-- END SPEC

-- MILESTONE (optional: change or delete)
/- SKELETON · cw_inj   (MILESTONE: prove it first; theorems 2 and 4 use it)
  It says that two positions at the same clockwise distance from `p` are the same position.
  1. `omega` cannot read `% m` when `m` is a variable. So first remove the `%`,
     as a fact:                                                             have … := by (W1)
       hval : ∀ q, q < m → cw m p q = if p ≤ q then q - p else q + m - p
     Introduce `q`, open `cw`, and split on the `if`:                       R1 → R2 → R3
     Checkpoint: two goals.
       with `hpq : p ≤ q`:   ⊢ (q + m - p) % m = q - p
       with `hpq : ¬p ≤ q`:  ⊢ (q + m - p) % m = q + m - p
     First goal: one full turn is too many. Write the number as "rest + m", then drop the `m`:
       hs : q + m - p = q - p + m                                           R4, rw [hs], R5
       ⊢ (q - p) % m = q - p
     Now both goals say `x % m = x`, which holds when `x < m`:              R6, R4
  2. Use `hval` for `a` and for `b` in `h`:                                 R7 (twice)
  3. Split both `if`s in `h`; each of the four cases is linear:             R3, R4
-/
theorem cw_inj {m p a b : ℕ} (hp : p < m) (ha : a < m) (hb : b < m)
    (h : cw m p a = cw m p b) : a = b := by
  have hval : ∀ q, q < m → cw m p q = if p ≤ q then q - p else q + m - p := by
    intro q hq
    unfold cw
    split_ifs with hpq
    -- WHY: `omega` cannot evaluate `% m` for a variable `m`; it only proves the linear side facts.
    · have hs : q + m - p = q - p + m := by omega
      rw [hs, Nat.add_mod_right]
      apply Nat.mod_eq_of_lt
      omega
    · apply Nat.mod_eq_of_lt
      omega
  rw [hval a ha, hval b hb] at h
  split_ifs at h
  all_goals omega

/- SKELETON · owner_exists   (one step: owners exist, so theorems 2-4 say something)
  1. `IsOwner` hides the goal's shape. Opening it (R2) is optional and only shows it to you:
       ⊢ ∃ q ∈ N, ∀ q' ∈ N, cw m p q ≤ cw m p q'
     A finite nonempty set has an element where a function is smallest. Here the function is
     `cw m p`, the distance from `p`:                                       R8
-/
-- BEGIN SPEC
theorem owner_exists (m : ℕ) (N : Finset ℕ) (p : ℕ) (hN : N.Nonempty) : ∃ q, IsOwner m N p q :=
-- END SPEC
  by
    exact Finset.exists_min_image N (cw m p) hN

/- SKELETON · owner_unique
  1. Split both owner hypotheses into "is a node" and "no node is closer":  R9 (twice)
  2. Equal distances are enough:                                            R10 with `cw_inj`
       ⊢ cw m p q₁ = cw m p q₂
  3. Each of the two is at most the other:                                  R11, with R12 for each side
-/
-- BEGIN SPEC
theorem owner_unique {m p q₁ q₂ : ℕ} {N : Finset ℕ} (hN : ∀ x ∈ N, x < m) (hp : p < m)
    (h₁ : IsOwner m N p q₁) (h₂ : IsOwner m N p q₂) : q₁ = q₂ :=
-- END SPEC
  by
    obtain ⟨hq₁, hmin₁⟩ := h₁
    obtain ⟨hq₂, hmin₂⟩ := h₂
    apply cw_inj hp (hN q₁ hq₁) (hN q₂ hq₂)
    exact le_antisymm (hmin₁ q₂ hq₂) (hmin₂ q₁ hq₁)

/- SKELETON · join_moves_only_to_new
  1. Split `h'`. Restate both parts without `insert`:                       R9, R13, R14
     "`q'` is new or an old node", and "`q'` is at least as close as `n` and as every old node".
     Keep the fact about the old nodes:                                     R9
       hminN : ∀ x ∈ N, cw m p q' ≤ cw m p x
  2. Is `q'` new or old?                                                    R15
     Checkpoint: two goals `⊢ q' = q ∨ q' = n`, one with `hnew : q' = n`, one with `hold : q' ∈ N`.
  3. `q' = n`: choose that side:                                            R16
  4. `q' ∈ N`: choose the other side. By `hold` and `hminN`, `q'` was already the owner
     before the join, and an owner is unique:                               R16, R17, `owner_unique`
-/
-- BEGIN SPEC
theorem join_moves_only_to_new {m p n q q' : ℕ} {N : Finset ℕ} (hN : ∀ x ∈ N, x < m) (hp : p < m)
    (h : IsOwner m N p q) (h' : IsOwner m (insert n N) p q') : q' = q ∨ q' = n :=
-- END SPEC
  by
    obtain ⟨hq', hmin'⟩ := h'
    rw [Finset.mem_insert] at hq'
    rw [Finset.forall_mem_insert] at hmin'
    obtain ⟨_, hminN⟩ := hmin'
    rcases hq' with hnew | hold
    · right
      exact hnew
    · left
      exact owner_unique hN hp ⟨hold, hminN⟩ h

/- SKELETON · new_owns_iff_closer
  1. Split `h`. In the goal, open `IsOwner` and restate it without `insert`:  R9, R2, R14
       ⊢ (n ∈ insert n N ∧ cw m p n ≤ cw m p n ∧ ∀ x ∈ N, cw m p n ≤ cw m p x) ↔ cw m p n < cw m p q
     Split it into two directions:                                          R18
  2. First direction. Introduce the three facts; keep the last one:         R1, R9
     Used for the old owner `q`, it gives `≤`. For `<`, the distances must differ:
       ⊢ cw m p n ≠ cw m p q                                                R19, with R12
     Suppose they are equal. Then `n = q` by `cw_inj`, so `n` was already
     a node of `N`:                                                         R20, rw … at, R20
  3. Second direction. Introduce the inequality. The first two parts of the goal
     are library facts; the third is left:                                  R1, R17 with R21
       ⊢ ∀ x ∈ N, cw m p n ≤ cw m p x
     `n` is closer than `q`, and `q` is not farther than `x`:               R1, R12, R4
-/
-- BEGIN SPEC
theorem new_owns_iff_closer {m p n q : ℕ} {N : Finset ℕ} (hN : ∀ x ∈ N, x < m) (hp : p < m)
    (hn : n < m) (hnew : n ∉ N) (h : IsOwner m N p q) :
    IsOwner m (insert n N) p n ↔ cw m p n < cw m p q :=
-- END SPEC
  by
    obtain ⟨hq, hmin⟩ := h
    unfold IsOwner
    rw [Finset.forall_mem_insert]
    constructor
    · intro h'
      obtain ⟨_, _, hminN⟩ := h'
      apply lt_of_le_of_ne (hminN q hq)
      intro heq
      have hnq : n = q := cw_inj hp hn (hN q hq) heq
      rw [hnq] at hnew
      exact hnew hq
    · intro hlt
      refine ⟨Finset.mem_insert_self n N, le_refl _, ?_⟩
      intro x hx
      have hqx := hmin x hx
      omega

end M225

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything rests on one fact about the ring: from a fixed `p`, two different positions are at two
    different distances (`cw_inj`). Then (2) needs only "equal distances", and (3) follows from (2):
    an old node that wins on the bigger ring also won on the smaller one.
H2. `cw_inj`: without `%` the distance is `q - p` when `p ≤ q`, and `q + m - p` otherwise. Prove that
    with `split_ifs` (R3), `Nat.add_mod_right` (R5) and `Nat.mod_eq_of_lt` (R6); after that, `omega`.
    (1) `Finset.exists_min_image` (R8). (2) `le_antisymm` (R11). (3) `Finset.mem_insert` (R13) gives the
    two cases, `Finset.forall_mem_insert` (R14) gives what `q'` satisfies on the old ring.
    (4) `Finset.forall_mem_insert` again; then `lt_of_le_of_ne` (R19) for `→`, `omega` for `←`.
H3. `cw_inj`: after `hval`, `rw [hval a ha, hval b hb] at h`, `split_ifs at h`, `all_goals omega`.
    (1) `exact Finset.exists_min_image N (cw m p) hN`.
    (2) `apply cw_inj hp (hN q₁ hq₁) (hN q₂ hq₂)`, then `exact le_antisymm (hmin₁ q₂ hq₂) (hmin₂ q₁ hq₁)`.
    (3) in the old-node case: `exact owner_unique hN hp ⟨hold, hminN⟩ h`.
    (4) `→`: `apply lt_of_le_of_ne (hminN q hq)`, then `intro heq` and
    `have hnq : n = q := cw_inj hp hn (hN q hq) heq`. `←`: `have hqx := hmin x hx`, then `omega`.
-/
