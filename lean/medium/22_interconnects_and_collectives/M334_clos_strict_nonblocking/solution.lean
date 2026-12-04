/- M334 | A Clos network with m ≥ 2n − 1 never blocks | 15-20 min | Clos network, strict-sense nonblocking, structure, Finset.card, Finset.image, pigeonhole, filter_insert, rcases, split_ifs, omega, mathlib
GOAL
  A 3-stage Clos fabric has `r` ingress and `r` egress switches with `n` outside ports each, and `m`
  middle switches. A connection `⟨i, k, e⟩ : Conn r m` runs ingress `i` → middle `k` → egress `e`.
  `Valid n S` says the connections `S` share no internal link and use at most `n` ports per switch.
  Prove that with `2n − 1 ≤ m`, a new request from ingress `i` to egress `e`, both with a free port,
  fits through some middle `k`: the circuit `⟨i, k, e⟩` is not already in `S`, and adding it keeps
  `S` valid without moving any existing connection.

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M334

/- MODEL: a 3-stage Clos switching fabric (Clos 1953; today's leaf–spine datacenter networks),
  reduced to this subset.
  · Switches: ingress and egress switches are both `Fin r`, middle switches are `Fin m`. Every
    ingress and every egress switch has `n` outside ports. A connection is the circuit
    `⟨i, k, e⟩ : Conn r m`, from an outside port of ingress `i` through middle `k` to an outside
    port of egress `e`; which port it uses at either end does not matter, only how many are used.
  · Links: one link from every ingress to every middle and from every middle to every egress, each
    carrying AT MOST ONE connection. Links are reliable. No failures.
  · Adding a connection ADDS it to `S`. Existing connections never MOVE (strict sense: no
    rearranging), and nothing is removed here.
  · One request at a time: a single insert into a valid state.
  · The only freedom is WHICH middle switch `k` carries the new connection.
-/

-- BEGIN SPEC
structure Conn (r m : ℕ) where
  ing : Fin r
  mid : Fin m
  eg : Fin r
  deriving DecidableEq

/-- Links carry at most one connection; switches use at most `n` ports. -/
def Valid {r m : ℕ} (n : ℕ) (S : Finset (Conn r m)) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x.ing = y.ing → x.mid = y.mid → x = y) ∧
  (∀ x ∈ S, ∀ y ∈ S, x.mid = y.mid → x.eg = y.eg → x = y) ∧
  (∀ a : Fin r, (S.filter (fun x => x.ing = a)).card ≤ n) ∧
  (∀ b : Fin r, (S.filter (fun x => x.eg = b)).card ≤ n)
-- END SPEC

/- SKELETON · clos_strict_nonblocking
  The spec theorem ends in `:=`, and the hole is the `sorry` on the line after `-- END SPEC`:
  replace it with `by` and indented tactics. Without `by`, Lean reads the first tactic as a term:
  `obtain ⟨h1, h2, h3, h4⟩ := hS` gives "Unknown identifier `obtain`".
  1. Take `hS` apart into its four clauses:                                             R1
  Counting: a middle switch free at both ends.
  2. The middles busy at ingress `i` are `Finset.image Conn.mid` of the connections at `i`;
     likewise at egress `e`. State `hlt`: their union has fewer elements than
     `(Finset.univ : Finset (Fin m))`. Prove it: go through the union bound, bound each image
     by its filter, count `univ`, and let omega combine `hi`, `he` and `hm`:  R2, R3, R4, R5, R6
  3. Pigeonhole: some `k` is in `univ` but not in the union:                             R7
     checkpoint   hk : k ∉ Finset.image Conn.mid ({x ∈ S | x.ing = i}) ∪ Finset.image Conn.mid ({x ∈ S | x.eg = e})
  4. Turn `hk` into two statements about the old connections:                            R8
     checkpoint   hk : (∀ x ∈ S, x.ing = i → ¬x.mid = k) ∧ ∀ x ∈ S, x.eg = e → ¬x.mid = k
  Checking: route the new connection through `k`.
  5. Supply `k`; split the goal into "not already in `S`" and the four clauses of `Valid`:  R9
     checkpoint   ⊢ { ing := i, mid := k, eg := e } ∉ S
  6. Not already in `S`: it would be an old connection at `i` through `k`, which step 4
     forbids:                                                                           R10
  7. Each link clause: `x` and `y` are each the new connection or an old one, 4 cases.
     Both new: rfl. One new, one old: contradicts step 4. Both old: `h1` or `h2`.  R11, R12, R13
  8. Each port clause: the filter of the insert is an `if`; split on it:            R14, R15
     checkpoint   ⊢ (insert { ing := i, mid := k, eg := e } ({x ∈ S | x.ing = a})).card ≤ n
     In the first case (`case pos`, the `then` branch) the switch is `i` itself (for the
     egress clause, `e`); the insert adds at most one, and `hi` (for the egress clause, `he`)
     leaves room for it:                                                       R16, R17, R18, R6
     In the second case (`case neg`) the filter is the old one:                 `h3` or `h4`
-/
-- BEGIN SPEC
theorem clos_strict_nonblocking {r m n : ℕ} (hm : 2 * n - 1 ≤ m) (S : Finset (Conn r m))
    (hS : Valid n S) (i e : Fin r)
    (hi : (S.filter (fun x => x.ing = i)).card < n)
    (he : (S.filter (fun x => x.eg = e)).card < n) :
    ∃ k : Fin m, (⟨i, k, e⟩ : Conn r m) ∉ S ∧ Valid n (insert ⟨i, k, e⟩ S) :=
-- END SPEC
  by
    obtain ⟨h1, h2, h3, h4⟩ := hS
    -- Counting: the middles busy at i or at e are fewer than m.
    have hlt : (Finset.image Conn.mid (S.filter (fun x => x.ing = i)) ∪
        Finset.image Conn.mid (S.filter (fun x => x.eg = e))).card <
        (Finset.univ : Finset (Fin m)).card := by
      refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_
      -- WHY: the image can only shrink; link injectivity is not needed for this bound.
      have hA := Finset.card_image_le (s := S.filter (fun x => x.ing = i)) (f := Conn.mid)
      have hB := Finset.card_image_le (s := S.filter (fun x => x.eg = e)) (f := Conn.mid)
      rw [Finset.card_univ, Fintype.card_fin]
      -- WHY: (n - 1) + (n - 1) < m needs n ≥ 1, which `hi` gives; omega handles `2 * n - 1`.
      omega
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp at hk
    -- Checking: route the new connection through k.
    refine ⟨k, ?_, ?_, ?_, ?_, ?_⟩
    -- WHY: an old copy of the new circuit would be a connection at `i` through `k`.
    · intro h
      exact hk.1 _ h rfl rfl
    · intro x hx y hy hxy hxy'
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exact absurd hxy'.symm (hk.1 y hy hxy.symm)
      · exact absurd hxy' (hk.1 x hx hxy)
      · exact h1 x hx y hy hxy hxy'
    · intro x hx y hy hxy hxy'
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exact absurd hxy.symm (hk.2 y hy hxy'.symm)
      · exact absurd hxy (hk.2 x hx hxy')
      · exact h2 x hx y hy hxy hxy'
    · intro a
      rw [Finset.filter_insert]
      split_ifs with ha
      · have hc := Finset.card_insert_le (⟨i, k, e⟩ : Conn r m) (S.filter (fun x => x.ing = a))
        -- WHY: `ha` is `{ ing := i, … }.ing = a`; without reducing the field, `subst` leaves it in
        -- the filter and omega cannot match that filter with the one in `hi`.
        simp only at ha
        subst ha
        omega
      · exact h3 a
    · intro b
      rw [Finset.filter_insert]
      split_ifs with hb
      · have hc := Finset.card_insert_le (⟨i, k, e⟩ : Conn r m) (S.filter (fun x => x.eg = b))
        simp only at hb
        subst hb
        omega
      · exact h4 b

end M334

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Count before you route. At most n − 1 middles are busy at ingress `i` (one per old connection
    there, R4) and at most n − 1 at egress `e`, so at most 2n − 2 < m in all (R3, R6): some middle
    is free at both ends (R7). Link injectivity (`h1`, `h2`) is not needed for the count. A middle
    free at `i` also makes `⟨i, k, e⟩` new: an old copy of it would use `k` at `i` (R10).
H2. `have hlt : (Finset.image Conn.mid (S.filter (fun x => x.ing = i)) ∪
      Finset.image Conn.mid (S.filter (fun x => x.eg = e))).card < (Finset.univ : Finset (Fin m)).card`,
    proved by `refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_`, two `have … := Finset.card_image_le
    (s := …) (f := Conn.mid)`, `rw [Finset.card_univ, Fintype.card_fin]` and `omega`. Then
    `obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt` and `simp at hk`.
H3. `refine ⟨k, ?_, ?_, ?_, ?_, ?_⟩`. Not in `S`: `intro h`, `exact hk.1 _ h rfl rfl`. Link
    clauses: `intro x hx y hy hxy hxy'`, `rw [Finset.mem_insert] at hx hy`,
    `rcases hx with rfl | hx <;> rcases hy with rfl | hy`, then four cases. Ingress clause:
    `rfl`; `exact absurd hxy'.symm (hk.1 y hy hxy.symm)`; `exact absurd hxy' (hk.1 x hx hxy)`;
    `exact h1 x hx y hy hxy hxy'`. Egress clause: the same with `hk.2`, `h2`, and `hxy`, `hxy'`
    swapped: `exact absurd hxy.symm (hk.2 y hy hxy'.symm)`, `exact absurd hxy (hk.2 x hx hxy')`.
    Port clauses: `intro a`, `rw [Finset.filter_insert]`, `split_ifs with ha`; in the first case
    `have := Finset.card_insert_le (⟨i, k, e⟩ : Conn r m) (S.filter (fun x => x.ing = a))`,
    `simp only at ha`, `subst ha`, `omega`; in the second, `exact h3 a`. Egress: `x.eg`, `h4`.
-/
