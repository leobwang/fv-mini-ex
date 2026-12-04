/- Guide for H187 (Belady's farthest-in-future is optimal).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The induction and case entries use the relation `Collect` below (a stamp collector who buys every
stamp not yet owned), NOT the exercise's `Run` or `FFRun`.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics, E167 (building a `Run`), M315/M316 (induction on a `Run`).
-/
import Mathlib

namespace H187Guide

/-- `Collect s l n`: owning the stamps `s`, a collector meets the stamps `l` in order, keeps every
stamp met, and buys each one not yet owned: `n` purchases in all. -/
inductive Collect : Finset ℕ → List ℕ → ℕ → Prop where
  | done (s : Finset ℕ) : Collect s [] 0
  | owned {s : Finset ℕ} {x : ℕ} {l : List ℕ} {n : ℕ}
      (hx : x ∈ s) (rest : Collect s l n) : Collect s (x :: l) n
  | buy {s : Finset ℕ} {x : ℕ} {l : List ℕ} {n : ℕ}
      (hx : x ∉ s) (rest : Collect (insert x s) l n) : Collect s (x :: l) (n + 1)

/-- A stand-in for a definition with a body, used by R4. -/
def firstAt (l : List ℕ) (p : ℕ) : ℕ := l.idxOf p

/-! # Part R · Reference entries -/

/-! ## Counting a cache after a swap -/

/-! ### R1. `rw [Finset.card_insert_of_notMem h]` · `x ∉ s → (insert x s).card = s.card + 1` · goal -/
example {α : Type} [DecidableEq α] (x : α) (s : Finset α) (hx : x ∉ s) (P : ℕ → Prop)
    (h : P (s.card + 1)) : P (insert x s).card := by
  rw [Finset.card_insert_of_notMem hx]
  exact h

/-! ### R2. `grind` on `∈`, `∉`, `≠` · closes membership facts that follow from the context
It knows `insert`, `erase` and equality, and combines the hypotheses by itself. -/
example {α : Type} [DecidableEq α] (x a v : α) (s : Finset α) (hx : x ∉ s) (hxa : x ≠ a) :
    x ∉ insert a (s.erase v) := by
  grind

/-! ### R3. `Finset.card_erase_add_one` · `v ∈ s → (s.erase v).card + 1 = s.card` · goal -/
example {α : Type} [DecidableEq α] (v : α) (s : Finset α) (hv : v ∈ s) (P : ℕ → Prop)
    (h : P s.card) : P ((s.erase v).card + 1) := by
  rw [Finset.card_erase_add_one hv]
  exact h

/-! ## The position of the next use -/

/-! ### R4. `unfold firstAt` · goal: the defined name → its body -/
example (l : List ℕ) (p : ℕ) (P : ℕ → Prop) (h : P (l.idxOf p)) : P (firstAt l p) := by
  unfold firstAt
  exact h

/-! ### R5. `by_cases h : y = p` · goal list: two goals, one with `h : y = p`, one with `h : ¬y = p` -/
example (y p : ℕ) (P : Prop) (h1 : y = p → P) (h2 : ¬y = p → P) : P := by
  by_cases h : y = p
  · exact h1 h
  · exact h2 h

/-! ### R6. `subst h` · context: `h : y = p` is used up, and `p` is replaced by `y` everywhere -/
example (y p : ℕ) (P : ℕ → ℕ → Prop) (h : y = p) (hy : P y y) : P y p := by
  subst h
  exact hy

/-! ### R7. `simp [h]` on `List.idxOf` of a cons · goal: the first step of the search is taken
With `h : ¬y = p` the head is skipped and `1` is added; with the head equal to `p` it is `0`. -/
example {α : Type} [DecidableEq α] (l : List α) (y p : α) (h : ¬y = p) (P : ℕ → Prop)
    (hP : P (l.idxOf p + 1)) : P ((y :: l).idxOf p) := by
  simp [h]
  exact hP

example {α : Type} [DecidableEq α] (l : List α) (p : α) (P : ℕ → Prop) (hP : P 0) :
    P ((p :: l).idxOf p) := by
  simp
  exact hP

/-! ## Induction on the request list, cases on the run -/

/-! ### R8. `induction l generalizing s n` · goal list: `nil` and `cons`, with `∀ s n` in the IH
`generalizing s n` puts `∀ s n` into the IH, so it can be used at a NEW set and count. Written
`induction l generalizing s n with | nil => … | cons x l ih => …` it names `x l ih` at once (W1). -/
example (l : List ℕ) (s : Finset ℕ) (n : ℕ) (h : Collect s l n) : n ≤ l.length := by
  induction l generalizing s n
  · cases h
    simp
  · rename_i x l ih
    cases h with
    | owned hx rest =>
      have := ih s n rest
      simp
      omega
    | buy hx rest =>
      have := ih (insert x s) _ rest
      simp
      omega

/-! ### R9. `cases h` on `h : Collect s (x :: l) n` · goal list: one goal per constructor that fits
`done` is gone (its list is `[]`, not `x :: l`). In `buy` the count `n` is replaced by `n✝ + 1`. -/
example (s : Finset ℕ) (x : ℕ) (l : List ℕ) (n : ℕ) (h : Collect s (x :: l) n) :
    x ∈ s ∨ 0 < n := by
  cases h
  · left
    assumption
  · right
    omega

/-! ### R10. `rcases Finset.mem_insert.1 h with rfl | h'` · goal list: `y = b` (substituted) or `y ∈ s`
With `rfl`, `b` disappears and `y` takes its place everywhere. -/
example {α : Type} [DecidableEq α] (y b : α) (s : Finset α) (h : y ∈ insert b s)
    (P : α → Finset α → Prop) (h1 : ∀ y, P y (insert y s)) (h2 : ∀ z, z ∈ s → P z (insert b s)) :
    P y (insert b s) := by
  rcases Finset.mem_insert.1 h with rfl | h'
  · exact h1 y
  · exact h2 y h'

/-! ### R11. `Finset.erase_insert` · `b ∉ s → (insert b s).erase b = s` · goal or `at h` -/
example {α : Type} [DecidableEq α] (b : α) (s : Finset α) (hb : b ∉ s) (P : Finset α → Prop)
    (h : P ((insert b s).erase b)) : P s := by
  rw [Finset.erase_insert hb] at h
  exact h

/-! ### R12. `rw [show A = B by grind] at h₁ h₂` · context: a set equation proved on the spot
`grind` proves equations between sets built by `insert` and `erase` when the membership facts it
needs are in the context (here `v ≠ b`). -/
example {α : Type} [DecidableEq α] (x b v : α) (s : Finset α) (hvb : v ≠ b) (P : Finset α → Prop)
    (h₁ : P (insert x ((insert b s).erase v))) (h₂ : (insert x ((insert b s).erase v)).card = 4) :
    P (insert b (insert x (s.erase v))) ∧ (insert b (insert x (s.erase v))).card = 4 := by
  rw [show insert x ((insert b s).erase v) = insert b (insert x (s.erase v)) by grind] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-! ## Taking a witness, giving a witness -/

/-! ### R13. `obtain ⟨m, hle, r⟩ := e` · context: `e : ∃ m, m ≤ n ∧ Q m` → `m`, `hle`, `r` -/
example (n : ℕ) (Q : ℕ → Prop) (e : ∃ m, m ≤ n ∧ Q m) (G : Prop)
    (g : ∀ m, m ≤ n → Q m → G) : G := by
  obtain ⟨m, hle, r⟩ := e
  exact g m hle r

/-! ### R14. `refine ⟨m, hle, Collect.buy (by grind) ?_⟩` · goal `∃ m, m ≤ n ∧ …` → the last `?_`
The witness, the bound and the constructor go in one term; `?_` is the premise left to prove.
`exact ⟨m, hle, …⟩` is the same with nothing left. -/
example (s : Finset ℕ) (x : ℕ) (l : List ℕ) (n : ℕ) (hx : x ∉ s)
    (r : Collect (insert x s) l n) : ∃ m, m ≤ n + 1 ∧ Collect s (x :: l) m := by
  refine ⟨n + 1, le_rfl, Collect.buy (by grind) ?_⟩
  exact r

/-! ### R15. `omega` with contradictory hypotheses · closes any goal
`s.card < k` and `s.card = k` cannot both hold; `omega` sees `s.card` as one number. -/
example {α : Type} (s : Finset α) (k : ℕ) (G : Prop) (hroom : s.card < k)
    (hk : s.card = k) : G := by
  omega

/-! ### R16. `simp [l₁, h₁] at h` · context: `h` simplified; if it becomes `False`, the goal is closed
Here `Ne.symm hab : b ≠ a` decides the first `if`; `simp` decides `b = b` by itself, and
`a + 1 ≤ 0` is `False`. -/
example (a b : ℕ) (hab : ¬a = b) (P : Prop)
    (h : (if b = a then 0 else a + 1) ≤ (if b = b then 0 else b + 1)) : P := by
  simp [Ne.symm hab] at h

/-! ## Induction on a run, against a second run -/

/-! ### R17. `induction h generalizing m` · goal list: one goal per constructor; `ih` has `∀ {m}`
The second fact `h2` mentions the first run's set and list, so Lean carries it into every goal and
into `ih`; `generalizing m` also frees its count, so `ih` takes a second run of any count. -/
example (s : Finset ℕ) (l : List ℕ) {n m : ℕ} (h : Collect s l n) (h2 : Collect s l m) :
    n ≤ n + m := by
  induction h generalizing m
  all_goals omega

/-! ### R18. `exact absurd h h'` · closes any goal from `h : A` and `h' : ¬A` -/
example (A : Prop) (G : Prop) (h : A) (h' : ¬A) : G := by
  exact absurd h h'

/-! ## A page to evict exists -/

/-! ### R19. `Finset.card_pos` · `0 < s.card ↔ s.Nonempty`; `.1` turns the count into nonemptiness -/
example {α : Type} (s : Finset α) (hs : 0 < s.card) (G : Prop) (g : s.Nonempty → G) : G := by
  have hne := Finset.card_pos.1 hs
  exact g hne

/-! ### R20. `obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image s f hne` · context: a maximizer `w` -/
example {α : Type} (s : Finset α) (f : α → ℕ) (hne : s.Nonempty) (G : Prop)
    (g : ∀ w ∈ s, (∀ u ∈ s, f u ≤ f w) → G) : G := by
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image s f hne
  exact g w hw hmax

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. More stamps never cost more: R8, R9 by name, R13, R14, R2
Induction on the list, generalizing both sets and the count; in each case the IH is used at the
sets AFTER the step. -/
example (l : List ℕ) (s t : Finset ℕ) (n : ℕ) (hst : s ⊆ t) (h : Collect s l n) :
    ∃ m, m ≤ n ∧ Collect t l m := by
  induction l generalizing s t n with
  | nil =>
    cases h
    exact ⟨0, le_rfl, Collect.done _⟩
  | cons x l ih =>
    cases h with
    | owned hx rest =>
      obtain ⟨m, hle, r⟩ := ih s t n hst rest
      exact ⟨m, hle, Collect.owned (hst hx) r⟩
    | @buy _ _ _ n hx rest =>
      by_cases hxt : x ∈ t
      · obtain ⟨m, hle, r⟩ := ih (insert x s) t n (by grind) rest
        exact ⟨m, by omega, Collect.owned hxt r⟩
      · obtain ⟨m, hle, r⟩ := ih (insert x s) (insert x t) n (by grind) rest
        refine ⟨m + 1, by omega, Collect.buy hxt ?_⟩
        exact r

/-! ### W2. Rename a set so the IH fits: R10, R11, R12
The IH speaks about `insert b T` for any `T`; a set equation turns the goal into that shape. -/
example {α : Type} [DecidableEq α] (x b v : α) (s : Finset α) (hv : v ∈ insert b s) (hb : b ∉ s)
    (hxb : x ≠ b) (P : Finset α → Prop) (hP : ∀ T, b ∉ T → P (insert b T)) (hP' : P (insert x s)) :
    P (insert x ((insert b s).erase v)) := by
  rcases Finset.mem_insert.1 hv with rfl | hvs
  · rw [Finset.erase_insert hb]
    exact hP'
  · rw [show insert x ((insert b s).erase v) = insert b (insert x (s.erase v)) by grind]
    exact hP _ (by grind)

/-! ### W3. Collecting is deterministic: R17 with named alternatives, R9, R18
`@` names the implicit arguments of a case; `_` skips the ones already in the context. -/
example (s : Finset ℕ) (l : List ℕ) {n m : ℕ} (h : Collect s l n) (h2 : Collect s l m) :
    n = m := by
  induction h generalizing m with
  | done s =>
    cases h2
    rfl
  | @owned s x l n hx rest ih =>
    cases h2 with
    | owned _ r => exact ih r
    | buy hx' => exact absurd hx hx'
  | @buy s x l n hx rest ih =>
    cases h2 with
    | owned hx' => exact absurd hx' hx
    | @buy _ _ _ m _ r =>
      have := ih r
      omega

/-! ### W4. A collector always has some count: R8, R5, then R14
Existence by induction on the list, generalizing the set. -/
example (l : List ℕ) (s : Finset ℕ) : ∃ n, Collect s l n := by
  induction l generalizing s with
  | nil => exact ⟨0, Collect.done s⟩
  | cons x l ih =>
    by_cases hx : x ∈ s
    · obtain ⟨n, hn⟩ := ih s
      exact ⟨n, Collect.owned hx hn⟩
    · obtain ⟨n, hn⟩ := ih (insert x s)
      exact ⟨n + 1, Collect.buy hx hn⟩

end H187Guide
