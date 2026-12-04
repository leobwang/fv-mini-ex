/- Guide for H188 (Sleator-Tarjan: LRU is k-competitive).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`G` with `g : … → G` is an arbitrary goal: those entries change the context and leave `G` alone.
The entries use objects of their own, NOT the exercise's `Run` and LRU: E166's `capped`, E168's
unbounded cache `coldMisses`, and the relation `Spend` below (a wallet paying a list of prices).
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics (E001–E033), E167 (`Run`) and E168 (`lruStep`/`lruMisses`). M315 proves
milestones 3 and 4 too; Parts 3 and 4 below repeat its entries, so M315 is not needed.
-/
import Mathlib

namespace H188Guide

/-- E166's placeholder: `x + 1`, capped at `c`. -/
def capped (c x : ℕ) : ℕ := min c (x + 1)

/-- E168's placeholder: misses of an unbounded cache; `seen` is what it holds, `σ` the requests. -/
def coldMisses : List ℕ → List ℕ → ℕ
  | _, [] => 0
  | seen, x :: σ => (if x ∈ seen then 0 else 1) + coldMisses (x :: seen) σ

/-- `Spend b σ n`: a wallet holding `b` coins pays the prices `σ` in order, head first, and tops up
`n` times. `pay` needs enough coins; `topup` is allowed only when the wallet cannot pay, and adds
some amount `t` (implicit: the conclusion does not mention it) before paying. -/
inductive Spend : ℕ → List ℕ → ℕ → Prop where
  | done (b : ℕ) : Spend b [] 0
  | pay {b x : ℕ} {σ : List ℕ} {n : ℕ} (hx : x ≤ b) (rest : Spend (b - x) σ n) :
      Spend b (x :: σ) n
  | topup {b x t : ℕ} {σ : List ℕ} {n : ℕ} (hx : b < x) (ht : x ≤ b + t)
      (rest : Spend (b + t - x) σ n) : Spend b (x :: σ) (n + 1)

/-! # Part R · Reference entries -/

/-! ## Part 1: unfolding, erasing and cutting lists -/

/-! ### R1. `rw [d]` (a definition with no pattern matching) · goal: the name `d` → its body -/
example (c x : ℕ) (P : ℕ → Prop) (h : P (min c (x + 1))) : P (capped c x) := by
  rw [capped]
  exact h

/-! ### R2. `rw [d]` (a definition by pattern matching) · goal: one call on `x :: σ` (or on `[]`)
→ the right-hand side of that case -/
example (seen σ : List ℕ) (x : ℕ) (P : ℕ → Prop)
    (h : P ((if x ∈ seen then 0 else 1) + coldMisses (x :: seen) σ)) :
    P (coldMisses seen (x :: σ)) := by
  rw [coldMisses]
  exact h

/-! ### R3. `obtain ⟨w, hw⟩ : ∃ w, Q w := proof` · context gains a witness `w` and `hw : Q w`
State the `∃` you want first; its proof may be a `by` block with a case split, as in milestone 1's `hR₂`. -/
example {α : Type} (Q : α → Prop) (a : α) (ha : Q a) (G : Prop) (g : ∀ w, Q w → G) : G := by
  obtain ⟨w, hw⟩ : ∃ w, Q w := ⟨a, ha⟩
  exact g w hw

/-! ### R4. `by_cases h : Q` · goal list: one goal with `h : Q`, one with `h : ¬Q`
`Q` may be compound: `by_cases hb : x ∉ l ∧ k ≤ l.length`. In the first goal,
`obtain ⟨h1, h2⟩ := hb` splits the `∧`. -/
example {α : Type} (x : α) (l : List α) (k : ℕ) (P : Prop)
    (hp : x ∉ l → k ≤ l.length → P) (hn : ¬(x ∉ l ∧ k ≤ l.length) → P) : P := by
  by_cases hb : x ∉ l ∧ k ≤ l.length
  · obtain ⟨h1, h2⟩ := hb
    exact hp h1 h2
  · exact hn hb

/-! ### R5. `List.erase_append_left`, `List.erase_append_right` · goal: erasing from `l₁ ++ l₂`
Left: `a ∈ l₁ → (l₁ ++ l₂).erase a = l₁.erase a ++ l₂` (the first copy is in `l₁`).
Right: `a ∉ l₁ → (l₁ ++ l₂).erase a = l₁ ++ l₂.erase a`. Both take `l₂` explicitly first. -/
example {α : Type} [DecidableEq α] (a : α) (l₁ l₂ : List α) (ha : a ∈ l₁) (P : List α → Prop)
    (h : P (l₁.erase a ++ l₂)) : P ((l₁ ++ l₂).erase a) := by
  rw [List.erase_append_left l₂ ha]
  exact h

example {α : Type} [DecidableEq α] (a : α) (l₁ l₂ : List α) (ha : a ∉ l₁) (P : List α → Prop)
    (h : P (l₁ ++ l₂.erase a)) : P ((l₁ ++ l₂).erase a) := by
  rw [List.erase_append_right l₂ ha]
  exact h

/-! ### R6. `List.erase_of_not_mem` · `a ∉ l → l.erase a = l` · goal: the erase disappears -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (ha : a ∉ l) (P : List α → Prop)
    (h : P l) : P (l.erase a) := by
  rw [List.erase_of_not_mem ha]
  exact h

/-! ### R7. `cases k with | zero => ?_ | succ k => ?_` · goal list: a goal about `k : ℕ` → one for
`0` and one for `k + 1`. Hypotheses about `k` change with it: `hk : m < k` becomes `hk : m < 0`. -/
example (m : ℕ) (P : ℕ → Prop) (hs : ∀ k, P (k + 1)) (k : ℕ) (hk : m < k) : P k := by
  cases k with | zero => ?_ | succ k => ?_
  · omega
  exact hs k

/-! ### R8. `omega` · closes linear arithmetic over `ℕ`, or any goal when the context is
contradictory (`hk : m < 0`). A term it does not understand (`l.length`, `f a`, `k * r`) is an
atom: one unknown number, the same every time it appears. `k * (r + 1)` is a different atom from
`k * r`: multiply out first (R44). -/
example (f : ℕ → ℕ) (a b k r : ℕ) (h1 : f a + 1 ≤ k * r + k) (h2 : b ≤ k) : b + f a ≤ k * r + 2 * k := by
  omega

/-! ### R9. `List.take_succ_cons` · goal: `(a :: as).take (i + 1)` → `a :: as.take i`
The length must be written `i + 1`: a plain `k` does not match (split it with R7 first). -/
example {α : Type} (a : α) (as : List α) (i : ℕ) (P : List α → Prop) (h : P (a :: as.take i)) :
    P ((a :: as).take (i + 1)) := by
  rw [List.take_succ_cons]
  exact h

/-! ### R10. `List.take_append` · goal: cutting `l₁ ++ l₂` → cut `l₁`, then cut `l₂` at what is left -/
example {α : Type} (i : ℕ) (l₁ l₂ : List α) (P : List α → Prop)
    (h : P (l₁.take i ++ l₂.take (i - l₁.length))) : P ((l₁ ++ l₂).take i) := by
  rw [List.take_append]
  exact h

/-! ### R11. `List.take_of_length_le` · `l.length ≤ i → l.take i = l` · goal: a cut that keeps all
Write `rw [List.take_of_length_le (by omega)]` to prove the length condition on the spot. -/
example {α : Type} (i : ℕ) (l : List α) (hl : l.length < i) (P : List α → Prop) (h : P l) :
    P (l.take i) := by
  rw [List.take_of_length_le (by omega)]
  exact h

/-! ## Part 2: taking a relation apart and putting it back together -/

/-! ### R12. `induction w generalizing b n with | nil => ?_ | cons y w ih => ?_` · goal list: a goal
about the list `w` → one for `[]` and one for `y :: w`. `generalizing b n` makes `ih` hold for EVERY
`b` and `n` (and takes the hypotheses that mention them along), not only the ones of the goal. -/
example (P : List ℕ → ℕ → ℕ → Prop) (h0 : ∀ b n, P [] b n)
    (hs : ∀ y w, (∀ b n, P w b n) → ∀ b n, P (y :: w) b n) (w : List ℕ) (b n : ℕ) : P w b n := by
  induction w generalizing b n with | nil => ?_ | cons y w ih => ?_
  · exact h0 b n
  exact hs y w ih b n

/-! ### R13. `cases h` for `h : Spend b (x :: σ) n` · goal list: one goal per constructor that can
end in `x :: σ`. `done` cannot (its list is `[]`), so it disappears. In each goal the index `n` is
replaced by the constructor's (`n✝ + 1` for `topup`). Name the parts with
`cases h with | pay hx rest => … | topup hx ht rest => …`, or with `case pay hx rest => …` after. -/
example (b x : ℕ) (σ : List ℕ) (n : ℕ) (h : Spend b (x :: σ) n) : x ≤ b ∨ 0 < n := by
  cases h
  case pay hx rest => exact Or.inl hx
  case topup hx ht rest => exact Or.inr (by omega)

/-! ### R14. `| @topup _ _ t _ _ hx ht rest => …` · context: names an IMPLICIT argument (`t`) too
Without `@`, `t` arrives as the inaccessible `t✝` and cannot be typed. With `@`, give one name (or
`_`) per argument in order: the implicits `{b x t σ n}`, then `hx ht rest`. -/
example (b x : ℕ) (σ : List ℕ) (n : ℕ) (h : Spend b (x :: σ) n) : x ≤ b ∨ ∃ t, x ≤ b + t := by
  cases h with
  | pay hx rest => exact Or.inl hx
  | @topup _ _ t _ _ hx ht rest => exact Or.inr ⟨t, ht⟩

/-! ### R15. `.pay hx (.done _)` · a proof of the relation built from constructors, as a term
The expected type says which `.pay` and `.done` are meant (`Spend.pay`, `Spend.done`); the implicit
arguments are read off it, and `_` is filled from the goal. -/
example (b x : ℕ) (hx : x ≤ b) : Spend b [x] 0 := by
  exact .pay hx (.done _)

/-! ### R16. `refine ⟨a, m, h1, ?_⟩` · goal: `∃ a m, Q a m ∧ R a m` in ONE flat tuple
Nested `∃` and `∧` take one tuple: witnesses first, then the proofs in order. Use `_` for a
witness Lean can read off a later proof, `?_` for a part you prove next, `by omega` inline. -/
example (b n : ℕ) (σ : List ℕ) (h : Spend b σ n) : ∃ b' n', Spend b' σ n' ∧ n = n' + 0 := by
  refine ⟨b, _, h, ?_⟩
  rfl

/-! ### R17. `obtain ⟨a, m, h1, h2⟩ := h` · context: a `∃ … ∧ …` fact → its witnesses and parts
`h` may be a lemma (or `ih`) applied to arguments: `obtain ⟨…⟩ := ih rest hC`. -/
example (n : ℕ) (Q R : ℕ → Prop) (h : ∃ a m, Q a ∧ R m ∧ n = a + m) (G : Prop)
    (g : ∀ a m, Q a → R m → n = a + m → G) : G := by
  obtain ⟨a, m, h1, h2, hn⟩ := h
  exact g a m h1 h2 hn

/-! ### R18. `Finset.mem_insert_self` · `a ∈ insert a s`, as a term -/
example {α : Type} [DecidableEq α] (a : α) (s : Finset α) : a ∈ insert a s := by
  exact Finset.mem_insert_self a s

/-! ### R19. `Finset.card_insert_of_notMem` · `a ∉ s → (insert a s).card = s.card + 1` -/
example {α : Type} [DecidableEq α] (a : α) (s : Finset α) (G : Prop) (ha : a ∉ s)
    (g : (insert a s).card = s.card + 1 → G) : G := by
  have h := Finset.card_insert_of_notMem ha
  exact g h

/-! ### R20. `Finset.card_insert_le` · `(insert a s).card ≤ s.card + 1`, with no condition -/
example {α : Type} [DecidableEq α] (a : α) (s : Finset α) (G : Prop)
    (g : (insert a s).card ≤ s.card + 1 → G) : G := by
  have h := Finset.card_insert_le a s
  exact g h

/-! ### R21. `Finset.card_erase_lt_of_mem` · `a ∈ s → (s.erase a).card < s.card` -/
example {α : Type} [DecidableEq α] (a : α) (s : Finset α) (G : Prop) (ha : a ∈ s)
    (g : (s.erase a).card < s.card → G) : G := by
  have h := Finset.card_erase_lt_of_mem ha
  exact g h

/-! ## Part 3: a relation with no top-ups (or no misses) -/

/-! ### R22. `generalize hc : 0 = n at h` · context: the fixed index `0` of `h` becomes a variable `n`
`induction h` needs every index of `h` to be a variable. `hc : 0 = n` remembers what `n` was. -/
example (b : ℕ) (σ : List ℕ) (G : Prop) (h : Spend b σ 0)
    (g : ∀ n, 0 = n → Spend b σ n → G) : G := by
  generalize hc : 0 = n at h
  exact g n hc h

/-! ### R23. `induction h with | done b => … | pay hx rest ih => … | topup => omega` · goal list:
one goal per constructor of the relation, and `hc` goes into every case. The recursive premise `rest`
gets an induction hypothesis `ih`; because `hc` mentions the index, `ih` needs it too: `ih hc`.
In `topup` the index is `n✝ + 1`, so `hc : 0 = n✝ + 1` and `omega` closes the case (R8). The
implicit arguments of a case arrive as `b✝ x✝ σ✝ n✝`. A wallet with no top-up pays at most `b`. -/
example (b : ℕ) (σ : List ℕ) (h : Spend b σ 0) : σ.sum ≤ b := by
  generalize hc : 0 = n at h
  induction h with
  | done b => simp
  | pay hx rest ih => ?_
  | topup => omega
  rw [List.sum_cons]
  have h1 := ih hc
  omega

/-! ### R24. `simp` · closes `[].toFinset ⊆ s`: the empty list requests nothing -/
example {α : Type} [DecidableEq α] (s : Finset α) : ([] : List α).toFinset ⊆ s := by
  simp

/-! ### R25. `List.toFinset_cons` · goal: `(a :: l).toFinset` → `insert a l.toFinset` -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (P : Finset α → Prop)
    (h : P (insert a l.toFinset)) : P (a :: l).toFinset := by
  rw [List.toFinset_cons]
  exact h

/-! ### R26. `Finset.insert_subset ha hs` · `a ∈ t → s ⊆ t → insert a s ⊆ t`, as a term -/
example {α : Type} [DecidableEq α] (a : α) (s t : Finset α) (ha : a ∈ t) (hs : s ⊆ t) :
    insert a s ⊆ t := by
  exact Finset.insert_subset ha hs

/-! ## Parts 4 and 5: counting the pages of a window -/

/-! ### R27. `rcases n with _ | n` · goal list: one goal for `n = 0`, one for `n + 1` -/
example (n : ℕ) (P : ℕ → Prop) (h0 : P 0) (hs : ∀ m, P (m + 1)) : P n := by
  rcases n with _ | n
  · exact h0
  · exact hs n

/-! ### R28. `Finset.erase_subset_erase a hst` · `s ⊆ t → s.erase a ⊆ t.erase a`: the element first -/
example {α : Type} [DecidableEq α] (a : α) (s t : Finset α) (G : Prop) (hst : s ⊆ t)
    (g : s.erase a ⊆ t.erase a → G) : G := by
  have h := Finset.erase_subset_erase a hst
  exact g h

/-! ### R29. `Finset.card_le_card` · `s ⊆ t → s.card ≤ t.card` -/
example {α : Type} (s t : Finset α) (G : Prop) (hst : s ⊆ t) (g : s.card ≤ t.card → G) : G := by
  have h := Finset.card_le_card hst
  exact g h

/-! ### R30. `List.toFinset_card_of_nodup` · `l.Nodup → l.toFinset.card = l.length` · goal -/
example {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (P : ℕ → Prop) (h : P l.length) :
    P l.toFinset.card := by
  rw [List.toFinset_card_of_nodup hl]
  exact h

/-! ### R31. `List.nodup_cons` · `(a :: l).Nodup ↔ a ∉ l ∧ l.Nodup`; `.mpr ⟨ha, hl⟩` builds it -/
example {α : Type} (a : α) (l : List α) (ha : a ∉ l) (hl : l.Nodup) : (a :: l).Nodup := by
  exact List.nodup_cons.mpr ⟨ha, hl⟩

/-! ### R32. `intro y hy`, then `simp only [List.mem_toFinset, List.mem_cons] at hy` · goal `s ⊆ t`
→ `y ∈ t` with `hy : y ∈ s`; then `hy` about a list's `toFinset` → plain list membership -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (t : Finset α) (ha : a ∈ t)
    (hl : ∀ y ∈ l, y ∈ t) : (a :: l).toFinset ⊆ t := by
  intro y hy
  simp only [List.mem_toFinset, List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact ha
  · exact hl y hy

/-! ### R33. `rcases hy with rfl | hy` · goal list: `hy : y = a ∨ y ∈ l` → one goal per side;
`rfl` substitutes the equation away (`y` is replaced everywhere) -/
example {α : Type} (a y : α) (l : List α) (P : α → Prop) (ha : P a) (hl : ∀ z ∈ l, P z)
    (hy : y = a ∨ y ∈ l) : P y := by
  rcases hy with rfl | hy
  · exact ha
  exact hl y hy

/-! ### R34. `Finset.card_erase_add_one` · `a ∈ s → (s.erase a).card + 1 = s.card` -/
example {α : Type} [DecidableEq α] (a : α) (s : Finset α) (G : Prop) (ha : a ∈ s)
    (g : (s.erase a).card + 1 = s.card → G) : G := by
  have h := Finset.card_erase_add_one ha
  exact g h

/-! ### R35. `rw [Finset.erase_insert_eq_erase] at h` · `(insert a s).erase a = s.erase a` · context -/
example {α : Type} [DecidableEq α] (a : α) (s : Finset α) (Q : Finset α → Prop)
    (h : Q ((insert a s).erase a)) : Q (s.erase a) := by
  rw [Finset.erase_insert_eq_erase] at h
  exact h

/-! ### R36. `Finset.card_pos.mpr ⟨a, ha⟩` · `0 < s.card` from one element `a ∈ s` -/
example {α : Type} (a : α) (s : Finset α) (G : Prop) (ha : a ∈ s) (g : 0 < s.card → G) : G := by
  have h := Finset.card_pos.mpr ⟨a, ha⟩
  exact g h

/-! ## Part 5: using the induction hypothesis at a new state -/

/-! ### R37. `rw [List.nil_append] at h` · context: `[] ++ l` → `l` inside `h` -/
example {α : Type} (l : List α) (Q : List α → Prop) (h : Q ([] ++ l)) : Q l := by
  rw [List.nil_append] at h
  exact h

/-! ### R38. `have h := ih (x := t) …` · context: a `∀ {x …}` hypothesis used at chosen values,
named, followed by its premises in order -/
example (Q : List ℕ → ℕ → Prop) (ih : ∀ {l : List ℕ} {m : ℕ}, l.length ≤ m → Q l m) (G : Prop)
    (g : Q [7] 1 → G) : G := by
  have h := ih (l := [7]) (m := 1) (by simp)
  exact g h

/-! ### R39. `(by simpa using h)` · proves a premise that is `h` up to `simp`'s normal form. Its main
use: the same list written with its appends grouped differently. `simp` turns `w ++ [x] ++ σ` and
`[] ++ σ` into `w ++ x :: σ` and `σ` (`List.append_assoc`, `List.singleton_append`,
`List.nil_append`), then `h` closes what is left. -/
example (b x n : ℕ) (w σ : List ℕ) (h : Spend b (w ++ x :: σ) n) : Spend b (w ++ [x] ++ σ) n := by
  simpa using h

example (b n : ℕ) (σ : List ℕ) (h : Spend b σ n) : Spend b ([] ++ σ) n := by
  simpa using h

/-! ### R40. `(by simp; omega)` · a length or card premise: `simp` computes the length of a
cons, a singleton, `[].erase a`, or the card of `insert a ∅`, and `omega` finishes from the context.
If `simp` alone closes the goal, `; omega` reports "no goals": drop it. -/
example (a k : ℕ) (l : List ℕ) (hk : l.length < k) : (a :: l).length ≤ k := by
  simp
  omega

example (a k : ℕ) (hk : 0 < k) : (insert a (∅ : Finset ℕ)).card ≤ k := by
  simp
  omega

/-! ### R41. `List.nodup_singleton` · `[a].Nodup`, as a term -/
example {α : Type} (a : α) : [a].Nodup := by
  exact List.nodup_singleton a

/-! ### R42. `simp only [List.erase_nil, List.length_singleton, List.singleton_append] at h ⊢` ·
context and goal: `[].erase a` → `[]`, `[a].length` → `1`, `[a] ++ l` → `a :: l` -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (f : List α → ℕ) (n : ℕ)
    (h : [a].length + f ([a] ++ l) ≤ n) : f (a :: [].erase a ++ l) + 1 ≤ n := by
  simp only [List.erase_nil, List.length_singleton, List.singleton_append] at h ⊢
  omega

/-! `List.append_nil` (`l ++ [] = l`) joins the list when the rest is empty, as in `[a] ++ []`. -/
example {α : Type} (a : α) (f : List α → ℕ) (n : ℕ)
    (h : [a].length + f ([a] ++ []) ≤ n) : 1 + f [a] ≤ n := by
  simp only [List.length_singleton, List.append_nil] at h
  exact h

/-! ### R43. `Nat.mul_le_mul_left k h` · `n ≤ m → k * n ≤ k * m`: the factor `k` comes first -/
example (k n m : ℕ) (h : n ≤ m) (G : Prop) (g : k * n ≤ k * m → G) : G := by
  have hm := Nat.mul_le_mul_left k h
  exact g hm

/-! ### R44. `rw [Nat.mul_add, Nat.mul_one] at hm` · context: `k * (r + 1)` → `k * r + k`, which
`omega` can use (R8) -/
example (k r : ℕ) (Q : ℕ → Prop) (hm : Q (k * (r + 1))) : Q (k * r + k) := by
  rw [Nat.mul_add, Nat.mul_one] at hm
  exact hm

/-! ### R45. `split_ifs` · goal list: one goal per branch of the `if` in the goal; the condition
(or its negation) is added as an unnamed `h✝`. `split_ifs <;> omega` closes both branches. -/
example {α : Type} [DecidableEq α] (x : α) (l : List α) (P : ℕ → Prop) (h0 : P 0) (h1 : P 1) :
    P (if x ∈ l then 0 else 1) := by
  split_ifs
  · exact h0
  · exact h1

/-! ### R46. `by_contra hc` · goal `Q` → goal `False`, with `hc : ¬Q` -/
example (a k : ℕ) (hb : ¬k ≤ a) : a < k := by
  by_contra hc
  exact hb (by omega)

/-! ### R47. `List.length_erase_of_mem`, `List.length_pos_of_mem` · the length after erasing a
member is one less (`ℕ` subtraction), and a list with a member is not empty -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (ha : a ∈ l) (P : ℕ → Prop)
    (h : P (l.length - 1)) : P (l.erase a).length := by
  rw [List.length_erase_of_mem ha]
  exact h

example {α : Type} (a : α) (l : List α) (ha : a ∈ l) (G : Prop) (g : 0 < l.length → G) : G := by
  have h := List.length_pos_of_mem ha
  exact g h

/-! ### R48. `hA.not_mem_erase`, `hA.erase a` · for `hA : l.Nodup`: `a ∉ l.erase a` (the only copy
is gone) and `(l.erase a).Nodup` -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (hA : l.Nodup) :
    (a :: l.erase a).Nodup := by
  exact List.nodup_cons.mpr ⟨hA.not_mem_erase, hA.erase a⟩

/-! ### R49. `List.mem_cons.mp hy`, `List.mem_of_mem_erase` · `y ∈ a :: l` → `y = a ∨ y ∈ l`;
`y ∈ l.erase a → y ∈ l` -/
example {α : Type} [DecidableEq α] (a y : α) (l : List α) (P : α → Prop) (ha : P a)
    (hl : ∀ z ∈ l, P z) (hy : y ∈ a :: l.erase a) : P y := by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ha
  exact hl y (List.mem_of_mem_erase hy)

/-! ### R50. `rw [if_pos (List.mem_append_left l₂ hx)]`, `rw [if_neg List.not_mem_nil]` · goal:
an `if` whose condition is proved (or refuted) on the spot → its branch.
`List.mem_append_left l₂ : a ∈ l₁ → a ∈ l₁ ++ l₂`; `List.not_mem_nil : a ∉ []`. -/
example {α : Type} [DecidableEq α] (a : α) (l₁ l₂ : List α) (hx : a ∈ l₁) (P : ℕ → Prop)
    (h : P 0) : P (if a ∈ l₁ ++ l₂ then 0 else 1) := by
  rw [if_pos (List.mem_append_left l₂ hx)]
  exact h

example {α : Type} [DecidableEq α] (a : α) (P : ℕ → Prop) (h : P 1) :
    P (if a ∈ ([] : List α) then 0 else 1) := by
  rw [if_neg List.not_mem_nil]
  exact h

/-! ### R51. `rw [List.length_cons] at h` · context: `(a :: l).length` → `l.length + 1` -/
example {α : Type} (a : α) (l : List α) (Q : ℕ → Prop) (h : Q (a :: l).length) :
    Q (l.length + 1) := by
  rw [List.length_cons] at h
  exact h

/-! ## Part 6: the first request -/

/-! ### R52. `cases σ with | nil => ?_ | cons p τ => ?_` · goal list: a goal about a list → one for
`[]` and one for `p :: τ`, with no induction hypothesis (unlike R12) -/
example (P : List ℕ → Prop) (h0 : P []) (hs : ∀ p τ, P (p :: τ)) (σ : List ℕ) : P σ := by
  cases σ with | nil => ?_ | cons p τ => ?_
  · exact h0
  exact hs p τ

/-! ### R53. `simp at hx` · closes the goal when `hx : a ∈ ∅`: `simp` turns it into `False` -/
example {α : Type} (a : α) (G : Prop) (hx : a ∈ (∅ : Finset α)) : G := by
  simp at hx

/-! ### R54. `rw [Finset.card_empty] at h` · context: `∅.card` → `0` -/
example {α : Type} (k : ℕ) (h : (∅ : Finset α).card < k) : 0 < k := by
  rw [Finset.card_empty] at h
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Split a wallet run at an append: R12, R13 (named alternatives), R15, R16, R17, R8
The first part `w` is paid from `b` with `n₁` top-ups; the rest `σ` from whatever is left.
`b n` are explicit here, so `ih` takes them explicitly: `ih _ _ rest`. With implicit `{b n}` (as in
the exercise's milestone) it is `ih rest`. -/
example (σ : List ℕ) (w : List ℕ) (b n : ℕ) (h : Spend b (w ++ σ) n) :
    ∃ b' n₁ n₂, Spend b w n₁ ∧ Spend b' σ n₂ ∧ n = n₁ + n₂ := by
  induction w generalizing b n with
  | nil => exact ⟨b, 0, n, .done b, h, by omega⟩
  | cons y w ih =>
    cases h with
    | pay hy rest =>
      obtain ⟨b', n₁, n₂, h1, h2, hn⟩ := ih _ _ rest
      exact ⟨b', n₁, n₂, .pay hy h1, h2, hn⟩
    | topup hy ht rest =>
      obtain ⟨b', n₁, n₂, h1, h2, hn⟩ := ih _ _ rest
      exact ⟨b', n₁ + 1, n₂, .topup hy ht h1, h2, by omega⟩

/-! ### W2. A bound by induction generalizing the start state: R12, R2, R38, R45, R8 -/
example (σ seen : List ℕ) : coldMisses seen σ ≤ σ.length := by
  induction σ generalizing seen with
  | nil => rw [coldMisses]; omega
  | cons x σ ih =>
    rw [coldMisses, List.length_cons]
    have h := ih (seen := x :: seen)
    split_ifs <;> omega

/-! ### W3. A set one bigger than `k` keeps `k` elements after erasing one: R18, R34, R35, R8 -/
example (s : Finset ℕ) (a k : ℕ) (h : k + 1 ≤ (insert a s).card) : k ≤ (s.erase a).card := by
  have e := Finset.card_erase_add_one (Finset.mem_insert_self a s)
  rw [Finset.erase_insert_eq_erase] at e
  omega

end H188Guide
