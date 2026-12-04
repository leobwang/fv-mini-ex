/- Guide for H190 (Cache-oblivious transpose needs only compulsory misses).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The constructor entry uses the relation `Route` below (routes along a set of roads, as in E167),
and the unfolding entries use the list `halves` below, NOT the exercise's `Run` and `trace`.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics, E167 (the `Run` relation), M313 (lines of a scan) and M316 (counting new pages).
-/
import Mathlib

namespace H190Guide

/-- `Route E a b n`: travelling along the roads `E` (a road is a pair `(from, to)`) leads from town
`a` to town `b` over `n` roads. `via` goes through an intermediate town `m`. -/
inductive Route (E : Finset (ℕ × ℕ)) : ℕ → ℕ → ℕ → Prop where
  | arrive (a : ℕ) : Route E a a 0
  | road {a b : ℕ} (hab : (a, b) ∈ E) : Route E a b 1
  | via {a m b n : ℕ} (ham : (a, m) ∈ E) (rest : Route E m b n) : Route E a b (n + 1)

/-- `halves j a`: the numbers `a, a + 1, …, a + 2 ^ (j + 1) - 1`, built in two halves. A stand-in for
a list defined by recursion on a level `j`. -/
def halves : ℕ → ℕ → List ℕ
  | 0, a => [a, a + 1]
  | j + 1, a => halves j a ++ halves j (a + 2 ^ (j + 1))

/-! # Part R · Reference entries -/

/-! ## Induction on a list, with a variable kept free -/

/-! ### R1. `induction l generalizing s` · goal list: `nil` and `cons`; the hypothesis holds for EVERY `s`
Without `generalizing s`, the hypothesis would be about the old `s` only. A hypothesis that mentions
`l` (here `h`) is moved into the goal first, so the induction hypothesis takes it as an argument.
The names arrive inaccessible (`head✝ tail✝ tail_ih✝`); `induction l generalizing s with
| nil => … | cons x l ih => …` names them (W2). -/
example (l : List ℕ) (h : ∀ y ∈ l, y ≤ 1) (s : ℕ) : List.foldl (· + ·) s l ≤ s + l.length := by
  induction l generalizing s
  · simp
  · rename_i x l ih
    have h1 := ih (fun y hy => h y (by simp [hy])) (s + x)
    have h2 := h x (by simp)
    simp only [List.foldl_cons, List.length_cons]
    omega

/-! ### R2. `simpa using h` · closes the goal when `simp` brings the goal and `h` to the same form
Here `simp` removes `[] ++` and turns `([] : List α).toFinset \ C` into `∅`, of card `0`. -/
example {α : Type} [DecidableEq α] (Q : List α → ℕ → Prop) (σ : List α) (C : Finset α) (K : ℕ)
    (h : ∃ c, Q σ c ∧ c ≤ K) :
    ∃ c, Q ([] ++ σ) c ∧ c ≤ (([] : List α).toFinset \ C).card + K := by
  simpa using h

/-! ## The pages of a block -/

/-! ### R3. `rw [List.toFinset_cons] at h ⊢` · context and goal: `(x :: l).toFinset` → `insert x l.toFinset` -/
example {α : Type} [DecidableEq α] (x : α) (l : List α) (M : ℕ) (P : Finset α → Prop)
    (hb : (x :: l).toFinset.card ≤ M) (h : (insert x l.toFinset).card ≤ M → P (insert x l.toFinset)) :
    P (x :: l).toFinset := by
  rw [List.toFinset_cons] at hb ⊢
  exact h hb

/-! ### R4. `Finset.subset_insert` · `s ⊆ insert x s` · a term to pass on (explicit: `x`, then `s`) -/
example {α : Type} [DecidableEq α] (x : α) (s : Finset α) (G : Prop) (g : s ⊆ insert x s → G) :
    G := by
  have h0 := Finset.subset_insert x s
  exact g h0

/-! ### R5. `Finset.card_le_card` · `s ⊆ t → s.card ≤ t.card` · context gains it -/
example {α : Type} (s t : Finset α) (hst : s ⊆ t) (G : Prop) (g : s.card ≤ t.card → G) : G := by
  have h1 := Finset.card_le_card hst
  exact g h1

/-! ## Three cases at each request -/

/-! ### R6. `by_cases h : p` · goal list: one goal with `h : p`, one with `h : ¬p` -/
example {α : Type} (x : α) (C : Finset α) (G : Prop) (g1 : x ∈ C → G) (g2 : x ∉ C → G) : G := by
  by_cases hx : x ∈ C
  · exact g1 hx
  · exact g2 hx

/-! ### R7. `obtain ⟨c, h1, h2⟩ := h` · context: `h : ∃ c, A c ∧ B c` → `c`, `h1 : A c`, `h2 : B c` -/
example (A B : ℕ → Prop) (h : ∃ c, A c ∧ B c) (G : Prop) (g : ∀ c, A c → B c → G) : G := by
  obtain ⟨c, h1, h2⟩ := h
  exact g c h1 h2

/-! ### R8. `refine ⟨w, Route.via ham rest, ?_⟩` · goal `∃ k, R k ∧ B k` → `B w`; the relation is
built by a constructor applied to its premises. The count `w` must be the one the constructor
gives (`n + 1` for `via`). -/
example (E : Finset (ℕ × ℕ)) (a m b n K : ℕ) (ham : (a, m) ∈ E) (rest : Route E m b n)
    (hn : n ≤ K) : ∃ k, Route E a b k ∧ k ≤ K + 1 := by
  refine ⟨n + 1, Route.via ham rest, ?_⟩
  omega

/-! ### R9. `Finset.insert_sdiff_of_mem` · `x ∈ t → insert x s \ t = s \ t` · goal -/
example {α : Type} [DecidableEq α] (x : α) (s t : Finset α) (hx : x ∈ t) (P : Finset α → Prop)
    (h : P (s \ t)) : P (insert x s \ t) := by
  rw [Finset.insert_sdiff_of_mem _ hx]
  exact h

/-! ### R10. `Finset.card_insert_le` · `(insert x s).card ≤ s.card + 1` · context gains it
Explicit arguments: the element first, then the set. -/
example {α : Type} [DecidableEq α] (x : α) (s : Finset α) (G : Prop)
    (g : (insert x s).card ≤ s.card + 1 → G) : G := by
  have h1 := Finset.card_insert_le x s
  exact g h1

/-! ### R11. `simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hy ⊢` · context
and goal: membership in `\`, `insert`, `erase` → `∧`, `∨`, `=`, `≠` -/
example {α : Type} [DecidableEq α] (x y v : α) (s t : Finset α)
    (hy : y ∈ insert x (s \ t.erase v)) (P : Prop → Prop)
    (h : (y = x ∨ y ∈ s ∧ ¬(y ≠ v ∧ y ∈ t)) → P ((y = x ∨ y ∈ s) ∧ y ∉ t)) :
    P (y ∈ insert x s \ t) := by
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hy ⊢
  exact h hy

/-! ### R12. `grind` · closes a goal of `∧`, `∨`, `¬` that also needs an equation `y = x` used
to substitute. `tauto` (R17) treats `y = x` as an unknown statement and fails here. -/
example {α : Type} (x y : α) (s t : Finset α) (hx : x ∉ t) (hy : y = x ∨ (y ∈ s ∧ y ∉ t)) :
    y ∉ t := by
  grind

/-! ### R13. `simp` on `x ∉ s \ insert x t` · closes it: `x` is in `insert x t`, so not in the difference -/
example {α : Type} [DecidableEq α] (x : α) (s t : Finset α) : x ∉ s \ insert x t := by
  simp

/-! ### R14. `Finset.card_insert_of_notMem` · `x ∉ s → (insert x s).card = s.card + 1` · rewrite -/
example {α : Type} [DecidableEq α] (x : α) (s : Finset α) (hx : x ∉ s) (n : ℕ)
    (h1 : (insert x s).card ≤ n) : s.card + 1 ≤ n := by
  rw [Finset.card_insert_of_notMem hx] at h1
  exact h1

/-! ## A victim outside the block -/

/-! ### R15. `Finset.exists_mem_notMem_of_card_lt_card` · `s.card < t.card → ∃ e ∈ t, e ∉ s` · context
`t` has more elements than `s`, so one of them is missing from `s` (pigeonhole). -/
example {α : Type} (s t : Finset α) (hlt : s.card < t.card) (G : Prop)
    (g : ∀ e, e ∈ t → e ∉ s → G) : G := by
  obtain ⟨e, het, hes⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact g e het hes

/-! ### R16. `simp only [Finset.mem_insert, not_or] at h` · context: `v ∉ insert x s` → `¬v = x ∧ v ∉ s` -/
example {α : Type} [DecidableEq α] (x v : α) (s : Finset α) (hvb : v ∉ insert x s) (G : Prop)
    (g : ¬v = x ∧ v ∉ s → G) : G := by
  simp only [Finset.mem_insert, not_or] at hvb
  exact g hvb

/-! ### R17. `tauto` · closes a goal that follows from the hypotheses by `∧`, `∨`, `¬`, `→` alone -/
example {α : Type} (x v : α) (C : Finset α) (hvC : v = x ∨ v ∈ C) (hvb : ¬v = x ∧ v ∉ C → False)
    (hne : ¬v = x) : v ∈ C := by
  tauto

/-! ### R18. `Finset.card_erase_add_one` · `v ∈ s → (s.erase v).card + 1 = s.card` · context gains it -/
example {α : Type} [DecidableEq α] (v : α) (s : Finset α) (hv : v ∈ s) (G : Prop)
    (g : (s.erase v).card + 1 = s.card → G) : G := by
  have h2 := Finset.card_erase_add_one hv
  exact g h2

/-! ### R19. `omega` with `.card` terms · closes linear ℕ arithmetic; each `s.card` is one unknown -/
example {α : Type} (s t : Finset α) (c K : ℕ) (h1 : s.card + 1 ≤ t.card) (hc : c ≤ s.card + K) :
    c + 1 ≤ t.card + K := by
  omega

/-! ## Blocks one after another -/

/-! ### R20. `Finset.sdiff_subset (s := a) (t := b)` · `a \ b ⊆ a` · a term; its arguments are implicit,
so name them -/
example {α : Type} [DecidableEq α] (a b : Finset α) (G : Prop) (g : (a \ b).card ≤ a.card → G) :
    G := by
  have h1 := Finset.card_le_card (Finset.sdiff_subset (s := a) (t := b))
  exact g h1

/-! ### R21. `List.flatten_cons` · goal: `(l :: L).flatten` → `l ++ L.flatten` -/
example {α : Type} (l : List α) (L : List (List α)) (P : List α → Prop) (h : P (l ++ L.flatten)) :
    P (l :: L).flatten := by
  rw [List.flatten_cons]
  exact h

/-! ### R22. `List.length_cons`, then `Nat.add_one_mul` · goal: `(l :: L).length * m` → `L.length * m + m` -/
example {α : Type} (l : List α) (L : List (List α)) (m : ℕ) (P : ℕ → Prop)
    (h : P (L.length * m + m)) : P ((l :: L).length * m) := by
  rw [List.length_cons]
  rw [Nat.add_one_mul]
  exact h

/-! ## Unfolding a recursive list -/

/-! ### R23. `simp only [halves, List.mem_cons, List.not_mem_nil, or_false] at h` · context: membership in
the level-0 list → a disjunction of equations -/
example (a x : ℕ) (h : x ∈ halves 0 a) (G : Prop) (g : x = a ∨ x = a + 1 → G) : G := by
  simp only [halves, List.mem_cons, List.not_mem_nil, or_false] at h
  exact g h

/-! ### R24. `simp only [halves, List.mem_append] at h` · context: membership in level `j + 1` → `∨` of
the parts. `++` groups to the left, so four parts give `((A ∨ B) ∨ C) ∨ D` -/
example (j a x : ℕ) (h : x ∈ halves (j + 1) a) (G : Prop)
    (g : x ∈ halves j a ∨ x ∈ halves j (a + 2 ^ (j + 1)) → G) : G := by
  simp only [halves, List.mem_append] at h
  exact g h

/-! ### R25. `rcases h with ((h | h) | h) | h` · goal list: one goal per part of `((A ∨ B) ∨ C) ∨ D`
The pattern copies the grouping. Close four goals in order with `exacts [e₁, e₂, e₃, e₄]`. -/
example (A B C D G : Prop) (h : ((A ∨ B) ∨ C) ∨ D) (ga : A → G) (gb : B → G) (gc : C → G)
    (gd : D → G) : G := by
  rcases h with ((h | h) | h) | h
  exacts [ga h, gb h, gc h, gd h]

/-! ### R26. `pow_succ` · goal: `a ^ (n + 1)` → `a ^ n * a` -/
example (n : ℕ) (P : ℕ → Prop) (h : P (2 ^ n * 2)) : P (2 ^ (n + 1)) := by
  rw [pow_succ]
  exact h

/-! ### R27. `exact ⟨i, by omega, l, by omega, h⟩` · closes `∃ i < N, ∃ l < N, Q i l`
`∃ i < N, Q i` means `∃ i, i < N ∧ Q i`: the witness, then the bound, then the rest. -/
example (Q : ℕ → ℕ → Prop) (i l N : ℕ) (hi : i < N) (hl : l < N) (h : Q (N + i) l) :
    ∃ i < 2 * N, ∃ l < 2 * N, Q i l := by
  exact ⟨N + i, by omega, l, by omega, h⟩

/-! ### R28. `simpa only [add_assoc] using h` · closes the goal when the two differ only in how `+` groups
`add_assoc : a + b + c = a + (b + c)` regroups to the right everywhere, in `h` and in the goal. -/
example (x r i c t n : ℕ) (h : x = (r + t + i) * n + c) : x = (r + (t + i)) * n + c := by
  simpa only [add_assoc] using h

/-! ## Lines of a block -/

/-! ### R29. `simp only [List.mem_toFinset, List.mem_map] at hy` · context: `y` in the set of images
→ `∃ a ∈ l, f a = y` -/
example (l : List ℕ) (B y : ℕ) (hy : y ∈ (l.map (· / B)).toFinset) (G : Prop)
    (g : (∃ a ∈ l, a / B = y) → G) : G := by
  simp only [List.mem_toFinset, List.mem_map] at hy
  exact g hy

/-! ### R30. `obtain ⟨x, hx, rfl⟩ := hy` · context: the `∃` taken apart; `rfl` replaces `y` by `x / B`
everywhere -/
example (l : List ℕ) (B y : ℕ) (hy : ∃ a ∈ l, a / B = y) (P : ℕ → Prop)
    (h : ∀ x ∈ l, P (x / B)) : P y := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact h x hx

/-! ### R31. `simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]` · goal: membership in a
union of images of `range` → `(∃ a < N, f a = y) ∨ ∃ a < N, g a = y` -/
example (f g : ℕ → ℕ) (N y : ℕ) (h : (∃ a < N, f a = y) ∨ ∃ a < N, g a = y) :
    y ∈ (Finset.range N).image f ∪ (Finset.range N).image g := by
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  exact h

/-! ### R32. `left` / `right` · goal: `A ∨ B` → `A` (or `B`) -/
example (A B : Prop) (hb : B) : A ∨ B := by
  right
  exact hb

/-! ### R33. `Dvd.dvd.mul_left`, `Dvd.dvd.add` · `d ∣ b → d ∣ c * b`; `d ∣ b → d ∣ c → d ∣ b + c` · terms -/
example (d n r c : ℕ) (hn : d ∣ n) (hc : d ∣ c) : d ∣ r * n + c := by
  exact Dvd.dvd.add (Dvd.dvd.mul_left hn r) hc

/-! ### R34. `Nat.add_div_of_dvd_right` · `B ∣ a → (a + b) / B = a / B + b / B` · goal -/
example (a b B : ℕ) (hd : B ∣ a) (P : ℕ → Prop) (h : P (a / B + b / B)) : P ((a + b) / B) := by
  rw [Nat.add_div_of_dvd_right hd]
  exact h

/-! ### R35. `Nat.div_eq_of_lt` · `b < B → b / B = 0` · goal -/
example (b B : ℕ) (hb : b < B) (P : ℕ → Prop) (h : P 0) : P (b / B) := by
  rw [Nat.div_eq_of_lt hb]
  exact h

/-! ### R36. `Finset.card_union_le` · `(s ∪ t).card ≤ s.card + t.card` · context gains it -/
example (s t : Finset ℕ) (G : Prop) (g : (s ∪ t).card ≤ s.card + t.card → G) : G := by
  have h2 := Finset.card_union_le s t
  exact g h2

/-! ### R37. `Finset.card_image_le (s := …) (f := …)` · `(s.image f).card ≤ s.card` · context gains it;
the arguments are implicit, so name them -/
example (N : ℕ) (f : ℕ → ℕ) (G : Prop) (g : ((Finset.range N).image f).card ≤ (Finset.range N).card → G) :
    G := by
  have h3 := Finset.card_image_le (s := Finset.range N) (f := f)
  exact g h3

/-! ### R38. `rw [Finset.card_range] at h` · context: `(Finset.range N).card` → `N` -/
example (N : ℕ) (f : ℕ → ℕ) (h3 : ((Finset.range N).image f).card ≤ (Finset.range N).card) :
    ((Finset.range N).image f).card ≤ N := by
  rw [Finset.card_range] at h3
  exact h3

/-! ## Splitting a trace into blocks -/

/-! ### R39. `rw [List.mem_singleton] at hb` · context: `b ∈ [a]` → `b = a` -/
example (a b : List ℕ) (hb : b ∈ [a]) (P : List ℕ → Prop) (h : P a) : P b := by
  rw [List.mem_singleton] at hb
  rw [hb]
  exact h

/-! ### R40. `pow_dvd_pow 2 (Nat.le_add_right β j)` · `2 ^ β ∣ 2 ^ (β + j)` · a term
`pow_dvd_pow a : m ≤ n → a ^ m ∣ a ^ n`, and `Nat.le_add_right β j : β ≤ β + j`. -/
example (β j : ℕ) : 2 ^ β ∣ 2 ^ (β + j) := by
  exact pow_dvd_pow 2 (Nat.le_add_right β j)

/-! ### R41. `rw [← Nat.add_assoc, halves]` · goal: unfold a recursive definition at `β + (j + 1)`
The equation of `halves` needs the level in the form `_ + 1`. `β + (j + 1)` is not that form;
`← Nat.add_assoc` makes it `β + j + 1`. -/
example (β j a : ℕ) (P : List ℕ → Prop)
    (h : P (halves (β + j) a ++ halves (β + j) (a + 2 ^ (β + j + 1)))) :
    P (halves (β + (j + 1)) a) := by
  rw [← Nat.add_assoc, halves]
  exact h

/-! ### R42. `simp only [List.map_append, List.flatten_append, e1, e2]` · goal: `map` through `++`,
`flatten` through `++`, then the parts by their equations -/
example (f : ℕ → ℕ) (u v : List ℕ) (b1 b2 : List (List ℕ)) (e1 : u.map f = b1.flatten)
    (e2 : v.map f = b2.flatten) : (u ++ v).map f = (b1 ++ b2).flatten := by
  simp only [List.map_append, List.flatten_append, e1, e2]

/-! ### R43. `simp only [List.length_append, l1, l2]` · goal: the length of `++` → a sum of lengths -/
example (b1 b2 : List (List ℕ)) (j : ℕ) (l1 : b1.length = 4 ^ j) (l2 : b2.length = 4 ^ j) :
    (b1 ++ b2).length = 2 * 4 ^ j := by
  simp only [List.length_append, l1, l2]
  omega

/-! ## The final count -/

/-! ### R44. `obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h` · context: `h : β ≤ k` → `k` is replaced by
`β + j` everywhere -/
example (β k : ℕ) (h : β ≤ k) (P : ℕ → Prop) (hp : ∀ j, P (β + j)) : P k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  exact hp j

/-! ### R45. `dvd_zero` · `a ∣ 0` · a term -/
example (a : ℕ) : a ∣ 0 := by
  exact dvd_zero a

/-! ### R46. `Nat.mul_le_mul_right k h` · `h : a ≤ b` gives `a * k ≤ b * k` · context gains it
The factor `k` comes first. -/
example (a b k : ℕ) (h : a ≤ b) (G : Prop) (g : a * k ≤ b * k → G) : G := by
  have h1 := Nat.mul_le_mul_right k h
  exact g h1

/-! ### R47. `rw [← mul_pow]` · goal: `a ^ n * b ^ n` → `(a * b) ^ n`; then `norm_num` for `2 * 2 = 4` -/
example (n : ℕ) : (4 : ℕ) ^ n = 2 ^ n * 2 ^ n := by
  rw [← mul_pow]
  norm_num

/-! ### R48. `rw [pow_add, h2]` · goal: `a ^ (m + n)` → `a ^ m * a ^ n`, then `a ^ m` by its value -/
example (m n : ℕ) (h2 : (4 : ℕ) ^ m = 2 ^ m * 2 ^ m) (P : ℕ → Prop)
    (h : P (2 ^ m * 2 ^ m * 4 ^ n)) : P (4 ^ (m + n)) := by
  rw [pow_add, h2]
  exact h

/-! ### R49. `linarith` with products · closes a linear consequence; it multiplies out both sides first,
so `x * (2 * y) * y` and `2 * (y * y * x)` are the same term. `omega` cannot do this. -/
example (c x y : ℕ) (h1 : c * y ≤ x * (2 * y) * y) : c * y ≤ 2 * (y * y * x) := by
  linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. One request with a full cache, by counting (R15, R16, R17)
Three pages `{1, 2, 3}` fill the cache; the request `4` must evict, and the pages still needed are
`{4, 1}`. `insert 4 {1, 2, 3}` has 4 elements, `{4, 1}` only 2, so some cached page is not needed. -/
example (C S : Finset ℕ) (x : ℕ) (hlt : (insert x S).card < (insert x C).card) :
    ∃ v ∈ C, v ∉ S := by
  obtain ⟨v, hvC, hvb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, not_or] at hvC hvb
  have hv : v ∈ C := by tauto
  exact ⟨v, hv, hvb.2⟩

/-! ### W2. All four parts of a level-`j + 1` list lie in a range (R24, R25, R27-style bounds)
`halves j a` lies in `[a, a + 2 ^ (j + 1))`. -/
example (j a x : ℕ) (ih : ∀ b, x ∈ halves j b → b ≤ x ∧ x < b + 2 ^ (j + 1))
    (h : x ∈ halves (j + 1) a) : a ≤ x ∧ x < a + 2 ^ (j + 2) := by
  simp only [halves, List.mem_append] at h
  rw [pow_succ 2 (j + 1)]
  rcases h with h | h
  · have h1 := ih a h
    omega
  · have h1 := ih (a + 2 ^ (j + 1)) h
    omega

/-! ### W3. A row of `B` words that starts on a line boundary is one line (R33, R34, R35)
With `B ∣ n` and `B ∣ c`, the word `c + l` (for `l < B`) of row `r` lies in the same line as `c`. -/
example (B n r c l : ℕ) (hn : B ∣ n) (hc : B ∣ c) (hl : l < B) :
    (r * n + (c + l)) / B = (r * n + c) / B := by
  have hd : B ∣ r * n + c := Dvd.dvd.add (Dvd.dvd.mul_left hn r) hc
  rw [← add_assoc, Nat.add_div_of_dvd_right hd, Nat.div_eq_of_lt hl, Nat.add_zero]

/-! ### W4. Count a set through a union of two images (R5, R36, R37, R38, R19) -/
example (N : ℕ) (f g : ℕ → ℕ) (S : Finset ℕ)
    (hsub : S ⊆ (Finset.range N).image f ∪ (Finset.range N).image g) : S.card ≤ 2 * N := by
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((Finset.range N).image f) ((Finset.range N).image g)
  have h3 := Finset.card_image_le (s := Finset.range N) (f := f)
  have h4 := Finset.card_image_le (s := Finset.range N) (f := g)
  rw [Finset.card_range] at h3 h4
  omega

end H190Guide
