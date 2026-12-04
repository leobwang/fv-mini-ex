/- Guide for H198 (Tiled GEMM with ragged edges: masked loads and guarded stores).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a masked vector load `ldv`, a
vector summed in tiles of width 2, a warp/lane decode with 32 lanes, the flat id of a (warp, lane)
slot).
Assumed: Lean basics (E001–E033), E176 (`gid`, div/mod of a thread id) and M335 (`Matrix.mul_apply`,
`Matrix.of_apply`, `ext i j`, the kernel/launch model).
-/
import Mathlib

namespace H198Guide

/-- A masked vector load, Triton's `tl.load(x_ptr + k, mask=k < n, other=0)`: a stand-in. -/
def ldv {n : ℕ} (v : Fin n → ℤ) (k : ℕ) : ℤ :=
  if h : k < n then v ⟨k, h⟩ else 0

/-! # Part R · Reference entries -/

/-! ## Quotient and remainder -/

/-! ### R1. `have h1 := Nat.div_add_mod m n` · context: adds `n * (m / n) + m % n = m` -/
example (m n : ℕ) (P : Prop) (h : n * (m / n) + m % n = m → P) : P := by
  have h1 := Nat.div_add_mod m n
  exact h h1

/-! ### R2. `Nat.mod_lt m hn` · context: adds `m % n < n` (needs `hn : n > 0`) -/
example (m n : ℕ) (hn : 0 < n) (P : Prop) (h : m % n < n → P) : P := by
  have h2 := Nat.mod_lt m hn
  exact h h2

/-! ### R3. `rw [d]` · goal: a defined name `d x` → its body; a masked load becomes an `if h : …`
The definition must be applied to all its arguments. The body of a masked load is a dependent
`if`: the branch `v ⟨k, h⟩` may use the proof `h : k < n`. -/
example {n : ℕ} (v : Fin n → ℤ) (k : ℕ) (P : ℤ → Prop)
    (h : P (if h : k < n then v ⟨k, h⟩ else 0)) : P (ldv v k) := by
  rw [ldv]
  exact h

/-! ### R4. `omega` with a product as an atom · goal: closed
`omega` does linear arithmetic over ℕ and ℤ. A product of two variables, such as `n * (m / n)`, is
not linear: `omega` treats it as one unknown. So it can use it only if the SAME term is in a
hypothesis: `(m / n) * n` would be a different unknown. -/
example (m n : ℕ) (h1 : n * (m / n) + m % n = m) : n * (m / n) ≤ m := by
  omega

/-! ### R5. `Nat.div_lt_iff_lt_mul` · `0 < k → (x / k < y ↔ x < y * k)`: goal: `/` → `*` -/
example (x y k : ℕ) (hk : 0 < k) (h : x < y * k) : x / k < y := by
  rw [Nat.div_lt_iff_lt_mul hk]
  exact h

/-! ## Sums over `Finset.range` -/

/-! ### R6. `induction n with | zero => … | succ n ih => …` · goal list: `P 0`, then `P (n + 1)` with `ih : P n`
Here the `zero` case is closed at once, and `?_` leaves the `succ` case open to show it. -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) (n : ℕ) : P n := by
  induction n with
  | zero => exact h0
  | succ n ih => ?_
  exact hs n ih

/-! ### R7. `Finset.sum_range_succ` · goal: `∑ x ∈ range (n + 1), f x` → `∑ x ∈ range n, f x + f n`
`rw` rewrites the first sum whose bound is literally `_ + 1`; `range (b * (n + 1))` does not count. -/
example (f : ℕ → ℤ) (n : ℕ) (P : ℤ → Prop) (h : P (∑ x ∈ Finset.range n, f x + f n)) :
    P (∑ x ∈ Finset.range (n + 1), f x) := by
  rw [Finset.sum_range_succ]
  exact h

/-! ### R8. `Nat.mul_succ` · goal: `b * (n + 1)` → `b * n + b` -/
example (b n : ℕ) (P : ℕ → Prop) (h : P (b * n + b)) : P (b * (n + 1)) := by
  rw [Nat.mul_succ]
  exact h

/-! ### R9. `Finset.sum_range_add` · goal: `∑ x ∈ range (n + m), f x` → `∑ x ∈ range n, f x + ∑ x ∈ range m, f (n + x)` -/
example (f : ℕ → ℤ) (n m : ℕ) (P : ℤ → Prop)
    (h : P (∑ x ∈ Finset.range n, f x + ∑ x ∈ Finset.range m, f (n + x))) :
    P (∑ x ∈ Finset.range (n + m), f x) := by
  rw [Finset.sum_range_add]
  exact h

/-! ### R10. `simp only [Nat.add_comm c]` · goal: `c + x` → `x + c` INSIDE `∑ x, …`
`x` is the bound variable, so `rw [Nat.add_comm c]` cannot reach `c + x`. Giving `c` says
which additions to swap. -/
example (f : ℕ → ℤ) (c m : ℕ) (P : ℤ → Prop) (h : P (∑ x ∈ Finset.range m, f (x + c))) :
    P (∑ x ∈ Finset.range m, f (c + x)) := by
  simp only [Nat.add_comm c]
  exact h

/-! ### R11. `symm` · goal: `a = b` → `b = a` -/
example (a b : ℤ) (h : b = a) : a = b := by
  symm
  exact h

/-! ### R12. `apply Finset.sum_subset` · goal list: a sum over `s₁` equals the sum over a bigger `s₂`
when the extra terms are 0. Two goals: `s₁ ⊆ s₂`, and "every extra term is 0". -/
example (s₁ s₂ : Finset ℕ) (f : ℕ → ℤ) (h1 : s₁ ⊆ s₂) (h0 : ∀ x ∈ s₂, x ∉ s₁ → f x = 0) :
    ∑ x ∈ s₁, f x = ∑ x ∈ s₂, f x := by
  apply Finset.sum_subset
  · exact h1
  · exact h0

/-! ### R13. `Finset.range_subset_range` · `range n ⊆ range m ↔ n ≤ m`: goal: subset → `≤`
As a term: `Finset.range_subset_range.mpr h` proves the subset from `h : n ≤ m`. -/
example (n m : ℕ) (h : n ≤ m) : Finset.range n ⊆ Finset.range m := by
  rw [Finset.range_subset_range]
  exact h

/-! ### R14. `simp only [Finset.mem_range, not_lt] at hk` · context: `k ∉ range n` → `n ≤ k`
`simpa using hk` does the same to `hk` and then closes the goal with it. -/
example (k n : ℕ) (hk : k ∉ Finset.range n) : n ≤ k := by
  simp only [Finset.mem_range, not_lt] at hk
  exact hk

/-! ## From `range` sums to matrix entries -/

/-! ### R15. `Matrix.mul_apply` · goal: entry of a product → a sum over the middle index (M335) -/
example {l m n : Type} [Fintype m] (A : Matrix l m ℤ) (B : Matrix m n ℤ) (i : l) (k : n)
    (P : ℤ → Prop) (h : P (∑ j, A i j * B j k)) : P ((A * B) i k) := by
  rw [Matrix.mul_apply]
  exact h

/-! ### R16. `Fin.sum_univ_eq_sum_range` · `∑ i : Fin n, f ↑i = ∑ i ∈ range n, f i`; used right to left
`↑i` is the natural number of `i : Fin n`. Right to left (`←`) it turns a `range` sum into a sum
over `Fin n`, the index type of a matrix. -/
example (f : ℕ → ℤ) (n : ℕ) (P : ℤ → Prop) (h : P (∑ i : Fin n, f ↑i)) :
    P (∑ i ∈ Finset.range n, f i) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact h

/-! ### R17. `apply Finset.sum_congr rfl` · goal: two sums over the same set → equal terms
Then `intro x hx` names the index and its membership. -/
example (s : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ x ∈ s, f x = g x) :
    ∑ x ∈ s, f x = ∑ x ∈ s, g x := by
  apply Finset.sum_congr rfl
  intro x hx
  exact h x hx

/-! ### R18. `rw [dif_pos hc]` · goal: `if h : c then t h else e` → `t hc` (the mask is true) -/
example {n : ℕ} (v : Fin n → ℤ) (k : ℕ) (hk : k < n) (P : ℤ → Prop) (h : P (v ⟨k, hk⟩)) :
    P (if h : k < n then v ⟨k, h⟩ else 0) := by
  rw [dif_pos hk]
  exact h

/-! ## Flat addresses: `finProdFinEquiv` -/

/-! ### R19. `obtain ⟨⟨-, h2⟩, -, h4⟩ := h` · context: split `∧`s, `-` drops a part -/
example (A B C D : Prop) (h : (A ∧ B) ∧ C ∧ D) : B ∧ D := by
  obtain ⟨⟨-, h2⟩, -, h4⟩ := h
  exact ⟨h2, h4⟩

/-! ### R20. `(finProdFinEquiv (x, y)).isLt` · goal: closed; an address built from in-range parts is `< m * n`
`finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)` sends `(x, y)` to the address with value
`↑y + n * ↑x` ("offset + width * block"), BY DEFINITION. `.isLt` is the bound every `Fin` element
carries. Packing `r`, `c` as `⟨r, hr⟩ : Fin m` needs the bound `hr : r < m`. -/
example (m n r c : ℕ) (hr : r < m) (hc : c < n) : c + n * r < m * n := by
  exact (finProdFinEquiv (⟨r, hr⟩, ⟨c, hc⟩)).isLt

/-! ### R21. `Nat.pos_of_lt_mul_left` · `a < b * c → 0 < c`: context: a size is not 0 -/
example (a b c : ℕ) (h : a < b * c) (P : Prop) (hP : 0 < c → P) : P := by
  have hc := Nat.pos_of_lt_mul_left h
  exact hP hc

/-! ## Exactly one -/

/-! ### R22. `refine ⟨w, ?_, ?_⟩` on `∃! x, p x` · goal list: `p w`, and every `y` with `p y` is `w`
`∃! x, p x` ("exactly one x") means `∃ x, p x ∧ ∀ y, p y → y = x`. Both goals show `p` as a
`fun` applied to its argument. -/
example (n : ℕ) (hex : n % 32 < 32 ∧ n % 32 + 32 * (n / 32) = n)
    (huniq : ∀ y : ℕ × ℕ, y.2 < 32 ∧ y.2 + 32 * y.1 = n → y = (n / 32, n % 32)) :
    ∃! p : ℕ × ℕ, p.2 < 32 ∧ p.2 + 32 * p.1 = n := by
  refine ⟨(n / 32, n % 32), ?_, ?_⟩
  · exact hex
  · exact huniq

/-! ### R23. `dsimp only` · goal: `(fun p => …) (a, b)` → the body with `p.1 := a`, `p.2 := b`
`at h` does the same to a hypothesis. `rw [d]` fails on `d` until the `fun` is applied. -/
example (a b n : ℕ) (P : Prop) (h : P → b < 32 ∧ b + 32 * a = n) (hP : P) :
    (fun p : ℕ × ℕ => p.2 < 32 ∧ p.2 + 32 * p.1 = n) (a, b) := by
  dsimp only
  exact h hP

/-! ### R24. `Nat.mod_add_div` · goal: `m % k + k * (m / k)` → `m` (re-encode a decoded index) -/
example (m k : ℕ) (P : ℕ → Prop) (h : P m) : P (m % k + k * (m / k)) := by
  rw [Nat.mod_add_div]
  exact h

/-! ### R25. `rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h` · context: a nested pair `y` → its four parts, and the hypothesis -/
example (Q : ℕ → ℕ → ℕ → ℕ → Prop) (R : (ℕ × ℕ) × (ℕ × ℕ) → Prop)
    (hR : ∀ a b c d, Q a b c d → R ((a, b), (c, d))) :
    ∀ y : (ℕ × ℕ) × (ℕ × ℕ), Q y.1.1 y.1.2 y.2.1 y.2.2 → R y := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
  exact hR a b c d h

/-! ### R26. `Nat.div_mod_unique` · `0 < b → (a / b = d ∧ a % b = c ↔ c + b * d = a ∧ c < b)`
Quotient and remainder are unique: `.mpr` turns `c + b * d = a` and `c < b` into `a / b = d` and
`a % b = c`. The encoding `c + b * d` is the topic's "offset + width * block". -/
example (a b c d : ℕ) (hb : 0 < b) (he : c + b * d = a) (hc : c < b) (P : Prop)
    (h : a / b = d → a % b = c → P) : P := by
  obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hb).mpr ⟨he, hc⟩
  exact h h1 h2

/-! ## Equal addresses, equal pairs -/

/-! ### R27. `finProdFinEquiv.injective (Fin.ext he)` · context: equal addresses → equal pairs
An `Equiv` is injective: `e.injective : e x = e y → x = y`. `Fin.ext` turns an equation of values
`he : ↑u = ↑v` into `u = v` in `Fin (m * n)`; the value of `finProdFinEquiv (⟨r, hr⟩, ⟨c, hc⟩)` is
`c + n * r` by definition (R20), so `he` may be stated with that sum. Write the left pair with its
type: `injective` cannot guess it from the sum. -/
example {m n : ℕ} (r c : ℕ) (hr : r < m) (hc : c < n) (y : Fin m × Fin n)
    (he : c + n * r = ↑(finProdFinEquiv y)) (P : Prop)
    (h : ((⟨r, hr⟩, ⟨c, hc⟩) : Fin m × Fin n) = y → P) : P := by
  have key : ((⟨r, hr⟩, ⟨c, hc⟩) : Fin m × Fin n) = y := finProdFinEquiv.injective (Fin.ext he)
  exact h key

/-! ### R28. `simp only [Prod.mk.injEq, Fin.ext_iff] at key` · context: pair equation → value equations
`Prod.mk.injEq`: `(a, b) = (c, d)` is `a = c ∧ b = d`. `Fin.ext_iff`: `x = y` in `Fin n` is
`↑x = ↑y`; the value of `⟨r, hr⟩` is `r`, which `simp` shows directly. Then R19 splits the `∧`. -/
example {m n : ℕ} (r c : ℕ) (hr : r < m) (hc : c < n) (x : Fin m) (y : Fin n)
    (key : ((⟨r, hr⟩, ⟨c, hc⟩) : Fin m × Fin n) = (x, y)) : r = ↑x ∧ c = ↑y := by
  simp only [Prod.mk.injEq, Fin.ext_iff] at key
  exact key

/-! ## Rewriting with lemmas about a function `f` -/

/-! ### R29. `rw [lemma (fun i => …)]` · goal: give `f` when the lemma's side reads `f (i + 1)`
`Finset.sum_range_succ'` is `∑ i ∈ range (n + 1), f i = ∑ i ∈ range n, f (i + 1) + f 0`. Right to
left, the pattern `?f (i + 1)` does not tell `rw` what `?f` is, so `rw [← Finset.sum_range_succ']`
fails with "did not find an occurrence". Passing `f` makes the pattern concrete. -/
example (g : ℕ → ℤ) (n : ℕ) (P : ℤ → Prop) (h : P (∑ i ∈ Finset.range (n + 1), g i * 2)) :
    P (∑ i ∈ Finset.range n, g (i + 1) * 2 + g 0 * 2) := by
  rw [← Finset.sum_range_succ' (fun i => g i * 2)]
  exact h

/-! ### R30. `rw [lemma h₁]` with a hypothesis left out · goal list: the rewritten goal, then the missing hypothesis
`Finset.sum_subset h1 h0` needs two proofs; given only `h1`, `rw` rewrites and adds the
"extra terms are 0" fact as a NEW goal after the main one. -/
example (s₁ s₂ : Finset ℕ) (f : ℕ → ℤ) (h1 : s₁ ⊆ s₂) (h0 : ∀ x ∈ s₂, x ∉ s₁ → f x = 0)
    (P : ℤ → Prop) (h : P (∑ x ∈ s₂, f x)) : P (∑ x ∈ s₁, f x) := by
  rw [Finset.sum_subset h1]
  · exact h
  · exact h0

/-! ### R31. `rw [dif_neg hc]` · goal: `if h : c then t h else e` → `e` (the mask is false)
The proof of `¬c` can be `(by omega)` when `c` is linear arithmetic. -/
example {n : ℕ} (v : Fin n → ℤ) (k : ℕ) (hk : n ≤ k) (P : ℤ → Prop) (h : P 0) :
    P (if h : k < n then v ⟨k, h⟩ else 0) := by
  rw [dif_neg (by omega)]
  exact h

/-! ### R32. `apply hqr` · goal: the conclusion `R` of `hqr : Q → R` → its hypothesis `Q` -/
example (Q R : Prop) (hqr : Q → R) (hq : Q) : R := by
  apply hqr
  exact hq

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Rounding down a thread id never loses more than a block: R1, R2, then R4 -/
example (m n : ℕ) (hn : 0 < n) : m < n * (m / n) + n := by
  have h1 := Nat.div_add_mod m n
  have h2 := Nat.mod_lt m hn
  omega

/-! ### W2. A vector summed in tiles of width 2 is the flat sum: R6, R7, R8 -/
example (f : ℕ → ℤ) (g : ℕ) :
    ∑ t ∈ Finset.range g, (f (2 * t) + f (2 * t + 1)) = ∑ k ∈ Finset.range (2 * g), f k := by
  induction g with
  | zero => simp
  | succ g ih => ?_
  rw [Finset.sum_range_succ, ih, Nat.mul_succ]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

/-! ### W3. A masked vector load summed over `range n` is the plain sum: R16, R17, R3, R18 -/
example {n : ℕ} (v : Fin n → ℤ) : ∑ k ∈ Finset.range n, ldv v k = ∑ k, v k := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [ldv, dif_pos k.2]

/-! ### W4. Each thread id has exactly one (warp, lane) with 32 lanes: R22–R26, R19 -/
example (n : ℕ) : ∃! p : ℕ × ℕ, p.2 < 32 ∧ p.2 + 32 * p.1 = n := by
  refine ⟨(n / 32, n % 32), ?_, ?_⟩
  · dsimp only
    rw [Nat.mod_add_div]
    exact ⟨Nat.mod_lt n (by norm_num), rfl⟩
  · rintro ⟨w, l⟩ h
    dsimp only at h
    obtain ⟨hl, he⟩ := h
    obtain ⟨h1, h2⟩ := (Nat.div_mod_unique (by norm_num)).mpr ⟨he, hl⟩
    rw [h1, h2]

/-! ### W5. Two (warp, lane) slots with the same flat thread id are the same slot: R27, R28 -/
example (w l w' l' : ℕ) (hw : w < 4) (hl : l < 32) (hw' : w' < 4) (hl' : l' < 32)
    (h : l + 32 * w = l' + 32 * w') : w = w' ∧ l = l' := by
  have key : ((⟨w, hw⟩, ⟨l, hl⟩) : Fin 4 × Fin 32) = (⟨w', hw'⟩, ⟨l', hl'⟩) :=
    finProdFinEquiv.injective (Fin.ext h)
  simp only [Prod.mk.injEq, Fin.ext_iff] at key
  exact key

end H198Guide
