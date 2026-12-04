/- Guide for M346 (CuTe rank-2 layouts: non-overlapping strides are injective).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a clock tick `r + w * q`, a
scaled index bound, a pair function read through `Prod.swap`, doubling and halving on `Fin n`).
Assumed: Lean basics (E001–E033), E176 (`Nat` `/` and `%`) and M339 (`Function.Injective`).
-/
import Mathlib

namespace M346Guide

/-! # Part R · Reference entries -/

/-! ## Opening an injectivity goal on pairs -/

/-! ### R1. `rintro ⟨a0, a1⟩ ⟨b0, b1⟩ hab` on `Function.Injective f` (inputs are pairs) · goal →
`(a0, a1) = (b0, b1)`, context gains the four components and `hab : f (a0, a1) = f (b0, b1)` -/
example {α β γ : Type} (f : α × β → γ) (k : ∀ a0 b0 : α, ∀ a1 b1 : β,
    f (a0, a1) = f (b0, b1) → (a0, a1) = (b0, b1)) : Function.Injective f := by
  rintro ⟨a0, a1⟩ ⟨b0, b1⟩ hab
  exact k a0 b0 a1 b1 hab

/-! ### R2. `simp only [d] at h` · context: `h` with the definition `d` unfolded
`simp only` also computes `(x, y).1` to `x` and `(x, y).2` to `y`. -/
def tick (w : ℕ) (p : ℕ × ℕ) : ℕ := p.1 + w * p.2
example (w r q r' q' : ℕ) (h : tick w (r, q) = tick w (r', q')) (P : Prop)
    (k : r + w * q = r' + w * q' → P) : P := by
  simp only [tick] at h
  exact k h

/-! ## Bounding a scaled index -/

/-! ### R3. `Nat.le_sub_one_of_lt` · `a < b → a ≤ b - 1`
For `i : Fin n`, `i.isLt : ↑i < n` is the input, and the output is `↑i ≤ n - 1`. -/
example (n : ℕ) (i : Fin n) (P : Prop) (k : (i : ℕ) ≤ n - 1 → P) : P := by
  have h := Nat.le_sub_one_of_lt i.isLt
  exact k h

/-! ### R4. `Nat.mul_le_mul_left k` · `m ≤ n → k * m ≤ k * n` (the factor `k` is explicit) -/
example (k m n : ℕ) (hmn : m ≤ n) (P : Prop) (c : k * m ≤ k * n → P) : P := by
  have h := Nat.mul_le_mul_left k hmn
  exact c h

/-! ### R5. `lt_of_le_of_lt` · `a ≤ b → b < c → a < c` -/
example (a b c : ℕ) (hab : a ≤ b) (hbc : b < c) (P : Prop) (k : a < c → P) : P := by
  have h := lt_of_le_of_lt hab hbc
  exact k h

/-! ### R6. `Nat.zero_lt_of_lt` · `a < b → 0 < b` -/
example (a b : ℕ) (hab : a < b) (P : Prop) (k : 0 < b → P) : P := by
  have h := Nat.zero_lt_of_lt hab
  exact k h

/-! ## Reading the outer coordinate: divide both sides -/

/-! ### R7. `have e : g x = g y := by rw [hxy]` · context gains `e`: the same operation applied to
both sides of `hxy : x = y`
`rw [hxy]` turns every `x` into `y`, which leaves `g y = g y`; `rw` closes that by itself. -/
example (x y d : ℕ) (hxy : x = y) (P : Prop) (k : x / d = y / d → P) : P := by
  have e : x / d = y / d := by rw [hxy]
  exact k e

/-! ### R8. `Nat.add_mul_div_left x z hy` · `0 < y → (x + y * z) / y = x / y + z`
With `_ _`, one `rw` is instantiated at the FIRST match and rewrites only that term; a second
`rw` with the same lemma takes the next one. -/
example (x y z : ℕ) (hy : 0 < y) (P : ℕ → Prop) (h : P (x / y + z)) : P ((x + y * z) / y) := by
  rw [Nat.add_mul_div_left _ _ hy]
  exact h

/-! ### R9. `Nat.div_eq_of_lt` · `a < b → a / b = 0` -/
example (a b : ℕ) (hab : a < b) (P : ℕ → Prop) (h : P 0) : P (a / b) := by
  rw [Nat.div_eq_of_lt hab]
  exact h

/-! ### R10. `omega` · closes linear arithmetic over `ℕ`/`ℤ`, using the hypotheses
`0 + n` and `n * 1` are linear; it also proves side conditions such as `1 * (n - 1) < n`. -/
example (m n : ℕ) (e : 0 + m = 0 + n) : m = n := by
  omega

/-! ## Reading the inner coordinate: cancel -/

/-! ### R11. `rw [h] at h'` · context: `h'` with the left side of `h` replaced by its right side -/
example (a b c : ℕ) (h : a = b) (h' : c + a = 7) (P : Prop) (k : c + b = 7 → P) : P := by
  rw [h] at h'
  exact k h'

/-! ### R12. `Nat.add_right_cancel` · `n + m = k + m → n = k` -/
example (n m k : ℕ) (h : n + m = k + m) (P : Prop) (c : n = k → P) : P := by
  have e := Nat.add_right_cancel h
  exact c e

/-! ### R13. `Nat.eq_of_mul_eq_mul_left` · `0 < n → n * m = n * k → m = k` -/
example (n m k : ℕ) (hn : 0 < n) (h : n * m = n * k) (P : Prop) (c : m = k → P) : P := by
  have e := Nat.eq_of_mul_eq_mul_left hn h
  exact c e

/-! ## Equal pairs from equal coordinates -/

/-! ### R14. `Fin.ext` · `↑i = ↑j → i = j` (in `Fin n`) -/
example (n : ℕ) (i j : Fin n) (h : (i : ℕ) = j) : i = j := by
  exact Fin.ext h

/-! ### R15. `Prod.ext` · `p.1 = q.1 → p.2 = q.2 → p = q`
On `(a0, a1) = (b0, b1)` the two inputs are `a0 = b0` and `a1 = b1`. -/
example {α β : Type} (a0 b0 : α) (a1 b1 : β) (h0 : a0 = b0) (h1 : a1 = b1) :
    (a0, a1) = (b0, b1) := by
  exact Prod.ext h0 h1

/-! ## Reusing a theorem, and reading a function through `Prod.swap` -/

/-! ### R16. `exact thm x y hx hy` · closes the goal when `thm`'s conclusion unfolds to it
`exact` compares types up to unfolding definitions, so `Q alias` is accepted for `Q (lin 1 5)`.
`Nat.one_pos : 0 < 1`; `(by omega)` proves a side condition on the spot. -/
def lin (a b n : ℕ) : ℕ := b + a * n
def alias5 : ℕ → ℕ := lin 1 5
example (Q : (ℕ → ℕ) → Prop) (thm : ∀ a b : ℕ, 0 < a → a * 4 < b → Q (lin a b)) :
    Q alias5 := by
  exact thm 1 5 Nat.one_pos (by omega)

/-! ### R17. `i.pos` (`Fin.pos`) · context gains `0 < n` from any `i : Fin n`
`Fin 0` has no elements, so an element `i : Fin n` shows that `n` is positive. On a pair
`x : Fin m × Fin n`, write `x.1.pos : 0 < m` and `x.2.pos : 0 < n`. -/
example (n : ℕ) (i : Fin n) (P : Prop) (k : 0 < n → P) : P := by
  have h := i.pos
  exact k h

/-! ### R18. `funext c` · goal `f = g` (functions) → `f c = g c`, context gains `c` -/
example {α β : Type} (f g : α → β) (h : ∀ c, f c = g c) : f = g := by
  funext c
  exact h c

/-! ### R19. `simp [d]` on `(g ∘ Prod.swap) c` · goal: unfolds `d`, computes `∘` and `Prod.swap`
`(g ∘ Prod.swap) c` becomes `g (c.2, c.1)`, then `(x, y).1` becomes `x`; `1 * n` becomes `n`. -/
def wt (p : ℕ × ℕ) : ℕ := 1 * p.1 + 3 * p.2
example (c : ℕ × ℕ) (P : ℕ → Prop) (h : P (c.2 + 3 * c.1)) : P ((wt ∘ Prod.swap) c) := by
  simp [wt]
  exact h

/-! ### R20. `rw [add_comm]` · goal `a + b = b + a` closed
`add_comm : a + b = b + a`. The rewrite turns the first sum into the other order; both sides are
then the same and `rw` closes the goal. -/
example (a b : ℕ) : a + b = b + a := by
  rw [add_comm]

/-! ### R21. `Function.Injective.comp` · `Injective g → Injective f → Injective (g ∘ f)`
Dot notation: `hg.comp hf`. -/
example {α β γ : Type} (g : β → γ) (f : α → β) (hg : Function.Injective g)
    (hf : Function.Injective f) : Function.Injective (g ∘ f) := by
  exact hg.comp hf

/-! ### R22. `Prod.swap_injective` · `Function.Injective Prod.swap` (`Prod.swap (x, y) = (y, x)`) -/
example {α β : Type} : Function.Injective (Prod.swap : α × β → β × α) := by
  exact Prod.swap_injective

/-! ## Not injective: a collision -/

/-! ### R23. `intro hf` on `¬A` · goal `¬A` → `False`, context gains `hf : A` -/
example (A : Prop) (k : A → False) : ¬A := by
  intro hf
  exact k hf

/-! ### R24. `⟨k, by omega⟩ : Fin n` · an element of `Fin n` from a number and a proof of `k < n`
Inside a `have`, write the bound proof as `by omega`; the hypotheses (here `hn`) are in scope. -/
example (n : ℕ) (hn : 2 ≤ n) (P : Fin n → Prop) (h : ∀ i : Fin n, P i) : P ⟨n - 1, by omega⟩ := by
  exact h ⟨n - 1, by omega⟩

/-! ### R25. `have e := hf hcol` · from `hf : Function.Injective f` and `hcol : f x = f y`, the
context gains `e : x = y` -/
example {α β : Type} (f : α → β) (hf : Function.Injective f) (x y : α) (hcol : f x = f y)
    (P : Prop) (k : x = y → P) : P := by
  have e := hf hcol
  exact k e

/-! ### R26. `simp at e` · when `e` simplifies to `False`, the goal is closed
On an equation of pairs `simp` compares the components (`Prod.mk.injEq`), and of `Fin` literals
(`Fin.mk.injEq`, `0 = 1` in `Fin 2`). One false component makes `e` `False`. -/
example (n : ℕ) (hn : 2 ≤ n) (G : Prop)
    (e : ((⟨0, by omega⟩ : Fin n), (0 : Fin 2)) = (⟨0, by omega⟩, 1)) : G := by
  simp at e

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A clock tick `r + w * q` (`r < w`) determines its quotient `q` (R6, R7 → R8 → R9 → R10)
The first `rw [Nat.add_mul_div_left _ _ hw] at e` rewrites the left side of `e` (its first match);
the right side has other summands, so it needs the second `rw`. -/
example (w r q r' q' : ℕ) (hr : r < w) (hr' : r' < w) (h : r + w * q = r' + w * q') :
    q = q' := by
  have hw : 0 < w := Nat.zero_lt_of_lt hr
  have e : (r + w * q) / w = (r' + w * q') / w := by rw [h]
  rw [Nat.add_mul_div_left _ _ hw] at e
  rw [Nat.add_mul_div_left _ _ hw] at e
  rw [Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] at e
  omega

/-! ### W2. A scaled index stays below a bound (R3 → R4 → R5) -/
example (n m : ℕ) (i : Fin n) (h : 3 * (n - 1) < m) : 3 * (i : ℕ) < m := by
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 3 (Nat.le_sub_one_of_lt i.isLt)) h

/-! ### W3. Once the quotients agree, the remainders do too (R11 → R12 → R13) -/
example (w r q r' q' : ℕ) (hq : q = q') (h : 2 * r + w * q = 2 * r' + w * q') : r = r' := by
  rw [hq] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h)

/-! ### W4. A function equals another one read through `Prod.swap` (R18 → R19 → R20) -/
def code (p : ℕ × ℕ) : ℕ := 2 ^ p.1 + 3 ^ p.2
def edoc (p : ℕ × ℕ) : ℕ := 3 ^ p.1 + 2 ^ p.2
theorem edoc_eq : edoc = code ∘ Prod.swap := by
  funext c
  simp [edoc, code]
  rw [add_comm]

/-! ### W5. ... so it is injective when the original is (`rw [edoc_eq]`, then R21, R22) -/
example (hcode : Function.Injective code) : Function.Injective edoc := by
  rw [edoc_eq]
  exact hcode.comp Prod.swap_injective

/-! ### W6. A theorem that needs `0 < n`, used where no hypothesis gives it (intro, R17, R16)
`intro x y hxy` opens the injectivity goal; the input `x : Fin n` itself proves `0 < n`. -/
theorem dblInj (n : ℕ) (_hn : 0 < n) : Function.Injective fun i : Fin n => 2 * i.val :=
  fun _ _ h => Fin.ext (by simpa using h)
example (n : ℕ) : Function.Injective fun i : Fin n => 2 * i.val := by
  intro x y hxy
  have hn := x.pos
  exact dblInj n hn hxy

/-! ### W7. Not injective: halving on `Fin n` sends `0` and `1` to `0` (R23 → R24 → R25 → R26) -/
example (n : ℕ) (hn : 2 ≤ n) : ¬Function.Injective fun i : Fin n => i.val / 2 := by
  intro hf
  have hcol : (fun i : Fin n => i.val / 2) ⟨0, by omega⟩ = (fun i : Fin n => i.val / 2) ⟨1, by omega⟩ := by
    simp
  have e := hf hcol
  simp at e

end M346Guide
