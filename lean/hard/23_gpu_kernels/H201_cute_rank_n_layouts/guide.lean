/- Guide for H201 (CuTe rank-n layouts: injectivity and compact bijections).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's: the list sum `tot`, the
pointwise order `PwLe` on two lists, and a clock `r + 60 * m` (seconds plus 60 times minutes).
Assumed: Lean basics (E001–E033), E176 (`Nat` `/` and `%`) and M346 (rank-2 layouts, R7–R9 there).
-/
import Mathlib

namespace H201Guide

/-! ## Stand-ins used below (not the exercise's objects) -/

/-- The sum of a list, written head-last: `tot (x :: xs) = tot xs + x`. -/
def tot : List ℕ → ℕ
  | [] => 0
  | x :: xs => tot xs + x

/-- `PwLe xs ys`: the lists have the same length and `xs` is below `ys` entry by entry. -/
def PwLe : List ℕ → List ℕ → Prop
  | [], [] => True
  | x :: xs, y :: ys => x ≤ y ∧ PwLe xs ys
  | _, _ => False

/-! # Part R · Reference entries -/

/-! ## Induction on a list, and splitting the second list -/

/-! ### R1. `induction l generalizing n with | nil => ?_ | cons a l ih => ?_` · goal list and context
Two goals: `l = []` and `l = a :: l`. `generalizing n` takes `n` out first and puts it back in each
case, so `ih` holds for EVERY `n`, not only the one in the context. Hypotheses that mention `l` (such as
`h : Q l`) come along by themselves: `ih` then reads `Q l → …`. -/
example {α : Type} (P : List α → ℕ → Prop) (h0 : ∀ n, P [] n)
    (h1 : ∀ a l, (∀ n, P l n) → ∀ n, P (a :: l) n) (l : List α) (n : ℕ) : P l n := by
  induction l generalizing n with | nil => ?_ | cons a l ih => ?_
  · exact h0 n
  · exact h1 a l ih n

/-! ### R2. `obtain ⟨s, d⟩ := m` · context: the pair `m` is replaced by its two components -/
example (P : ℕ × ℕ → Prop) (h : ∀ s d : ℕ, P (s, d)) (m : ℕ × ℕ) : P m := by
  obtain ⟨s, d⟩ := m
  exact h s d

/-! ### R3. `rcases c with _ | ⟨a, cs⟩` · goal list: one goal for `c = []`, one for `c = a :: cs` -/
example (P : List ℕ → Prop) (h0 : P []) (h1 : ∀ a cs, P (a :: cs)) (c : List ℕ) : P c := by
  rcases c with _ | ⟨a, cs⟩
  · exact h0
  · exact h1 a cs

/-! ### R4. `simp [D] at h` · closes the goal when `h` unfolds to `False`
Lists of different lengths fall to the `| _, _ => False` line of a two-list definition. -/
example (x : ℕ) (xs : List ℕ) (P : Prop) (h : PwLe (x :: xs) []) : P := by
  simp [PwLe] at h

/-! ### R5. `simp only [D] at h` · context: `h` unfolded by one equation of `D`
On two conses `PwLe` takes its middle line, so `h` becomes an `∧`. It works the same on a function
(`simp only [tot] at e`). -/
example (x y : ℕ) (xs ys : List ℕ) (P : Prop) (h : PwLe (x :: xs) (y :: ys))
    (k : x ≤ y ∧ PwLe xs ys → P) : P := by
  simp only [PwLe] at h
  exact k h

/-! ### R6. `simp only [f, g]` · goal: `f` and `g` unfolded by one equation each, on a cons -/
example (x y : ℕ) (xs ys : List ℕ) (P : ℕ → ℕ → Prop) (h : P (tot xs + x) (tot ys + y)) :
    P (tot (x :: xs)) (tot (y :: ys)) := by
  simp only [tot]
  exact h

/-! ## Adding up inequalities -/

/-! ### R7. `Nat.add_le_add` · `a ≤ b → c ≤ d → a + c ≤ b + d` -/
example (a b c d : ℕ) (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  exact Nat.add_le_add hab hcd

/-! ### R8. `Nat.mul_le_mul_left k` · `m ≤ n → k * m ≤ k * n` (the factor `k` is explicit)
`(by omega)` proves the input on the spot, e.g. `a ≤ s - 1` from `a < s`. -/
example (k a s : ℕ) (ha : a < s) : k * a ≤ k * (s - 1) := by
  exact Nat.mul_le_mul_left k (by omega)

/-! ## Reading quotient and remainder off `r + d * c` -/

/-! ### R9. `have e : g x = g y := by rw [hxy]` · context gains `e`: the same operation applied to
both sides of `hxy : x = y` -/
example (x y d : ℕ) (hxy : x = y) (P : Prop) (k : x % d = y % d → P) : P := by
  have e : x % d = y % d := by rw [hxy]
  exact k e

/-! ### R10. `Nat.add_mul_div_left x z hy` · `0 < y → (x + y * z) / y = x / y + z`
With `_ _`, `rw` fills the two arguments from the FIRST match and rewrites only that term; the same
lemma a second time takes the next one. -/
example (x y z : ℕ) (hy : 0 < y) (P : ℕ → Prop) (h : P (x / y + z)) : P ((x + y * z) / y) := by
  rw [Nat.add_mul_div_left _ _ hy]
  exact h

/-! ### R11. `Nat.div_eq_of_lt` · `a < b → a / b = 0` -/
example (a b : ℕ) (hab : a < b) (P : ℕ → Prop) (h : P 0) : P (a / b) := by
  rw [Nat.div_eq_of_lt hab]
  exact h

/-! ### R12. `Nat.add_mul_mod_self_left` · `(x + y * z) % y = x % y`: a multiple of `y` drops out
No hypothesis; the first `rw` again takes the first match. -/
example (x y z : ℕ) (P : ℕ → Prop) (h : P (x % y)) : P ((x + y * z) % y) := by
  rw [Nat.add_mul_mod_self_left]
  exact h

/-! ### R13. `Nat.mod_eq_of_lt` · `a < b → a % b = a` -/
example (a b : ℕ) (hab : a < b) (P : ℕ → Prop) (h : P a) : P (a % b) := by
  rw [Nat.mod_eq_of_lt hab]
  exact h

/-! ## Unpacking definitions and sets -/

/-! ### R14. `obtain ⟨h1, h2⟩ := h` · context: `h` split into its two halves
`h : PwLe (x :: xs) (y :: ys)` is by definition an `∧`, and `obtain` unfolds it by itself. -/
example (x y : ℕ) (xs ys : List ℕ) (P : Prop) (h : PwLe (x :: xs) (y :: ys))
    (k : x ≤ y → PwLe xs ys → P) : P := by
  obtain ⟨h1, h2⟩ := h
  exact k h1 h2

/-! ### R15. `intro c hc c' hc' he` on `Set.InjOn f s` · goal → `c = c'`
`Set.InjOn f s` is `∀ ⦃c⦄, c ∈ s → ∀ ⦃c'⦄, c' ∈ s → f c = f c' → c = c'`: injective on `s` only. -/
example (f : List ℕ → ℕ) (Q : List ℕ → Prop)
    (k : ∀ c c', Q c → Q c' → f c = f c' → c = c') : Set.InjOn f {c | Q c} := by
  intro c hc c' hc' he
  exact k c c' hc hc' he

/-! ### R16. `Set.mem_setOf_eq` · `(a ∈ {x | p x}) = p a`: membership in a set-builder set -/
example (Q : List ℕ → Prop) (c : List ℕ) (P : Prop) (hc : c ∈ {c | Q c}) (k : Q c → P) : P := by
  simp only [Set.mem_setOf_eq] at hc
  exact k hc

/-! ### R17. `h1.trans_lt h2` (`LE.le.trans_lt`) · `a ≤ b → b < c → a < c`, written as a term -/
example (a b c : ℕ) (h1 : a ≤ b) (h2 : b < c) : a < c := by
  exact h1.trans_lt h2

/-! ### R18. `obtain ⟨rfl, h⟩ := k` · context: `k : a = b ∧ Q` is split; the pattern `rfl` replaces
`b` by `a` everywhere -/
example (a b : ℕ) (Q : Prop) (P : ℕ → ℕ → Prop) (k : a = b ∧ Q) (hp : Q → P a a) : P a b := by
  obtain ⟨rfl, h⟩ := k
  exact hp h

/-! ### R19. Using `ih : Set.InjOn f s` · `ih hx hy he : x = y`, then `rw` with it
`hx : Q x` is accepted where `x ∈ {x | Q x}` is expected: membership in a set-builder set
unfolds to the predicate. `rw` then closes `a :: x = a :: x` by itself. -/
example (f : List ℕ → ℕ) (Q : List ℕ → Prop) (ih : Set.InjOn f {c | Q c}) (a : ℕ)
    (x y : List ℕ) (hx : Q x) (hy : Q y) (he : f x = f y) : a :: x = a :: y := by
  rw [ih hx hy he]

/-! ## Part 2: compact layouts -/

/-! ### R20. `exact h hc hc' he` with `h : Set.InjOn f s` · closes `c = c'`
A `Set.InjOn` proof is a function: give it the two memberships and the equal values. -/
example (f : List ℕ → ℕ) (s : Set (List ℕ)) (h : Set.InjOn f s) (c c' : List ℕ) (hc : c ∈ s)
    (hc' : c' ∈ s) (he : f c = f c') : c = c' := by
  exact h hc hc' he

/-! ### R21. `change G'` · goal replaced by `G'`, which must be the same up to unfolding definitions
`change G' at h` does the same to a hypothesis. Use it to see one step of a definition on a cons. -/
example (x : ℕ) (xs : List ℕ) (P : ℕ → Prop) (h : P (tot xs + x)) : P (tot (x :: xs)) := by
  change P (tot xs + x)
  exact h

/-! ### R22. `obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩` · context: `s` replaced by
`k + 1` everywhere. `omega` needs a fact that makes `s` positive: `0 < s`, or `a < s` as here. -/
example (a s : ℕ) (ha : a < s) (P : ℕ → Prop) (h : ∀ k, P (k + 1)) : P s := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  exact h k

/-! ### R23. `Nat.add_sub_cancel` · `n + m - m = n` -/
example (n m : ℕ) (P : ℕ → Prop) (h : P n) : P (n + m - m) := by
  rw [Nat.add_sub_cancel]
  exact h

/-! ### R24. `exact ⟨p1, p2⟩` · closes a goal whose definition is an `∧` on this input
`⟨…⟩` unfolds the definition itself (like R14). A definition that is `True` there closes with
`trivial`. -/
example (x y : ℕ) (xs ys : List ℕ) (h1 : x ≤ y) (h2 : PwLe xs ys) : PwLe (x :: xs) (y :: ys) := by
  exact ⟨h1, h2⟩

/-! ### R25. `refine ⟨?_, ?_, ?_⟩` on `Set.BijOn f s t` · goal → three goals
`Set.BijOn f s t` is `Set.MapsTo f s t ∧ Set.InjOn f s ∧ Set.SurjOn f s t`. -/
example (f : List ℕ → ℕ) (s : Set (List ℕ)) (t : Set ℕ) (h1 : Set.MapsTo f s t)
    (h2 : Set.InjOn f s) (h3 : Set.SurjOn f s t) : Set.BijOn f s t := by
  refine ⟨?_, ?_, ?_⟩
  exacts [h1, h2, h3]

/-! ### R26. `intro c hc` on `Set.MapsTo f s t` · goal → `f c ∈ t`
`Set.MapsTo f s t` is `∀ ⦃c⦄, c ∈ s → f c ∈ t`. -/
example (f : List ℕ → ℕ) (s : Set (List ℕ)) (t : Set ℕ) (k : ∀ c ∈ s, f c ∈ t) :
    Set.MapsTo f s t := by
  intro c hc
  exact k c hc

/-! ### R27. `Set.mem_Iio` · `x ∈ Set.Iio b ↔ x < b`; `Set.Iio b` is `{0, 1, …, b - 1}` in `ℕ` -/
example (x b : ℕ) (h : x < b) : x ∈ Set.Iio b := by
  rw [Set.mem_Iio]
  exact h

/-! ### R28. `intro x hx` on `Set.SurjOn f s t` · goal → `x ∈ f '' s`
`Set.SurjOn f s t` is `t ⊆ f '' s`, and `f '' s` is the image `{f c | c ∈ s}`. -/
example (f : List ℕ → ℕ) (s : Set (List ℕ)) (t : Set ℕ) (k : ∀ x ∈ t, x ∈ f '' s) :
    Set.SurjOn f s t := by
  intro x hx
  exact k x hx

/-! ### R29. `exact ⟨c, hc, e⟩` · closes `x ∈ f '' s` (`Set.mem_image`: `∃ c, c ∈ s ∧ f c = x`)
`hc : Q c` is accepted for `c ∈ {c | Q c}`. -/
example (f : List ℕ → ℕ) (Q : List ℕ → Prop) (x : ℕ) (c : List ℕ) (hc : Q c) (e : f c = x) :
    x ∈ f '' {c | Q c} := by
  exact ⟨c, hc, e⟩

/-! ### R30. `Nat.pos_of_ne_zero (by rintro rfl; simp at hx)` · a proof of `0 < d`
`Nat.pos_of_ne_zero : n ≠ 0 → 0 < n`. Inside, `rintro rfl` assumes `d = 0` and puts `0` for `d`;
then `hx : x < s * 0` is `False`. -/
example (x s d : ℕ) (hx : x < s * d) (P : Prop) (k : 0 < d → P) : P := by
  have hpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  exact k hpos

/-! ### R31. `Nat.mod_lt x hy` · `0 < y → x % y < y` -/
example (x y : ℕ) (hy : 0 < y) : x % y < y := by
  exact Nat.mod_lt x hy

/-! ### R32. `Nat.div_lt_iff_lt_mul` · `0 < k → (x / k < n ↔ x < n * k)`; `.2` is right to left -/
example (x k n : ℕ) (hk : 0 < k) (hx : x < n * k) : x / k < n := by
  exact (Nat.div_lt_iff_lt_mul hk).2 hx

/-! ### R33. `Nat.mod_add_div` · `m % k + k * (m / k) = m` (remainder + width * quotient) -/
example (m k : ℕ) : m % k + k * (m / k) = m := by
  exact Nat.mod_add_div m k

/-! ## Part 3: a missing value -/

/-! ### R34. `obtain ⟨c, hc, e⟩ := h hy` with `h : Set.SurjOn f s t` · context: a preimage of `y`
`hy : y ∈ t` can be built on the spot: `(show (2 : ℕ) ∈ Set.Iio 5 by decide)`. -/
example (f : List ℕ → ℕ) (Q : List ℕ → Prop) (h : Set.SurjOn f {c | Q c} (Set.Iio 5))
    (k : ∀ c, Q c → f c = 2 → False) : False := by
  obtain ⟨c, hc, e⟩ := h (show (2 : ℕ) ∈ Set.Iio 5 by decide)
  exact k c hc e

/-! ### R35. `rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨x, cs⟩⟩⟩` · goal list: four goals, for `c` of length
0, 1, 2, and 3 or more; in the third, `c = [a, b]` -/
example (P : List ℕ → Prop) (h0 : P []) (h1 : ∀ a, P [a]) (h2 : ∀ a b, P [a, b])
    (h3 : ∀ a b x cs, P (a :: b :: x :: cs)) (c : List ℕ) : P c := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨x, cs⟩⟩⟩
  · exact h0
  · exact h1 a
  · exact h2 a b
  · exact h3 a b x cs

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Induction on one list, split the other: R1, R3, R4, R5, R6, R7 -/
example (xs ys : List ℕ) (h : PwLe xs ys) : tot xs ≤ tot ys := by
  induction xs generalizing ys with | nil => ?_ | cons x xs ih => ?_
  · rcases ys with _ | ⟨y, ys⟩
    · simp [tot]
    · simp [PwLe] at h
  rcases ys with _ | ⟨y, ys⟩
  · simp [PwLe] at h
  simp only [PwLe] at h
  simp only [tot]
  exact Nat.add_le_add (ih ys h.2) h.1

/-! ### W2. The clock decode: equal readings `r + 60 * m` with `r, r' < 60` have equal minutes.
R9, R10 twice, R11 twice, then omega. -/
example (r r' m m' : ℕ) (hr : r < 60) (hr' : r' < 60) (h : r + 60 * m = r' + 60 * m') :
    m = m' := by
  have e : (r + 60 * m) / 60 = (r' + 60 * m') / 60 := by rw [h]
  rw [Nat.add_mul_div_left _ _ (by norm_num)] at e
  rw [Nat.add_mul_div_left _ _ (by norm_num)] at e
  rw [Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] at e
  omega

/-! ### W3. Every time below 24 h is some `(hours, minutes)`: quotient and remainder by 60.
R32, R31, R33 in the order a preimage is built. -/
example (x : ℕ) (hx : x < 24 * 60) : ∃ h m, h < 24 ∧ m < 60 ∧ m + 60 * h = x := by
  refine ⟨x / 60, x % 60, ?_, ?_, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul (by norm_num)).2 hx
  · exact Nat.mod_lt x (by norm_num)
  exact Nat.mod_add_div x 60

/-! ### W4. A value that is never reached: R35 splits the list by length, R4 closes the wrong
lengths, omega the last one. -/
example (c : List ℕ) (hc : PwLe c [1, 2]) (e : tot c = 4) : False := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨x, cs⟩⟩⟩ <;> simp [PwLe, tot] at hc e
  omega

end H201Guide
