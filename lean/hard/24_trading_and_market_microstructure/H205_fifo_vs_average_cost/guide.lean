/- Guide for H205 (FIFO vs average-cost lots: same total PnL, different realized PnL).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use `induction l … with | nil => ?_ | cons x xs ih => ?_` so that both cases show up as
goals in the infoview; in a proof you put the tactics right after each `=>`.
The guide's own objects, which are NOT the exercise's:
  `gaps`                       a sum over a list of pairs, by structural recursion (Part R);
  `Op`, `Jar`, `step`          a two-command type and a jar of marbles driven by it (Part R, W2);
  `twice`                      a one-line definition to unfold (Part R);
  `size`, `scoop`              bin sizes, and scooping `k` units off the front bins (W1);
  `Mean`, `mix`                a running mean over `ℚ`, merged with a batch of readings (W3).
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), structures and `List`, and M348's fold pattern.
-/
import Mathlib

namespace H205Guide

/-- Add up `p.2 - p.1` over a list of pairs. The cons clause reads the pair with `.1` and `.2`. -/
def gaps : List (ℤ × ℤ) → ℤ
  | [] => 0
  | p :: ps => (p.2 - p.1) + gaps ps

/-- Two commands, each carrying a count. -/
inductive Op where
  | put (n : ℕ)
  | grab (n : ℕ)

/-- A jar: marbles inside, and marbles handed out so far (negative after a `put`). -/
structure Jar where
  cnt : ℕ
  out : ℤ

/-- One command. `grab n` is clipped to what the jar holds. -/
def step (j : Jar) : Op → Jar
  | .put n => ⟨j.cnt + n, j.out - n⟩
  | .grab n => ⟨j.cnt - min n j.cnt, j.out + (min n j.cnt : ℕ)⟩

/-- A one-line definition. -/
def twice (n : ℤ) : ℤ := n + n

/-! # Part R · Reference entries -/

/-! ## Recursive sums over a list -/

/-! ### R1. `List.cons_append` · `(x :: xs) ++ ys = x :: (xs ++ ys)` · goal: the head comes out -/
example {α : Type} (x : α) (xs ys : List α) (P : List α → Prop) (h : P (x :: (xs ++ ys))) :
    P (x :: xs ++ ys) := by
  rw [List.cons_append]
  exact h

/-! ### R2. `simp only [g]` with a recursive `g` · goal: `g (x :: xs)` → its cons clause
The clause reads the pair through `p.1` and `p.2`, so it applies to ANY pair, also a variable. -/
example (p : ℤ × ℤ) (ps : List (ℤ × ℤ)) (P : ℤ → Prop) (h : P (p.2 - p.1 + gaps ps)) :
    P (gaps (p :: ps)) := by
  simp only [gaps]
  exact h

/-! ### R3. `obtain ⟨ha, hb⟩ := h` · context: `h : A ∧ B` is replaced by `ha : A` and `hb : B` -/
example (A B G : Prop) (h : A ∧ B) (hg : A → B → G) : G := by
  obtain ⟨ha, hb⟩ := h
  exact hg ha hb

/-! ## Recursion that changes an argument -/

/-! ### R4. `induction l generalizing k with | nil => ?_ | cons x xs ih => ?_` · goal list, context
When the recursive call uses a NEW `k` (say `k - b`), `ih` must hold for every `k`. A hypothesis `h`
that mentions `k` is put back into the goal too, so `ih` asks for it: `ih : ∀ (k : ℕ), H k xs → P k xs`. -/
example {α : Type} (H P : ℕ → List α → Prop) (h0 : ∀ k, H k [] → P k [])
    (h1 : ∀ x xs, (∀ k, H k xs → P k xs) → ∀ k, H k (x :: xs) → P k (x :: xs))
    (l : List α) (k : ℕ) (h : H k l) : P k l := by
  induction l generalizing k with | nil => ?_ | cons x xs ih => ?_
  · exact h0 k h
  · exact h1 x xs ih k h

/-! ### R5. `simp only [g] at h` · context: the hypothesis `h` is unfolded, the goal is not -/
example (p : ℤ × ℤ) (ps : List (ℤ × ℤ)) (k : ℤ) (G : Prop) (h : k ≤ gaps (p :: ps))
    (hg : k ≤ p.2 - p.1 + gaps ps → G) : G := by
  simp only [gaps] at h
  exact hg h

/-! ### R6. `omega` · closes linear goals over `ℕ` and `ℤ`, with `ℕ`'s truncated `-`, `<`, `≤`, `∧`, `∨`, `¬`
It uses the hypotheses in the context. Products of two variables are out of its reach. -/
example (a b c : ℕ) (h : a ≤ b + c) (hb : ¬a < b) : a - b ≤ c ∧ a - b + b = a := by
  omega

/-! ### R7. `by_cases h : c` · goal list: one goal with `h : c`, one with `h : ¬c` -/
example (c G : Prop) (h1 : c → G) (h2 : ¬c → G) : G := by
  by_cases h : c
  · exact h1 h
  · exact h2 h

/-! ### R8. `if_pos h` · `c → (if c then t else e) = t` · goal: the `if` becomes its `then` branch -/
example (k b : ℕ) (t e : ℤ) (hk : k < b) (P : ℤ → Prop) (h : P t) :
    P (if k < b then t else e) := by
  simp only [if_pos hk]
  exact h

/-! ### R9. `if_neg h` · `¬c → (if c then t else e) = e` · goal: the `if` becomes its `else` branch -/
example (k b : ℕ) (t e : ℤ) (hk : ¬k < b) (P : ℤ → Prop) (h : P e) :
    P (if k < b then t else e) := by
  simp only [if_neg hk]
  exact h

/-! ### R10. `push_cast [Nat.cast_sub h]` · `b ≤ a → ↑(a - b) = ↑a - ↑b` · goal
A cast of a natural subtraction only splits when you show the subtraction does not truncate. -/
example (a b : ℕ) (hb : b ≤ a) (P : ℤ → Prop) (h : P (↑a - ↑b)) : P ↑(a - b) := by
  push_cast [Nat.cast_sub hb]
  exact h

/-! ### R11. `obtain ⟨h1, h2⟩ := ih a ha` · context: `ih` at the argument YOU choose, split at once
`ih : ∀ k, H k → A k ∧ B k` is a function: give it the new `k` and a proof of `H k`. -/
example (H A B : ℕ → Prop) (ih : ∀ k, H k → A k ∧ B k) (a : ℕ) (ha : H a) (G : Prop)
    (hg : A a → B a → G) : G := by
  obtain ⟨h1, h2⟩ := ih a ha
  exact hg h1 h2

/-! ### R12. `linarith` · closes a goal that is a sum of hypotheses times constants (over `ℤ`, `ℚ`, `ℝ`)
It multiplies products out, and then treats each product of unknowns (`x * y`) and each
application (`f y`) as one unknown, an *atom*. Atoms match only if written the same. -/
example (f : ℤ → ℤ) (x y a : ℤ) (h1 : f y + x * a = 3) : (x - 1) * a + f y + a = 3 := by
  linarith

/-! ## Invariants through a fold -/

/-! ### R13. `simpa [names] using h` · closes the goal: simplifies `h` and the goal the same way, then matches
Without names it still applies the default simp lemmas, such as `List.foldl_nil : [].foldl f s = s`. -/
example {α σ : Type} (f : σ → α → σ) (Q : σ → Prop) (s : σ) (h : Q s) : Q (List.foldl f s []) := by
  simpa using h

/-! ### R14. `List.foldl_cons` · `(x :: xs).foldl f s = xs.foldl f (f s x)` · goal: one fold step -/
example {α σ : Type} (f : σ → α → σ) (s : σ) (x : α) (xs : List α) (P : σ → Prop)
    (h : P (List.foldl f (f s x) xs)) : P (List.foldl f s (x :: xs)) := by
  rw [List.foldl_cons]
  exact h

/-! ### R15. `apply ih` · goal: ih's conclusion is matched against the goal; ih's hypothesis is the new goal
`ih : ∀ s, I s → I (F s)` and the goal `I (F t)`: Lean picks `s := t` and asks for `I t`. -/
example {σ : Type} (I : σ → Prop) (F : σ → σ) (ih : ∀ s, I s → I (F s)) (t : σ) (ht : I t) :
    I (F t) := by
  apply ih
  exact ht

/-! ### R16. `cases o with | put n => ?_ | grab n => ?_` · goal list: one goal per constructor
Each goal names the constructor's arguments (`n`). -/
example (P : Op → Prop) (hp : ∀ n, P (.put n)) (hg : ∀ n, P (.grab n)) (o : Op) : P o := by
  cases o with | put n => ?_ | grab n => ?_
  · exact hp n
  · exact hg n

/-! ### R17. `simp only [step]` on a constructor · goal: the matching clause; its field reads reduce -/
example (j : Jar) (n : ℕ) (P : ℕ → ℤ → Prop) (h : P (j.cnt + n) (j.out - ↑n)) :
    P (step j (.put n)).cnt (step j (.put n)).out := by
  simp only [step]
  exact h

/-! ### R18. `simp only [(L _ _).2]` · goal: rewrite with ONE half of an `∧` lemma
`(L _ _).2` is the second conjunct of `L`; the `_` are found by matching the goal. -/
example (f g : ℕ → ℤ) (L : ∀ a b : ℕ, f (a + b) = f a + f b ∧ g (a + b) = g a + g b)
    (x y : ℕ) (P : ℤ → Prop) (h : P (g x + g y)) : P (g (x + y)) := by
  simp only [(L _ _).2]
  exact h

/-! ### R19. `obtain ⟨-, hb⟩ := e` · context: keep only the second half of `e : A ∧ B` (`-` drops a part) -/
example (A B G : Prop) (e : A ∧ B) (hg : B → G) : G := by
  obtain ⟨-, hb⟩ := e
  exact hg hb

/-! ### R20. `min_le_right a b : min a b ≤ b` · a term: pass it where a proof of `min a b ≤ b` is needed -/
example (n p : ℕ) (Q : ℕ → Prop) (L : ∀ k, k ≤ p → Q k) : Q (min n p) := by
  exact L (min n p) (min_le_right n p)

/-! ## Casts and division over `ℚ` -/

/-! ### R21. `obtain ⟨ha, hb⟩ : A ∧ B := by omega` · context: state a fact, prove it on the spot, split it -/
example (a b : ℕ) (h0 : a + b = 0) (G : Prop) (hg : a = 0 → b = 0 → G) : G := by
  obtain ⟨ha, hb⟩ : a = 0 ∧ b = 0 := by omega
  exact hg ha hb

/-! ### R22. `exact_mod_cast h` · closes a goal about casts from the same fact without casts -/
example (a b : ℕ) (h : ¬a + b = 0) : (a : ℚ) + b ≠ 0 := by
  exact_mod_cast h

/-! ### R23. `push_cast` · goal: casts moved inward, `↑(x - y * z)` → `↑x - ↑y * ↑z`, `↑(min a b)` → `min ↑a ↑b`
`↑` is a cast `ℕ → ℤ`, `ℕ → ℚ` or `ℤ → ℚ`; a cast of a cast `ℕ → ℤ → ℚ` becomes one `ℕ → ℚ`. -/
example (x : ℤ) (y a b : ℕ) (z : ℤ) (P : ℚ → Prop) (h : P (↑x - ↑y * ↑z + min ↑a ↑b)) :
    P (↑(x - ↑y * z) + ↑(min a b)) := by
  push_cast
  exact h

/-! ### R24. `mul_div_cancel₀ a hb : b * (a / b) = a` (needs `hb : b ≠ 0`) · goal: the division cancels -/
example (a b : ℚ) (hb : b ≠ 0) (P : ℚ → Prop) (h : P a) : P (b * (a / b)) := by
  rw [mul_div_cancel₀ _ hb]
  exact h

/-! ## Rewriting, unfolding, and the last steps -/

/-! ### R25. `rw [h] at h' ⊢` · context and goal: the same rewrite in a hypothesis and in the goal -/
example (a b : ℕ) (P Q : ℕ → Prop) (h : a = b) (h' : P a) (hg : P b → Q b) : Q a := by
  rw [h] at h' ⊢
  exact hg h'

/-! ### R26. `exact L _ _ ⟨rfl, rfl⟩` · closes: the `_` come from the goal, `rfl` proves a side that holds by definition
`twice 0 = 0` and `[].length = 0` hold by unfolding, so `rfl` proves both halves. -/
example (Q : ℤ → ℕ → Prop) (L : ∀ (x : ℤ) (n : ℕ), x = 0 ∧ n = 0 → Q x n) :
    Q (twice 0) ([] : List ℤ).length := by
  exact L _ _ ⟨rfl, rfl⟩

/-! ### R27. `simp only [hu]` with a local `hu : ∀ l, f l = …` · goal: every `f l` rewritten
A `have hu : ∀ l, … := by intro l; induction l …` is a lemma that lives inside one proof. -/
example (f g : List ℕ → ℤ) (hu : ∀ l, f l = g l - 1) (l : List ℕ) (P : ℤ → Prop)
    (h : P (g l - 1)) : P (f l) := by
  simp only [hu]
  exact h

/-! ### R28. `rw [d]` with a one-line definition `d` · goal: `d x` replaced by its body -/
example (n : ℤ) (P : ℤ → Prop) (h : P (n + n)) : P (twice n) := by
  rw [twice]
  exact h

/-! ### R29. `refine ⟨fun x => ?_, p1, p2⟩` · goal list: the `∀` part stays open as a goal, with `x` in context -/
example (A : ℤ → Prop) (B C : Prop) (hA : ∀ x, A x) (hB : B) (hC : C) : (∀ x, A x) ∧ B ∧ C := by
  refine ⟨fun x => ?_, hB, hC⟩
  exact hA x

/-! ### R30. `decide` · closes a statement about concrete lists, `ℕ` and `ℤ` by computing it -/
example : (List.foldl (fun s x => s + x * 3) (1 : ℤ) [2, -4, 5]) = 10 := by
  decide

/-! ### R31. `norm_num [d]` · closes a concrete `ℚ` computation; `[d]` unfolds the definitions it runs through
`decide` cannot evaluate a division in `ℚ`; `norm_num` can. -/
example : ((1 : ℚ) * 10 + 1 * 20) / (1 + 1) - twice 3 = 9 := by
  norm_num [twice]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- Total of a list of bin sizes. -/
def size : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + size bs

/-- Scoop `k` units off the front bins: a bin bigger than `k` shrinks, otherwise it is emptied
and the rest of `k` comes from the next bins. -/
def scoop : ℕ → List ℕ → List ℕ
  | _, [] => []
  | k, b :: bs => if k < b then (b - k) :: bs else scoop (k - b) bs

/-! ### W1. Recursion that changes `k`: R4, R5; nil: `simp` and R6; cons: R7, then R8 or R9,
R6, and R11 for `ih` at `k - b`. -/
example (k : ℕ) (bs : List ℕ) (h : k ≤ size bs) : size (scoop k bs) + k = size bs := by
  induction bs generalizing k with | nil => ?_ | cons b bs ih => ?_
  · simp only [size] at h
    simp [scoop, size]
    omega
  simp only [size] at h
  by_cases hk : k < b
  · simp only [scoop, if_pos hk, size]
    omega
  · simp only [scoop, if_neg hk, size]
    have h2 : size (scoop (k - b) bs) + (k - b) = size bs := ih (k - b) (by omega)
    omega

/-! ### W2. An invariant through a fold of commands: R4 (generalizing `j`), R13, R14, R15, R16;
in each command R17, R23 (with R10 and R20 for the clipped `grab`), R12. -/
example (ops : List Op) (j : Jar) (c : ℤ) (h : (j.cnt : ℤ) + j.out = c) :
    ((ops.foldl step j).cnt : ℤ) + (ops.foldl step j).out = c := by
  induction ops generalizing j with | nil => ?_ | cons o os ih => ?_
  · simpa using h
  rw [List.foldl_cons]
  apply ih
  cases o with | put n => ?_ | grab n => ?_
  · simp only [step]
    push_cast
    linarith
  · simp only [step]
    push_cast [Nat.cast_sub (min_le_right n j.cnt)]
    linarith

/-- A running mean: how many readings, and their mean. -/
structure Mean where
  n : ℕ
  m : ℚ

/-- Merge `k` readings of value `x` into the mean. If `a.n + k = 0` this divides by zero, and
Lean's `x / 0 = 0` makes the new mean `0`. -/
def mix (a : Mean) (k : ℕ) (x : ℤ) : Mean := ⟨a.n + k, (a.n * a.m + k * x) / (a.n + k)⟩

/-! ### W3. A division that may be by zero: R7 on the count; zero case R21 then `simp`;
other case R22, R23, R24. -/
example (a : Mean) (k : ℕ) (x : ℤ) :
    ((mix a k x).n : ℚ) * (mix a k x).m = a.n * a.m + k * x := by
  simp only [mix]
  by_cases h0 : a.n + k = 0
  · obtain ⟨ha, hk⟩ : a.n = 0 ∧ k = 0 := by omega
    simp [ha, hk]
  · have hne : (a.n : ℚ) + k ≠ 0 := by exact_mod_cast h0
    push_cast
    rw [mul_div_cancel₀ _ hne]

end H205Guide
