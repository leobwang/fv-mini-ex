/- Guide for H207 (Call-auction uncross: maximal volume and a feasible allocation).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use `induction k … with | zero => ?_ | succ k ih => ?_` (and the same for lists) so
that every case shows up as a goal in the infoview; in a proof you put the tactics right after `=>`.
The guide's own objects, which are NOT the exercise's:
  `peak`                the running maximum of `f 0, …, f k`, replaced only on a strict increase;
  `width`               the number of steps from `lo` to `hi`, as a natural number;
  `Bin`, `room`, `big`  bins of a given capacity, their total capacity, the bins bigger than `n`;
  `pour`, `poured`      pour `V` litres into bins in order, each taking what fits (Part W).
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), structures and `List`.
-/
import Mathlib

namespace H207Guide

/-- The running maximum of `f 0, f 1, …, f k`: replaced only when a value is strictly larger. -/
def peak (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | k + 1 => if peak f k < f (k + 1) then f (k + 1) else peak f k

/-- Steps from `lo` to `hi` (`0` when `hi < lo`). -/
def width (lo hi : ℤ) : ℕ := (hi - lo).toNat

/-- A bin and its capacity in litres. -/
structure Bin where
  cap : ℕ

/-- Total capacity of a row of bins. -/
def room : List Bin → ℕ
  | [] => 0
  | b :: bs => b.cap + room bs

/-- The bins with capacity above `n`. -/
def big (n : ℕ) (bs : List Bin) : List Bin := bs.filter (fun b => decide (n < b.cap))

/-! # Part R · Reference entries -/

/-! ## Induction on a number, and splitting what you get -/

/-! ### R1. `induction k with | zero => ?_ | succ k ih => ?_` · goal list, context
Two goals: `P 0`, and `P (k + 1)` with `ih : P k`. Use it when `f (k + 1)` is defined from `f k`. -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) (k : ℕ) : P k := by
  induction k with | zero => ?_ | succ k ih => ?_
  · exact h0
  · exact hs k ih

/-! ### R2. `obtain ⟨h1, h2, h3, h4⟩ := ih` · context: a four-part `∧` → four hypotheses
`∧` nests to the right, so one pattern with four names splits `A ∧ B ∧ C ∧ D` at once. -/
example (A B C D G : Prop) (ih : A ∧ B ∧ C ∧ D) (hg : A → B → C → D → G) : G := by
  obtain ⟨h1, h2, h3, h4⟩ := ih
  exact hg h1 h2 h3 h4

/-! ### R3. `simp only [f]` · goal: one equation of the recursive `f` unfolded, here the `k + 1` one
The inner `peak f k` stays folded: `k` is a variable, so no equation matches it. When every
argument is a constructor (`[]`, `0`), `simp [f]` computes all the way and usually closes the goal. -/
example (f : ℕ → ℕ) (k : ℕ) (P : ℕ → Prop)
    (h : P (if peak f k < f (k + 1) then f (k + 1) else peak f k)) : P (peak f (k + 1)) := by
  simp only [peak]
  exact h

/-! ### R4. `split_ifs with h` · goal list: `P (if c then a else b)` → a goal for each branch
The first goal gets `h : c`, the second `h : ¬c`. -/
example {α : Type} (c : Prop) [Decidable c] (a b : α) (P : α → Prop) (ha : c → P a)
    (hb : ¬c → P b) : P (if c then a else b) := by
  split_ifs with h
  · exact ha h
  · exact hb h

/-! ### R5. `refine ⟨by omega, ?_, hc, ?_⟩` · goal list: close some conjuncts now, keep the rest
Each slot is a proof (`by omega`, a hypothesis) or `?_`, which becomes a goal. -/
example (a b : ℤ) (B D : Prop) (hab : a < b) (hb : B) (hc : a ≤ b + 1) (hd : D) :
    a ≤ b ∧ B ∧ a ≤ b + 1 ∧ D := by
  refine ⟨by omega, ?_, hc, ?_⟩
  · exact hb
  · exact hd

/-! ### R6. `rcases (show A ∨ B by omega) with hp | hp` · goal list, context: one goal per case
`show A ∨ B by omega` proves the disjunction on the spot; `rcases` splits it. On a hypothesis
`h : A ∨ B` already in the context, write `rcases h with h | h`. -/
example (p n : ℤ) (P : ℤ → Prop) (h1 : p ≤ n + 1) (hA : p ≤ n → P p) (hB : p = n + 1 → P p) :
    P p := by
  rcases (show p ≤ n ∨ p = n + 1 by omega) with hp | hp
  · exact hA hp
  · exact hB hp

/-! ## Arithmetic -/

/-! ### R7. `omega` · closes linear arithmetic over `ℕ` and `ℤ`, from the hypotheses in the context
It knows `min`, ℕ subtraction (truncated at `0`), the cast `↑k` of a natural number into `ℤ`, and
`Int.toNat`. Any other term, such as `f p`, is one unknown (an *atom*), matched as written: from
`h : ¬f lo < f p` it gets `f p ≤ f lo`. -/
example (f : ℤ → ℕ) (lo hi p : ℤ) (a V k : ℕ) (h : ¬f lo < f p) (h1 : lo ≤ hi) (h2 : p ≤ lo + k) :
    f p ≤ f lo ∧ p < lo + ↑(k + 1) ∧ lo + ↑(hi - lo).toNat = hi ∧ min a V + (V - min a V) = V := by
  omega

/-! ### R8. `have h5 := h3 p hp1 hp` · context gains the `∀`-hypothesis `h3` at `p`
Give the point first, then a proof of each `→`-premise, in order. A premise can be proved in
place: `h3 p hp1 (by omega)`. -/
example (f : ℤ → ℕ) (lo n p : ℤ) (h3 : ∀ q, lo ≤ q → q ≤ n → f q ≤ f n) (hp1 : lo ≤ p)
    (hp : p ≤ n) : f p ≤ f n := by
  have h5 := h3 p hp1 hp
  exact h5

/-! ### R9. `rw [hp]` · closes `f p ≤ f q` when `hp : p = q`
After rewriting, `rw` tries `rfl`, and `rfl` also proves `x ≤ x` (`≤` is reflexive). So the goal
`f q ≤ f q` is closed by the `rw` itself; a tactic after it would get "no goals". -/
example (f : ℤ → ℕ) (p q : ℤ) (hp : p = q) : f p ≤ f q := by
  rw [hp]

/-! ## Using a lemma: pick the parts you need -/

/-! ### R10. `obtain ⟨h1, -, h3, -⟩ := L n` · context gains the parts of `L n` you name
`-` drops a part. `L n` is any lemma applied to its arguments. -/
example (A B C D : ℕ → Prop) (G : Prop) (L : ∀ n, A n ∧ B n ∧ C n ∧ D n) (n : ℕ)
    (hg : A n → C n → G) : G := by
  obtain ⟨h1, -, h3, -⟩ := L n
  exact hg h1 h3

/-! ### R11. `unfold g` · goal: a (non-recursive) definition `g` replaced by its body -/
example (lo hi : ℤ) (P : ℕ → Prop) (h : P (hi - lo).toNat) : P (width lo hi) := by
  unfold width
  exact h

/-! ### R12. `by_cases hin : A ∧ B` · goal list, context: one goal with `hin : A ∧ B`, one with `¬` -/
example (A B G : Prop) (h1 : A ∧ B → G) (h2 : ¬(A ∧ B) → G) : G := by
  by_cases hin : A ∧ B
  · exact h1 hin
  · exact h2 hin

/-! ### R13. `rw [L p (by omega)]` · goal: rewrite with a lemma whose premise `omega` proves
`L p _ : f p = 0`, so `f p` becomes `0`. `omega` proves the premise from the context (here from
`hp : ¬(lo ≤ p ∧ p ≤ lo + 10)`). -/
example (f : ℤ → ℕ) (lo p : ℤ) (L : ∀ q, q < lo ∨ lo + 10 < q → f q = 0)
    (hp : ¬(lo ≤ p ∧ p ≤ lo + 10)) (P : ℕ → Prop) (h : P 0) : P (f p) := by
  rw [L p (by omega)]
  exact h

/-! ## Filters -/

/-! ### R14. `List.filter_eq_nil_iff` · `l.filter q = [] ↔ ∀ a ∈ l, ¬q a = true` · goal
A filter is empty when no element passes the test. -/
example {α : Type} (q : α → Bool) (l : List α) (h : ∀ a ∈ l, ¬q a = true) :
    l.filter q = [] := by
  rw [List.filter_eq_nil_iff]
  exact h

/-! ### R15. `decide_eq_true_eq` · `(decide p = true) = p` · goal or hypothesis
`List.filter` takes a `Bool` test, so a `Prop` test is written `decide (…)`. This lemma turns
`decide p = true` back into `p`; `simp only [decide_eq_true_eq]` also works under `¬`. -/
example (a b : ℤ) (h : ¬a ≤ b) : ¬decide (a ≤ b) = true := by
  simp only [decide_eq_true_eq]
  exact h

/-! ### R16. `simp only [g, h0, f]` · goal: unfold `g`, rewrite with the equation `h0`, compute `f`
A hypothesis `h0 : lhs = rhs` in the list is used as a rewrite rule, like a lemma. Here `big`
unfolds to the filter, `h0` turns it into `[]`, and `room []` computes to `0`. -/
example (a n : ℕ) (bs : List Bin) (P : ℕ → Prop)
    (h0 : bs.filter (fun b => decide (n < b.cap)) = []) (h : P (min a 0)) :
    P (min a (room (big n bs))) := by
  simp only [big, h0, room]
  exact h

/-! ### R17. `Nat.zero_le` · `0 ≤ n` for every `n : ℕ` · closes the goal -/
example (n : ℕ) : 0 ≤ n := by
  exact Nat.zero_le _

/-! ## Induction on a list with a varying amount -/

/-! ### R18. `induction l generalizing V with | nil => ?_ | cons x xs ih => ?_` · goal list, context
`generalizing V` makes the induction hypothesis hold for EVERY amount, `ih : ∀ (V : ℕ), P V xs`,
so you can use it at the smaller amount a recursive call passes to the tail. -/
example {α : Type} (P : ℕ → List α → Prop) (h0 : ∀ V, P V [])
    (h1 : ∀ x xs, (∀ V, P V xs) → ∀ V, P V (x :: xs)) (l : List α) (V : ℕ) : P V l := by
  induction l generalizing V with | nil => ?_ | cons x xs ih => ?_
  · exact h0 V
  · exact h1 x xs ih V

/-! ### R19. `simp only [f] at h` · context: one equation of `f` unfolded inside the hypothesis `h` -/
example (b : Bin) (bs : List Bin) (V : ℕ) (G : Prop) (h : V ≤ room (b :: bs))
    (hg : V ≤ b.cap + room bs → G) : G := by
  simp only [room] at h
  exact hg h

/-! ## "Every element" and membership -/

/-! ### R20. `List.forall_mem_cons` · `(∀ x ∈ a :: l, p x) ↔ p a ∧ ∀ x ∈ l, p x` · goal
With `simp only`, it also reads the parts of a pair literal: `(a, n).2` becomes `n`. -/
example {α : Type} (a : α) (n : ℕ) (l : List (α × ℕ)) (h : n ≤ n + 1 ∧ ∀ x ∈ l, x.2 ≤ n + 1) :
    ∀ x ∈ (a, n) :: l, x.2 ≤ n + 1 := by
  simp only [List.forall_mem_cons]
  exact h

/-! ### R21. `List.mem_cons_self`, `List.mem_cons_of_mem` · `a ∈ a :: l`; `x ∈ l → x ∈ a :: l` -/
example {α : Type} (a x : α) (l : List α) (hx : x ∈ l) : a ∈ a :: l ∧ x ∈ a :: l := by
  exact ⟨List.mem_cons_self, List.mem_cons_of_mem a hx⟩

/-! ### R22. `min_le_left`, `min_le_right` · `min a b ≤ a`; `min a b ≤ b` -/
example (a b : ℕ) : min a b ≤ a ∧ min a b ≤ b := by
  exact ⟨min_le_left a b, min_le_right a b⟩

/-! ### R23. `exact ⟨e₁, e₂, e₃⟩` · closes `A ∧ B ∧ C`; `h.1`, `h.2` are the halves of `h : A ∧ C` -/
example (A B C : Prop) (h : A ∧ C) (hb : B) : A ∧ B ∧ C := by
  exact ⟨h.1, hb, h.2⟩

/-! ### R24. `apply L` · goal: the conclusion of `L` is matched; its premise becomes the goal -/
example (Q R : ℕ → Prop) (L : ∀ n, Q n → R n) (m : ℕ) (hq : Q m) : R m := by
  apply L
  exact hq

/-! ### R25. `List.mem_filter` · `x ∈ l.filter q ↔ x ∈ l ∧ q x = true` · context
Then R15 turns `decide (p x) = true` into `p x`. -/
example {α : Type} (p : α → Prop) [DecidablePred p] (x : α) (l : List α) (G : Prop)
    (h : x ∈ l.filter (fun a => decide (p a))) (hg : x ∈ l ∧ p x → G) : G := by
  rw [List.mem_filter] at h
  rw [decide_eq_true_eq] at h
  exact hg h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A running maximum is a maximum: R1; zero: omega, R9 with R3; succ: R3, R4, then R6, R8,
R7 in the first branch. -/
example (f : ℕ → ℕ) (k : ℕ) : ∀ i, i ≤ k → f i ≤ peak f k := by
  induction k with | zero => ?_ | succ k ih => ?_
  · intro i hi
    have h0 : i = 0 := by omega
    rw [h0]
    simp only [peak]
    omega
  intro i hi
  simp only [peak]
  split_ifs with h
  · rcases (show i ≤ k ∨ i = k + 1 by omega) with hi' | hi'
    · have h5 := ih i hi'
      omega
    · rw [hi']
  rcases (show i ≤ k ∨ i = k + 1 by omega) with hi' | hi'
  · exact ih i hi'
  rw [hi']
  omega

/-! ### W2. A filter that no element passes: R14, R8, R15, R7, then R16 -/
example (m n : ℕ) (bs : List Bin) (hb : ∀ b ∈ bs, b.cap ≤ m) (hmn : m ≤ n) :
    room (big n bs) = 0 := by
  have h0 : bs.filter (fun b => decide (n < b.cap)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb'
    have h1 := hb b hb'
    simp only [decide_eq_true_eq]
    omega
  simp only [big, h0, room]

/-- Pour `V` litres into the bins in order; each bin takes what fits of what is left. -/
def pour : ℕ → List Bin → List (Bin × ℕ)
  | _, [] => []
  | V, b :: bs => (b, min b.cap V) :: pour (V - min b.cap V) bs

/-- Litres poured. -/
def poured : List (Bin × ℕ) → ℕ
  | [] => 0
  | x :: xs => x.2 + poured xs

/-! ### W3. Never more than `V` is poured: R18; nil: R3; cons: R8 at the amount left, R3, R7 -/
example (V : ℕ) (bs : List Bin) : poured (pour V bs) ≤ V := by
  induction bs generalizing V with | nil => ?_ | cons b bs ih => ?_
  · simp [pour, poured]
  have h2 := ih (V - min b.cap V)
  simp only [pour, poured]
  omega

end H207Guide
