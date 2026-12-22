/- Guide for M203 (Dead-code elimination, and why one pass is not enough).
Part R: one reference entry per tactic or lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries run on toy objects (NOT the exercise's): environments `Env := Nat → Int` with a point
update `set`, counter programs `List Nat` run by `bump`, a list function `keep` with an `if` in it,
and nested boxes `Box`.
Part W: worked combinations on the toy objects.
Assumed: Lean basics (E001–E033). Core Lean only, no Mathlib.
-/

namespace M203Guide

/-! ## The toy objects (not the exercise's) -/

/-- An environment: variable `x` has value `s x`. -/
abbrev Env := Nat → Int

/-- Point update: `set s x v` is `s` with `x` now holding `v`. -/
def set (s : Env) (x : Nat) (v : Int) : Env := fun z => if z = x then v else s z

/-- A counter program is a list of variables; running it adds 1 to each of them, front to back. -/
def bump : List Nat → Env → Env
  | [], s => s
  | x :: q, s => bump q (set s x (s x + 1))

/-- The elements of the first list that are also in the second. -/
def keep : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: l, m => if x ∈ m then x :: keep l m else keep l m

/-- A dot inside some number of boxes. `deriving DecidableEq` makes equality of boxes computable. -/
inductive Box where
  | dot
  | box (b : Box)
  deriving DecidableEq

/-- Remove the outermost box, if there is one. -/
def peel : Box → Box
  | .dot => .dot
  | .box b => b

/-! # Part R · Reference entries -/

/-! ## A theorem from a more general lemma -/

/-! ### R1. `apply gen` with a more general `gen` · goal: the special case → what `gen` asks of it
`gen` speaks about any related pair `a b`; the goal is about the pair `a a`. In one step:
`exact gen a a (hr a)`. -/
example {σ : Type} (R Q : σ → σ → Prop) (gen : ∀ a b, R a b → Q a b) (hr : ∀ a, R a a) (a : σ) :
    Q a a := by
  apply gen
  exact hr a

/-! ### R2. `induction l generalizing b c` · goal list; the IH is `∀ b c, …`, usable at ANY `b` and `c`
In the cons goal the names are inaccessible (`head✝ tail✝ tail_ih✝`); write
`induction l generalizing b c with | nil => … | cons hd tl ih => …` to name them (W1, W2). Here `‹_›`
reaches the unnamed IH: `‹T›` is `by assumption`, a hypothesis of type `T`, and Lean computes `T`. -/
example {α β : Type} (P : List α → β → β → Prop) (hnil : ∀ b c, P [] b c)
    (hcons : ∀ x l, (∀ b c, P l b c) → ∀ b c, P (x :: l) b c) (l : List α) (b c : β) :
    P l b c := by
  induction l generalizing b c
  · exact hnil b c
  · exact hcons _ _ ‹_› b c

/-! ### R3. `exact h` up to unfolding · closes `P (bump [] s)` with `h : P s`
`bump [] s` computes to `s`, so `h` already has the goal's type. -/
example (s : Env) (P : Env → Prop) (h : P s) : P (bump [] s) := by
  exact h

/-! ### R4. `obtain ⟨x, a⟩ := xa` · context: a pair `xa : α × β` → its components `x a` -/
example {α β : Type} (P : α × β → Prop) (h : ∀ x a, P (x, a)) (xa : α × β) : P xa := by
  obtain ⟨x, a⟩ := xa
  exact h x a

/-! ## A function with an `if` -/

/-! ### R5. `by_cases hx : c` · goal list: one goal with `hx : c`, one with `hx : ¬c` -/
example (c G : Prop) (hyes : c → G) (hno : ¬c → G) : G := by
  by_cases hx : c
  · exact hyes hx
  · exact hno hx

/-! ### R6. `simp only [keep, if_pos hx]` (`if_pos : c → (if c then t else e) = t`) · goal: the `then` part -/
example (x : Nat) (l m : List Nat) (hx : x ∈ m) (P : List Nat → Prop) (h : P (x :: keep l m)) :
    P (keep (x :: l) m) := by
  simp only [keep, if_pos hx]
  exact h

/-! ### R7. `simp only [keep, if_neg hx]` (`if_neg : ¬c → (if c then t else e) = e`) · goal: the `else` part -/
example (x : Nat) (l m : List Nat) (hx : ¬x ∈ m) (P : List Nat → Prop) (h : P (keep l m)) :
    P (keep (x :: l) m) := by
  simp only [keep, if_neg hx]
  exact h

/-! ## The IH on changed states -/

/-! ### R8. `apply ih` up to unfolding · goal: `ih`'s conclusion → `ih`'s premise
`bump (x :: q) s` computes to `bump q (set s x (s x + 1))`, so `apply` takes that state for the `s`
of `ih`. This needs an IH that holds for all states (R2). -/
example (q : List Nat) (x : Nat) (s : Env) (P Q : Env → Prop) (ih : ∀ s, Q s → P (bump q s))
    (h : Q (set s x (s x + 1))) : P (bump (x :: q) s) := by
  apply ih
  exact h

/-! ### R9. `intro z hz` on a bounded `∀` · context gains `z` and `hz : z ∈ l` -/
example (Q : Nat → Prop) (l : List Nat) (h : ∀ z, Q z) : ∀ z ∈ l, Q z := by
  intro z hz
  exact h z

/-! ### R10. `subst hzx` · context: `hzx : z = x` is used up and `x` is replaced by `z` everywhere -/
example (P : Nat → Nat → Prop) (h : ∀ z, P z z) (x z : Nat) (hzx : z = x) : P x z := by
  subst hzx
  exact h z

/-! ### R11. `simp only [set, if_pos]` · goal: `set s z v z` → `v` -/
example (s : Env) (z : Nat) (v : Int) (P : Int → Prop) (h : P v) : P (set s z v z) := by
  simp only [set, if_pos]
  exact h

/-! ### R12. `simp only [set, if_neg hzx]` · goal: `set s x v z` → `s z` when `hzx : ¬z = x`
`z ≠ x` means `¬z = x`, so a hypothesis of either form works. -/
example (s : Env) (x z : Nat) (v : Int) (hzx : ¬z = x) (P : Int → Prop) (h : P (s z)) :
    P (set s x v z) := by
  simp only [set, if_neg hzx]
  exact h

/-! ## Membership facts -/

/-! ### R13. `have hzx : z ≠ x := fun e => hx (e ▸ hz)` · context gains `hzx`
`z ≠ x` is `z = x → False`. Given `e : z = x`, `e ▸ hz` is `hz : z ∈ l` with `z` replaced by `x`, and
`hx` refutes it. -/
example (l : List Nat) (x z : Nat) (hz : z ∈ l) (hx : ¬x ∈ l) (G : Prop) (g : z ≠ x → G) : G := by
  have hzx : z ≠ x := fun e => hx (e ▸ hz)
  exact g hzx

/-! ### R14. `List.mem_filter` · `a ∈ l.filter p ↔ a ∈ l ∧ p a = true` · goal: filter membership → `∧`
`filter` needs a `Bool` test, and `decide c` is the `Bool` of the proposition `c`. -/
example (x z : Nat) (l : List Nat) (h : z ∈ l ∧ decide (z ≠ x) = true) :
    z ∈ l.filter (· ≠ x) := by
  rw [List.mem_filter]
  exact h

/-! ### R15. `List.mem_append` · `a ∈ s ++ t ↔ a ∈ s ∨ a ∈ t` · goal: membership in `++` → `∨`
`simp` knows R14 and R15: `simp [hz, hzx]` proves `z ∈ l.filter (· ≠ x) ++ m` in one step (W4). -/
example (z : Nat) (l m : List Nat) (h : z ∈ l ∨ z ∈ m) : z ∈ l ++ m := by
  rw [List.mem_append]
  exact h

/-! ### R16. `apply lem` with a premise about a smaller list · goal → a bounded `∀`
Close that `∀` with a function: take `w` and `hw : w ∈ m`, and give `h` a proof of `w ∈ l ++ m`.
In one step: `exact lem fun w hw => h w (by simp [hw])`. -/
example (Q : Nat → Prop) (l m : List Nat) (G : Prop) (lem : (∀ w ∈ m, Q w) → G)
    (h : ∀ w ∈ l ++ m, Q w) : G := by
  apply lem
  exact fun w hw => h w (by simp [hw])

/-! ## Existence by a concrete example -/

/-! ### R17. `refine ⟨a, b, ?_⟩` · goal: `∃ x y, Q x y` → `Q a b` -/
example {α β : Type} (Q : α → β → Prop) (a : α) (b : β) (h : Q a b) : ∃ x y, Q x y := by
  refine ⟨a, b, ?_⟩
  exact h

/-! ### R18. `decide` · closes a true statement without variables by computing it
Equality on `Box` can be computed because of `deriving DecidableEq`. -/
example : peel (.box .dot) ≠ .box .dot := by
  decide

/-! # Part W · Worked combinations (toy objects, not the exercise's) -/

/-! ### W1. Induction through an `if`: R2 with named alternatives, R5, then R6 or R7
`keep l m` contains every element of `l` that is in `m`. -/
theorem mem_keep (l m : List Nat) (y : Nat) (hy : y ∈ l) (hm : y ∈ m) : y ∈ keep l m := by
  induction l with
    | nil => simp at hy
    | cons x l ih =>
      by_cases hx : x ∈ m
      · simp only [keep, if_pos hx]
        by_cases hyx : y = x
        · simp [hyx]
        · simp [ih (by simpa [hyx] using hy)]
      · simp only [keep, if_neg hx]
        have hyx : y ≠ x := fun e => hx (e ▸ hm)
        exact ih (by simpa [hyx] using hy)

/-! ### W2. Induction with the state generalized: R2, R8, R12
A counter program does not change a variable that is not in it. -/
theorem bump_other (q : List Nat) (z : Nat) (hz : ¬z ∈ q) (s : Env) (n : Int) (hn : s z = n) :
    bump q s z = n := by
  induction q generalizing s with
    | nil => exact hn
    | cons x q ih =>
      have hzx : ¬z = x := fun e => hz (by simp [e])
      apply ih (fun hq => hz (by simp [hq]))
      simp only [set, if_neg hzx]
      exact hn

/-! ### W3. A general lemma first, then the special case: R2, R1
`sumFrom l 0 = l.sum` does not go through by itself: the second argument changes in the recursive
call. So prove the claim for every starting value `n`, then take `n = 0`. -/
def sumFrom : List Nat → Nat → Nat
  | [], n => n
  | x :: l, n => sumFrom l (n + x)

theorem sumFrom_eq (l : List Nat) (n : Nat) : sumFrom l n = n + l.sum := by
  induction l generalizing n with
    | nil => rfl
    | cons x l ih =>
      simp only [sumFrom, List.sum_cons]
      rw [ih]
      omega

example (l : List Nat) : sumFrom l 0 = l.sum := by
  rw [sumFrom_eq l 0]
  rw [Nat.zero_add]

/-! ### W4. Membership in `filter … ++ …` in one `simp`: R14, R15, with the facts that decide it -/
example (x z : Nat) (l m : List Nat) (hz : z ∈ l) (hzx : z ≠ x) :
    z ∈ l.filter (· ≠ x) ++ m := by
  simp [hz, hzx]

/-! ### W5. Doing something twice differs from doing it once: R17 with one witness, R18 -/
example : ∃ b, peel (peel b) ≠ peel b := by
  refine ⟨.box (.box .dot), ?_⟩
  decide

end M203Guide
