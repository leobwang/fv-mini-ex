/- Guide for M368 (Priority inheritance stops the medium thread).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
The entries that need a system with steps use the guide's own toy, a café that serves its dearest dish.
Part W: worked combinations on that toy, NOT on the exercise's threads.
Assumed: Lean basics.
-/
import Mathlib.Logic.Relation

namespace M368Guide

/-- Toy: the two dishes of the café. -/
inductive Dish | soup | cake
  deriving DecidableEq

/-- Toy state: how many bowls of soup are left, and whether there is a cake. -/
structure Menu where
  soups : Nat
  cake : Bool

/-- Toy: can the dish be ordered now? -/
def OnMenu (m : Menu) : Dish → Prop
  | .soup => m.soups ≠ 0
  | .cake => m.cake = true

/-- Toy prices: `w d` is the normal price of `d`. During a sale, a cake costs at most 5. -/
def cost (w : Dish → Nat) (sale : Bool) (d : Dish) : Nat :=
  match sale with
  | false => w d
  | true => if d = .cake then min (w d) 5 else w d

/-- Toy choice: `d` is on the menu, and nothing on the menu costs more. -/
def Dearest (w : Dish → Nat) (sale : Bool) (m : Menu) (d : Dish) : Prop :=
  OnMenu m d ∧ ∀ e, OnMenu m e → cost w sale e ≤ cost w sale d

/-- Toy: the menu after `d` has been served. -/
def serve (d : Dish) (m : Menu) : Menu :=
  match d with
  | .soup => { m with soups := m.soups - 1 }
  | .cake => { m with cake := false }

/-- Toy step: a new cake is baked if there is none, or a guest orders the dearest dish. -/
inductive Turn (w : Dish → Nat) (sale : Bool) (m : Menu) : Menu → Prop
  | bake (h : m.cake = false) : Turn w sale m { m with cake := true }
  | order (d : Dish) (h : Dearest w sale m d) : Turn w sale m (serve d m)

/-! # Part R · Reference entries -/

/-! ## Giving a run, step by step -/

/-! ### R1. `refine ⟨a, ?_, rfl⟩` · goal: `∃ x, P x ∧ f x = v` → `P a`, when `f a = v` holds by computing -/
example (P : Menu → Prop) (k : P { soups := 1, cake := true }) : ∃ x, P x ∧ x.cake = true := by
  refine ⟨{ soups := 1, cake := true }, ?_, rfl⟩
  exact k

/-! ### R2. `refine .head (b := …) hab ?_` · goal: a run from `a` → the rest of that run, from `b`
`.head` is short for `Relation.ReflTransGen.head`. `(b := …)` fixes how the next state is printed. -/
example {α : Type} (r : α → α → Prop) (a b c : α) (hab : r a b) (k : Relation.ReflTransGen r b c) :
    Relation.ReflTransGen r a c := by
  refine .head (b := b) hab ?_
  exact k

/-! ### R3. `.bake rfl`, `.order d ?_` · the step inside R2: names the action, and proves its condition or
leaves it as a goal. The goal list then has the condition first and the rest of the run second. -/
example (w : Dish → Nat) (sale : Bool) :
    Turn w sale { soups := 1, cake := false } { soups := 1, cake := true } := by
  exact .bake rfl
example (w : Dish → Nat) (sale : Bool) (c : Menu)
    (k1 : Dearest w sale { soups := 2, cake := false } .soup)
    (k2 : Relation.ReflTransGen (Turn w sale) { soups := 1, cake := false } c) :
    Relation.ReflTransGen (Turn w sale) { soups := 2, cake := false } c := by
  refine .head (b := { soups := 1, cake := false }) (.order .soup ?_) ?_
  · exact k1
  · exact k2

/-! ### R4. `cases d` · goal → one goal per constructor of `d` -/
example (P : Dish → Prop) (k1 : P .soup) (k2 : P .cake) (d : Dish) : P d := by
  cases d
  · exact k1
  · exact k2

/-! ### R5. `grind [D₁, D₂]` · closes a goal: unfolds the definitions, splits `if`, uses the hypotheses
It knows `<`, `≤`, `max` and `min` on numbers, and it sees when two hypotheses contradict each other. -/
example (w : Dish → Nat) (h : w .soup ≤ 5) (hc : w .soup ≤ w .cake) :
    cost w true .soup ≤ cost w true .cake := by
  grind [cost]
example (w : Dish → Nat) (m : Menu) (h0 : m.soups = 0) (he : OnMenu m .soup) :
    cost w true .soup ≤ cost w true .cake := by
  grind [OnMenu]

/-! ### R6. `grind [D, cases T]` · closes a goal; `cases T` also lets it try each constructor of the type `T`
Use it for a claim about every `e : Dish`, such as `Dearest`. -/
example (w : Dish → Nat) (hw : w .soup < w .cake) (n : Nat) :
    Dearest w false { soups := n, cake := true } .cake := by
  grind [Dearest, OnMenu, cost, cases Dish]

/-! ### R7. `exact .refl` · closes a run from a state to itself (zero steps) -/
example {α : Type} (r : α → α → Prop) (a : α) : Relation.ReflTransGen r a a := by
  exact .refl

/-! ## "Only this one is picked" -/

/-! ### R8. `constructor` · goal: `A ↔ B` → two goals `A → B`, `B → A` -/
example (A B : Prop) (k1 : A → B) (k2 : B → A) : A ↔ B := by
  constructor
  · exact k1
  · exact k2

/-! ### R9. `rintro ⟨h1, h2⟩`, `rintro rfl` · goal: `A ∧ B → C` → `C`, context gains `h1`, `h2`;
with `rfl`, an assumption `x = a` is used up: `x` becomes `a` everywhere -/
example (w : Dish → Nat) (sale : Bool) (m : Menu) (d : Dish) (C : Prop)
    (k : OnMenu m d → (∀ e, OnMenu m e → cost w sale e ≤ cost w sale d) → C) :
    Dearest w sale m d → C := by
  rintro ⟨h1, h2⟩
  exact k h1 h2
example {α : Type} (P : α → Prop) (a x : α) (k : P a) : x = a → P x := by
  rintro rfl
  exact k

/-! ### R10. `have ha := hmax a h` · context: a fact about all `x`, used on one `a` of your choice
`h` proves the condition `Q a`. You may prove it on the spot: `hmax a (by grind [D])`. -/
example {α : Type} (Q : α → Prop) (f : α → Nat) (n : Nat) (a : α) (G : Prop)
    (hmax : ∀ x, Q x → f x ≤ n) (h : Q a) (k : f a ≤ n → G) : G := by
  have ha := hmax a h
  exact k ha

/-! ## Taking a run apart -/

/-! ### R11. `induction h with | refl => … | tail _ hs ih => …` · goal → two goals
`refl`: zero steps. `tail`: a run to `b✝`, then one last step `hs : r b✝ c✝`; `ih` is the claim for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (k0 : P a)
    (k : ∀ x y, r x y → P x → P y) (h : Relation.ReflTransGen r a b) : P b := by
  induction h with
  | refl => ?_
  | tail _ hs ih => ?_
  · exact k0
  · exact k _ _ hs ih

/-! ### R12. `cases hs with | bake h => … | order d h => …` · goal → one goal per action that `hs` may be
Each goal gains that action's condition `h`; the next state is replaced by what the action produces. -/
example (w : Dish → Nat) (sale : Bool) (m n : Menu) (P : Menu → Prop) (hs : Turn w sale m n)
    (k1 : m.cake = false → P { m with cake := true })
    (k2 : ∀ d, Dearest w sale m d → P (serve d m)) : P n := by
  cases hs with
  | bake h => ?_
  | order d h => ?_
  · exact k1 h
  · exact k2 d h

/-! ## An invariant -/

/-! ### R13. `simp only [f]` · goal: `f` applied to a known constructor → that branch of its body -/
example (m : Menu) (P : Menu → Prop) (k : P (serve .cake m)) : P (serve .cake m) := by
  simp only [serve]
  exact k

/-- Toy invariant: at most three soups, and no cake without soup. -/
def Tidy (m : Menu) : Prop := m.soups ≤ 3 ∧ (m.cake = true → m.soups ≠ 0)

/-! ### R14. `simp [D, a]` · closes a goal about a concrete state: unfolds the names, then computes -/
example : Tidy { soups := 2, cake := true } := by
  simp [Tidy]

/-! ### R15. `h.1 ha`, `h.2.1.2 hc` · context: a clause of `h`, applied
`h.1`, `h.2.1`, `h.2.2` are the parts of `A ∧ B ∧ C`; on a part `p ↔ q`, `.1` is `p → q` and `.2` is `q → p`. -/
example (A B p q C G : Prop) (h : (A → B) ∧ (p ↔ q) ∧ C) (ha : A) (hq : q) (k : B → p → G) : G := by
  have hb := h.1 ha
  have hp := h.2.1.2 hq
  exact k hb hp

/-! # Part W · Worked combinations (the café, not the exercise's threads) -/

/-! ### W1. A run of two steps: R1, then R2 with R3 for each step, and R7; the choice: R4, R6
The café bakes a cake; then a guest orders it, since it is dearer than the soup, sale or not. -/
example (w : Dish → Nat) (hw : w .soup < w .cake) (h4 : w .soup = 4) (sale : Bool) :
    ∃ x, Relation.ReflTransGen (Turn w sale) { soups := 1, cake := false } x ∧ x.cake = false := by
  refine ⟨{ soups := 1, cake := false }, ?_, rfl⟩
  refine .head (b := { soups := 1, cake := true }) (.bake rfl) ?_
  refine .head (b := { soups := 1, cake := false }) (.order .cake ?_) ?_
  · cases sale <;> grind [Dearest, OnMenu, cost, cases Dish]
  exact .refl

/-! ### W2. Only the cake can be the dearest dish: R8, R9, R10, then R4 and R5; back: R9, R6 -/
example (w : Dish → Nat) (hw : w .soup < w .cake) (m : Menu) (hc : m.cake = true) (d : Dish) :
    Dearest w false m d ↔ d = .cake := by
  constructor
  rintro ⟨hd, hmax⟩
  have h := hmax .cake hc
  cases d
  · grind [cost]
  · rfl
  rintro rfl
  grind [Dearest, OnMenu, cost, cases Dish]

/-! ### W3. A run whose steps all lead back to the start goes nowhere: R11, R5 -/
example {α : Type} (r : α → α → Prop) (a b : α) (hr : ∀ c, r a c → c = a)
    (h : Relation.ReflTransGen r a b) : b = a := by
  induction h with
  | refl => ?_
  | tail _ hs ih => ?_
  · rfl
  · grind

/-! ### W4. A fact about every reachable menu: R11, R14, R12, R6 -/
theorem soups_le (w : Dish → Nat) (sale : Bool) (m : Menu)
    (h : Relation.ReflTransGen (Turn w sale) { soups := 2, cake := false } m) : m.soups ≤ 2 := by
  induction h with
  | refl => ?_
  | tail _ hs ih => ?_
  · simp
  cases hs with
  | bake h => ?_
  | order d h => ?_
  · grind
  · grind [serve, cases Dish]

end M368Guide
