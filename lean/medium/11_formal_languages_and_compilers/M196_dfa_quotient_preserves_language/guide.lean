/- Guide for M196 (Quotienting a DFA by a congruence preserves its language).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a DFA that counts letters mod 4,
the natural numbers modulo 5).
Assumed: Lean basics.
-/
import Mathlib.Computability.DFA
import Mathlib.Tactic

namespace M196Guide

/-- Counts the letters read, mod 4: the state goes 0 → 1 → 2 → 3 → 0 → …, whatever the letter is.
`s.val` is the natural number inside `s : Fin 4`; the infoview prints it as `↑s`. -/
def len4 : DFA Bool (Fin 4) where
  step s _ := ⟨(s.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  start := 0
  accept := {0}

/-- Two numbers are related when they have the same remainder mod 5. -/
def mod5 : Setoid ℕ where
  r m n := m % 5 = n % 5
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- "Add 3" on the classes of `mod5`. The proof says that related numbers stay related. -/
def add3 (q : Quotient mod5) : Quotient mod5 :=
  Quotient.map (fun n => n + 3) (fun m n (h : m % 5 = n % 5) => (by omega : (m + 3) % 5 = (n + 3) % 5)) q

/-- The classes that contain a number whose last decimal digit is 2. -/
def endsIn2 : Set (Quotient mod5) := {q | ∃ n ∈ {n : ℕ | n % 10 = 2}, ⟦n⟧ = q}

/-! # Part R · Reference entries -/

/-! ## A run, letter by letter -/

/-! ### R1. `intro w`, then `induction w with | nil | cons a w ih` · goal list: one goal → two goals
Introduce only the word. The state `s` stays under its `∀`, so `ih` speaks about every state. The entry
writes `=> ?_` so that both cases show up as goals; you may put the tactics right after each `=>`. -/
example {α σ : Type} (Q : List α → σ → Prop) (h0 : ∀ s, Q [] s)
    (h1 : ∀ a w, (∀ s, Q w s) → ∀ s, Q (a :: w) s) : ∀ (w : List α) (s : σ), Q w s := by
  intro w
  induction w with | nil => ?_ | cons a w ih => ?_
  · exact h0
  · exact h1 a w ih

/-! ### R2. `DFA.evalFrom_nil` · goal: the state reached from `s` by the empty word → `s` -/
example {α σ : Type} (M : DFA α σ) (s : σ) (P : σ → Prop) (h : P s) : P (M.evalFrom s []) := by
  rw [DFA.evalFrom_nil]
  exact h

/-! ### R3. `DFA.evalFrom_cons` · goal: run over `a :: w` from `s` → run over `w` from `M.step s a` -/
example {α σ : Type} (M : DFA α σ) (s : σ) (a : α) (w : List α) (P : σ → Prop)
    (h : P (M.evalFrom (M.step s a) w)) : P (M.evalFrom s (a :: w)) := by
  rw [DFA.evalFrom_cons]
  exact h

/-! ### R4. `rfl` · closes an equation whose two sides compute to the same thing
A function made with `Quotient.map f` sends the class `⟦n⟧` to the class `⟦f n⟧`. -/
example (n : ℕ) : add3 ⟦n⟧ = ⟦n + 3⟧ := by
  rfl

/-! ## From languages to states -/

/-! ### R5. `ext w` · goal `L = K` (languages) → context gains the word `w`, goal is an `↔` -/
example {α : Type} (L K : Language α) (h : ∀ w, w ∈ L ↔ w ∈ K) : L = K := by
  ext w
  exact h w

/-! ### R6. `DFA.mem_accepts` · goal: `w` is accepted → the state after `w` is an accepting state -/
example {α σ : Type} (M : DFA α σ) (w : List α) (P : Prop → Prop) (h : P (M.eval w ∈ M.accept)) :
    P (w ∈ M.accepts) := by
  rw [DFA.mem_accepts]
  exact h

/-! ### R7. `have h : T := e` · context gains `h : T`, also when `e` proves `T` only after unfolding
`M.eval w` is by definition `M.evalFrom M.start w`. `rw` does not see that, but `have` with a type does. -/
example {α σ : Type} (M : DFA α σ) (f : List α → σ) (hf : ∀ w, M.evalFrom M.start w = f w)
    (w : List α) (P : σ → Prop) (hP : P (f w)) : P (M.eval w) := by
  have h : M.eval w = f w := hf w
  rw [h]
  exact hP

/-! ## Sets of classes -/

/-! ### R8. `constructor` on an `↔` · goal list: one goal → two implications -/
example (A B : Prop) (h1 : A → B) (h2 : B → A) : A ↔ B := by
  constructor
  · exact h1
  · exact h2

/-! ### R9. `obtain ⟨x, hx, hxy⟩ := h` · context: membership in `{y | ∃ x ∈ A, f x = y}` → its parts -/
example {α β : Type} (f : α → β) (A : Set α) (y : β) (G : Prop) (hG : ∀ x ∈ A, f x = y → G)
    (h : y ∈ {y | ∃ x ∈ A, f x = y}) : G := by
  obtain ⟨x, hx, hxy⟩ := h
  exact hG x hx hxy

/-! ### R10. `Quotient.exact` · context gains `s ≈ t`, from an equation of classes `⟦s⟧ = ⟦t⟧` -/
example {σ : Type} (r : Setoid σ) (s t : σ) (G : Prop) (hG : r s t → G)
    (h : (⟦s⟧ : Quotient r) = ⟦t⟧) : G := by
  have hr := Quotient.exact h
  exact hG hr

/-! ### R11. `exact h.mp ha` · closes the goal `B`, from `h : A ↔ B` and `ha : A` -/
example (A B : Prop) (h : A ↔ B) (ha : A) : B := by
  exact h.mp ha

/-! ### R12. `exact ⟨x, hx, rfl⟩` · closes a membership in `{y | ∃ x ∈ A, f x = y}` -/
example {α β : Type} (f : α → β) (A : Set α) (x : α) (hx : x ∈ A) : f x ∈ {y | ∃ x ∈ A, f x = y} := by
  exact ⟨x, hx, rfl⟩

/-! ## From an equation of languages to one word -/

/-! ### R13. `change T at h` · context: `h : S` → `h : T`, if the two are equal by unfolding definitions
`mod5 m n` says that `mod5` relates `m` and `n`. It unfolds to the equation in the definition of `mod5`. -/
example (m n : ℕ) (G : Prop) (hG : m % 5 = n % 5 → G) (h : mod5 m n) : G := by
  change m % 5 = n % 5 at h
  exact hG h

/-! ### R14. `have hx : x ∈ L ↔ x ∈ K := by rw [h]` · context gains one `↔`, for the word `x` you choose -/
example {α : Type} (L K : Language α) (h : L = K) (x : List α) (G : Prop)
    (hG : (x ∈ L ↔ x ∈ K) → G) : G := by
  have hx : x ∈ L ↔ x ∈ K := by rw [h]
  exact hG hx

/-! ### R15. `DFA.mem_acceptsFrom` · goal: `w ∈ M.acceptsFrom s` → the state reached from `s` is accepting -/
example {α σ : Type} (M : DFA α σ) (s : σ) (w : List α) (P : Prop → Prop)
    (h : P (M.evalFrom s w ∈ M.accept)) : P (w ∈ M.acceptsFrom s) := by
  rw [DFA.mem_acceptsFrom]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A fact about runs from every state: R1, R2 and R3, then `ih` at the next state -/
example : ∀ (w : List Bool) (s : Fin 4), (len4.evalFrom s w).val = (s.val + w.length) % 4 := by
  intro w
  induction w with | nil => ?_ | cons a w ih => ?_
  · intro s
    rw [DFA.evalFrom_nil, List.length_nil]
    omega
  intro s
  rw [DFA.evalFrom_cons]
  have hs : (len4.step s a).val = (s.val + 1) % 4 := rfl
  rw [ih, hs, List.length_cons]
  omega

/-! ### W2. Why "from every state"? With one fixed state, `ih` does not fit
After R3 the run starts in `len4.step 0 a`, but `ih` speaks only about runs that start in `0`. Here `h`
stands for the missing, more general fact. -/
example (w : List Bool)
    (h : ∀ (w : List Bool) (s : Fin 4), (len4.evalFrom s w).val = (s.val + w.length) % 4) :
    (len4.evalFrom 0 w).val = w.length % 4 := by
  induction w with | nil => ?_ | cons a w ih => ?_
  · rfl
  rw [DFA.evalFrom_cons]
  rw [h, List.length_cons]
  change ((0 + 1) % 4 + w.length) % 4 = (w.length + 1) % 4
  omega

/-! ### W3. A class in `endsIn2`: R9, then R10. The representative you get need not be your number
`⟦7⟧ ∈ endsIn2`, because `⟦2⟧ = ⟦7⟧`, but 7 does not end in 2. What `m` shares with `n` is only what the
relation keeps: the remainder mod 5. -/
example (m : ℕ) (h : ⟦m⟧ ∈ endsIn2) : m % 5 = 2 := by
  obtain ⟨n, hn, hnm⟩ := h
  have hr := Quotient.exact hnm
  change n % 5 = m % 5 at hr
  change n % 10 = 2 at hn
  omega

example : ⟦7⟧ ∈ endsIn2 := by
  exact ⟨2, rfl, Quotient.sound (rfl : 2 % 5 = 7 % 5)⟩

/-! ### W4. An equation of languages, used for one word: R14, then R15, R3 and R2 at `hx` -/
example {α σ : Type} (M : DFA α σ) (L : Language α) (s : σ) (a b : α) (h : M.acceptsFrom s = L) :
    M.step (M.step s a) b ∈ M.accept ↔ [a, b] ∈ L := by
  have hx : [a, b] ∈ M.acceptsFrom s ↔ [a, b] ∈ L := by rw [h]
  rw [DFA.mem_acceptsFrom] at hx
  rw [DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_nil] at hx
  exact hx

end M196Guide
