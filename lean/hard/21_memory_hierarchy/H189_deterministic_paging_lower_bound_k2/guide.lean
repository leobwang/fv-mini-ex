/- Guide for H189 (No deterministic paging policy beats ratio k (k = 2)).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. (It is
NOT the exercise's policy `P`.) A hypothesis `h` in an entry is only there to finish the example; it
shows what the goal became. The entries use the placeholder objects below (`countUp`, `firstIn`,
`Picker`, and `coldMisses` from E168), NOT the exercise's `adv`, `Policy` or `onlineMisses`.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics up to E033, and E167 (the `Run` constructors).
-/
import Mathlib

namespace H189Guide

/-- `countUp s m`: the `m` numbers `s, s + 1, …`; `m` is the fuel (how many are still to come). -/
def countUp : ℕ → ℕ → List ℕ
  | _, 0 => []
  | s, m + 1 => s :: countUp (s + 1) m

/-- `firstIn C`: the first of `0, 1` that lies in `C`, else `2`. -/
def firstIn (C : Finset (Fin 3)) : Fin 3 :=
  if 0 ∈ C then 0 else if 1 ∈ C then 1 else 2

/-- A rule that picks an element of every nonempty finite set (a structure with a data field and a
proof field). -/
structure Picker (α : Type) where
  pick : Finset α → α
  pick_mem : ∀ C : Finset α, C.Nonempty → pick C ∈ C

/-- Misses of an unbounded cache (E168): `seen` is what it holds, the list the requests to serve. -/
def coldMisses : List ℕ → List ℕ → ℕ
  | _, [] => 0
  | seen, x :: σ => (if x ∈ seen then 0 else 1) + coldMisses (x :: seen) σ

/-! # Part R · Reference entries -/

/-! ## A definition by recursion on fuel -/

/-! ### R1. `rw [countUp]` · goal: one step of a recursive definition unfolds
`rw` uses the equation whose pattern matches: fuel `m + 1` gives the second line, fuel `0` the first.
`rw [countUp] at h ⊢` unfolds in `h` and in the goal at once. -/
example (P : List ℕ → Prop) (s m : ℕ) (h : P (s :: countUp (s + 1) m)) :
    P (countUp s (m + 1)) := by
  rw [countUp]
  exact h

example (P : List ℕ → Prop) (s : ℕ) (h : P []) : P (countUp s 0) := by
  rw [countUp]
  exact h

/-! ### R2. `decide` on a statement about every `Finset (Fin 3)` · closes it
`Fin 3` has 3 elements and `Finset (Fin 3)` has 8, so `∀ C : Finset (Fin 3), ∀ x : Fin 3, …` is a
finite check. Every name in the goal must be bound by `∀` (or be a concrete value); a goal that
mentions a name from the context stops `decide` (*Expected type must not contain free variables*).
A hypothesis the goal does not mention does no harm. -/
example : ∀ C : Finset (Fin 3), C.Nonempty → firstIn C ∈ C := by
  decide

example : ∀ C : Finset (Fin 3), ∀ x : Fin 3, C.card = 2 → ∃ v ∈ C, v ≠ x := by
  decide

/-! ## Induction on the fuel -/

/-! ### R3. `induction m` on a goal that starts with `∀ s` · goal list: `zero` and `succ`
The `∀ s` stays in both goals, so the IH `∀ s, P s m` can be used at any `s` (here `s + 1`).
`induction m with | zero => … | succ m ih => …` names the new variables. -/
example (P : ℕ → ℕ → Prop) (h0 : ∀ s, P s 0) (hs : ∀ m, (∀ s, P s m) → ∀ s, P s (m + 1))
    (m : ℕ) : ∀ s, P s m := by
  induction m
  case zero => exact h0
  case succ m ih => exact hs m ih

/-! ## Facts from the context -/

/-! ### R4. `Finset.card_pos` · `0 < s.card ↔ s.Nonempty`; `.mp` reads it left to right -/
example {α : Type} (C : Finset α) (hC : C.card = 2) (G : Prop) (g : C.Nonempty → G) : G := by
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  exact g hne

/-! ### R5. A proof field of a structure is a lemma · context gains `Q.pick C ∈ C`
`Q.pick_mem` is `∀ C, C.Nonempty → Q.pick C ∈ C` for this `Q`; give it its arguments. -/
example {α : Type} (Q : Picker α) (C : Finset α) (hne : C.Nonempty) (G : Prop)
    (g : Q.pick C ∈ C → G) : G := by
  have hv := Q.pick_mem C hne
  exact g hv

/-! ### R6. `obtain ⟨…⟩ := h` · context: `h : A ∧ B` or `h : ∃ v ∈ S, Q v` is split into its parts -/
example (A B G : Prop) (h : A ∧ B) (g : A → B → G) : G := by
  obtain ⟨ha, hb⟩ := h
  exact g ha hb

example {α : Type} (Q : α → Prop) (S : Finset α) (G : Prop) (h : ∃ v ∈ S, Q v)
    (g : ∀ v, v ∈ S → Q v → G) : G := by
  obtain ⟨v, hv, hq⟩ := h
  exact g v hv hq

-- Applying a `∀` hypothesis and splitting in one line: `hT` fixes `C := T`, but nothing fixes `y`,
-- so `y` is written out; `ih _ _ hT` fails with "don't know how to synthesize placeholder".
example {α : Type} (f : α → α) (A B : α → Finset α → Prop) (G : Prop) (a : α) (T : Finset α)
    (ih : ∀ (y : α) (C : Finset α), C.card = 2 → A y C ∧ B y C) (hT : T.card = 2)
    (g : A (f a) T → B (f a) T → G) : G := by
  obtain ⟨ih1, ih2⟩ := ih (f a) _ hT
  exact g ih1 ih2

/-! ## Rewriting the goal -/

/-! ### R7. `List.length_cons` · `(a :: l).length = l.length + 1` -/
example {α : Type} (a : α) (l : List α) (P : ℕ → Prop) (h : P (l.length + 1)) :
    P (a :: l).length := by
  rw [List.length_cons]
  exact h

example {α : Type} (a b : α) (l : List α) (c : ℕ) (hc : c ≤ (b :: l).length) :
    c ≤ (a :: b :: l).length := by
  simp only [List.length_cons] at hc ⊢
  omega

/-! ### R8. `if_neg` · `¬c → (if c then a else b) = b`: `rw [if_neg hc]` takes the `else` branch
`if_pos hc` (with `hc : c`) takes the `then` branch. -/
example {α : Type} (c : Prop) [Decidable c] (hc : ¬c) (a b : α) (P : α → Prop) (h : P b) :
    P (if c then a else b) := by
  rw [if_neg hc]
  exact h

/-! ### R9. `omega` · closes linear arithmetic over `ℕ`, a conjunction of such facts included -/
example (m : ℕ) : m + 2 = 2 + m ∧ 2 * (m + 1) ≤ 2 * m + 3 := by
  omega

example (c t : ℕ) (hc : 3 * c ≤ t) : 3 * (c + 1) ≤ t + 3 := by
  omega

/-! ## Chains: no two neighbours related wrongly -/

/-! ### R10. `List.IsChain.nil`, `List.IsChain.singleton` · close a chain goal on `[]` and `[a]`
`List.IsChain R l` says every two neighbours `a, b` of `l` (in this order) satisfy `R a b`. -/
example {α : Type} (R : α → α → Prop) : List.IsChain R [] := by
  exact List.IsChain.nil

example {α : Type} (R : α → α → Prop) (a : α) : List.IsChain R [a] := by
  exact List.IsChain.singleton a

/-! ### R11. `rcases n with _ | n` · goal list: one goal for `n = 0`, one for `n + 1` -/
example (n : ℕ) (P : ℕ → Prop) (h0 : P 0) (hs : ∀ m, P (m + 1)) : P n := by
  rcases n with _ | n
  exact h0
  exact hs n

/-! ### R12. `List.IsChain.cons_cons` · `R a b → IsChain R (b :: l) → IsChain R (a :: b :: l)`
`refine List.IsChain.cons_cons ?_ ih` leaves only the first pair to check. -/
example {α : Type} (R : α → α → Prop) (a b : α) (l : List α) (hab : R a b)
    (ih : List.IsChain R (b :: l)) : List.IsChain R (a :: b :: l) := by
  refine List.IsChain.cons_cons ?_ ih
  exact hab

/-! ## Proving `≠` -/

/-! ### R13. `intro heq` on `a ≠ b` · `a ≠ b` means `a = b → False`: context gains `heq`, goal `False` -/
example {α : Type} (a b : α) (g : a = b → False) : a ≠ b := by
  intro heq
  exact g heq

/-! ### R14. `apply hn` with `hn : ¬p` · goal `False` → goal `p` (`¬p` means `p → False`) -/
example (p : Prop) (hn : ¬p) (hp : p) : False := by
  apply hn
  exact hp

/-! ### R15. `Finset.mem_insert_self` · `a ∈ insert a s`: closes the goal -/
example {α : Type} [DecidableEq α] (a : α) (s : Finset α) : a ∈ insert a s := by
  exact Finset.mem_insert_self a s

/-! ## A theorem proved by pattern matching -/

/-! ### R16. A recursive theorem: one line per pattern, recursive calls on smaller lists
The statement starts with `∀ l`, there is no `:= by`, and each line `| pattern => proof` proves one
shape of list. A call of the theorem itself on `y :: t` or `t` (parts of `x :: y :: t`) is an
induction hypothesis; Lean checks that every call is on a smaller list. -/
theorem two_step (P : List ℕ → Prop) (h0 : P []) (h1 : ∀ x, P [x])
    (h2 : ∀ x y t, P (y :: t) → P t → P (x :: y :: t)) : ∀ l, P l
  | [] => h0
  | [x] => h1 x
  | x :: y :: t => h2 x y t (two_step P h0 h1 h2 (y :: t)) (two_step P h0 h1 h2 t)

/-! ### R17. `by_cases hp : p` · goal list: one goal with `hp : p`, one with `hp : ¬p` -/
example (p G : Prop) [Decidable p] (h1 : p → G) (h2 : ¬p → G) : G := by
  by_cases hp : p
  · exact h1 hp
  · exact h2 hp

/-! ### R18. `obtain ⟨v, hv⟩ : C.Nonempty := …` · context gains an element of `C`
`C.Nonempty` is `∃ v, v ∈ C`, so `obtain` splits it; the `: C.Nonempty` says what the proof proves. -/
example {α : Type} (C : Finset α) (hC : C.card = 2) (G : Prop) (g : ∀ v, v ∈ C → G) : G := by
  obtain ⟨v, hv⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
  exact g v hv

/-! ### R19. `List.isChain_cons_cons` · `IsChain R (a :: b :: l) ↔ R a b ∧ IsChain R (b :: l)` -/
example {α : Type} (R : α → α → Prop) (a b : α) (l : List α) (G : Prop)
    (h : List.IsChain R (a :: b :: l)) (g : R a b ∧ List.IsChain R (b :: l) → G) : G := by
  rw [List.isChain_cons_cons] at h
  exact g h

/-! ### R20. `Ne.symm` · `a ≠ b → b ≠ a` -/
example {α : Type} (a b : α) (h : a ≠ b) (G : Prop) (g : b ≠ a → G) : G := by
  have h' := Ne.symm h
  exact g h'

/-! ### R21. `List.IsChain.tail` · a chain's tail is a chain
`h.tail` has type `IsChain R (b :: l).tail`, which Lean accepts wherever `IsChain R l` is asked for. -/
example {α : Type} (R : α → α → Prop) (b : α) (l : List α) (h : List.IsChain R (b :: l))
    (G : Prop) (g : List.IsChain R l → G) : G := by
  have ht : List.IsChain R l := h.tail
  exact g ht

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. `countUp` never repeats a number twice in a row: R3, R1, R10, R11, R12, R13, R9 -/
example (m : ℕ) : ∀ s, (countUp s m).IsChain (· ≠ ·) := by
  induction m with
  | zero =>
    intro s
    rw [countUp]
    exact List.IsChain.nil
  | succ m ih =>
    intro s
    have ihs := ih (s + 1)
    rcases m with _ | m
    · rw [countUp, countUp]
      exact List.IsChain.singleton _
    · rw [countUp] at ihs ⊢
      rw [countUp]
      refine List.IsChain.cons_cons ?_ ihs
      intro heq
      omega

/-! ### W2. One step of a miss counter, with the `if` decided by a hypothesis: R1, R7, R8, R9 -/
example (seen σ : List ℕ) (x : ℕ) (hx : x ∉ seen) (h : coldMisses (x :: seen) σ = 3) :
    (x :: σ).length = σ.length + 1 ∧ coldMisses seen (x :: σ) = 4 := by
  rw [List.length_cons, coldMisses]
  rw [if_neg hx, h]
  omega

/-! ### W3. A theorem by pattern matching with a two-step recursion: R16, R19, R21
In a list of booleans with no two equal neighbours, at most about half are `true`. -/
theorem half_true : ∀ l : List Bool, l.IsChain (· ≠ ·) → 2 * l.count true ≤ l.length + 1
  | [], _ => by simp
  | [x], _ => by cases x <;> simp
  | x :: y :: t, h => by
    rw [List.isChain_cons_cons] at h
    have ih := half_true t h.2.tail
    cases x <;> cases y <;> simp_all <;> omega

end H189Guide
