/- Guide for M315 (Any window with k new pages forces a miss).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`G` with `g : … → G` is an arbitrary goal: those entries change the context and leave `G` alone.
The induction entries use the relation `Trip` below (trips over free roads and toll roads), NOT the
exercise's `Run`.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics up to E033, and E167 (building an inductive relation from its constructors).
-/
import Mathlib

namespace M315Guide

/-- `Trip F T a c n`: a trip from town `a` to town `c` over the free roads `F` and the toll roads `T`
(a road is a pair `(from, to)`) that pays `n` tolls. A free road costs nothing, a toll road costs 1. -/
inductive Trip (F T : Finset (ℕ × ℕ)) : ℕ → ℕ → ℕ → Prop where
  | stop (a : ℕ) : Trip F T a a 0
  | free {a b c n : ℕ} (hab : (a, b) ∈ F) (rest : Trip F T b c n) : Trip F T a c n
  | toll {a b c n : ℕ} (hab : (a, b) ∈ T) (rest : Trip F T b c n) : Trip F T a c (n + 1)

/-! # Part R · Reference entries -/

/-! ## Induction on an inductive relation -/

/-! ### R1. `generalize hc : 0 = n at h` · context: the fixed index `0` of `h` becomes a variable `n`
`induction h` needs every index of `h` to be a variable. `hc : 0 = n` remembers what `n` was. -/
example (F T : Finset (ℕ × ℕ)) (a b : ℕ) (G : Prop) (h : Trip F T a b 0)
    (g : ∀ n, 0 = n → Trip F T a b n → G) : G := by
  generalize hc : 0 = n at h
  exact g n hc h

/-! ### R2. `induction h` · goal list: one goal per constructor; `hc` goes into every case
The recursive premise `rest` gets an induction hypothesis (`rest_ih✝`, or `ih` when named with
`induction h with | free hab rest ih => …`). Because `hc` mentions the index, the IH needs it too:
`0 = n✝ → …`. Here the free roads only go uphill, so a toll-free trip ends no lower than it starts. -/
example (F T : Finset (ℕ × ℕ)) (hF : ∀ a b, (a, b) ∈ F → a ≤ b) (a b n : ℕ) (hc : 0 = n)
    (h : Trip F T a b n) : a ≤ b := by
  induction h
  case stop => exact le_refl _
  case free hab rest ih => exact le_trans (hF _ _ hab) (ih hc)
  case toll => omega

/-! ### R3. `omega` · closes the goal, whatever it is, when the context is contradictory over `ℕ`
Here the contradiction is `hc : 0 = n + 1`. `omega` reads `+`, `-`, `≤`, `<`, `=` with numerals, and
treats any other term (`s.card`, `f x`) as an unknown number. On an arithmetic goal it also uses the
goal itself (second example: the four facts form an impossible cycle `k ≤ x ≤ y < z ≤ k`). -/
example (n : ℕ) (G : Prop) (hc : 0 = n + 1) : G := by
  omega

example (x y z k : ℕ) (h1 : k ≤ x) (h2 : x ≤ y) (h3 : y < z) (h4 : z ≤ k) : 1 ≤ 0 := by
  omega

/-! ### R4. `ih hc` · the IH applied to `hc` is its conclusion; `have` puts it in the context -/
example (A B G : Prop) (hc : A) (ih : A → B) (g : B → G) : G := by
  have h := ih hc
  exact g h

/-! ## Pages a list requests: `List.toFinset` -/

/-! ### R5. `simp` · closes `[].toFinset ⊆ s`: the empty list requests nothing -/
example {α : Type} [DecidableEq α] (s : Finset α) : ([] : List α).toFinset ⊆ s := by
  simp

/-! ### R6. `List.toFinset_cons` · goal: `(a :: l).toFinset` → `insert a l.toFinset` -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (P : Finset α → Prop)
    (h : P (insert a l.toFinset)) : P (a :: l).toFinset := by
  rw [List.toFinset_cons]
  exact h

/-! ### R7. `Finset.insert_subset` · `a ∈ t → s ⊆ t → insert a s ⊆ t`; `apply` leaves both premises -/
example {α : Type} [DecidableEq α] (a : α) (s t : Finset α) (ha : a ∈ t) (hs : s ⊆ t) :
    insert a s ⊆ t := by
  apply Finset.insert_subset
  exact ha
  exact hs

/-! ## Counting: from `⊆` to `card` -/

/-! ### R8. `rcases n with _ | n` · goal list: one goal for `n = 0`, one for `n + 1` -/
example (n : ℕ) (P : ℕ → Prop) (h0 : P 0) (hs : ∀ m, P (m + 1)) : P n := by
  rcases n with _ | n
  exact h0
  exact hs n

/-! ### R9. `Finset.erase_subset_erase` · `s ⊆ t → s.erase a ⊆ t.erase a`: the element `a` comes first -/
example {α : Type} [DecidableEq α] (a : α) (s t : Finset α) (G : Prop) (hst : s ⊆ t)
    (g : s.erase a ⊆ t.erase a → G) : G := by
  have h := Finset.erase_subset_erase a hst
  exact g h

/-! ### R10. `Finset.card_le_card` · `s ⊆ t → s.card ≤ t.card` -/
example {α : Type} (s t : Finset α) (G : Prop) (hst : s ⊆ t) (g : s.card ≤ t.card → G) : G := by
  have h := Finset.card_le_card hst
  exact g h

/-! ### R11. `Finset.card_erase_lt_of_mem` · `a ∈ s → (s.erase a).card < s.card` -/
example {α : Type} [DecidableEq α] (a : α) (s : Finset α) (G : Prop) (ha : a ∈ s)
    (g : (s.erase a).card < s.card → G) : G := by
  have h := Finset.card_erase_lt_of_mem ha
  exact g h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A toll-free trip ends no lower than it starts: R1, then R2 with R3 and R4 in the cases
The free roads only go uphill, so a trip that pays no toll ends at least as high as it started.
`case free hab rest ih =>` names the case's arguments; `induction h with | stop a => …
| free hab rest ih => … | toll => omega` is the same proof in one tactic. -/
example (F T : Finset (ℕ × ℕ)) (hF : ∀ a b, (a, b) ∈ F → a ≤ b) (a b : ℕ)
    (h : Trip F T a b 0) : a ≤ b := by
  generalize hc : 0 = n at h
  induction h
  case stop a => exact le_refl a
  case free hab rest ih =>
    have h1 := hF _ _ hab
    have h2 := ih hc
    omega
  case toll => omega

/-! ### W2. Erase, compare, count: R9, R10, R11, then R3
A subset of a 3-element set, with one element of the big set removed, has at most 2 elements. -/
example (s t : Finset ℕ) (hst : s ⊆ t) (ht : 5 ∈ t) (h3 : t.card ≤ 3) : (s.erase 5).card ≤ 2 := by
  have h1 := Finset.card_le_card (Finset.erase_subset_erase 5 hst)
  have h2 := Finset.card_erase_lt_of_mem ht
  omega

/-! ### W3. `List.toFinset` on a concrete list: `decide` evaluates it -/
example : ([4, 7, 4] : List ℕ).toFinset.erase 4 = {7} := by
  decide

end M315Guide
