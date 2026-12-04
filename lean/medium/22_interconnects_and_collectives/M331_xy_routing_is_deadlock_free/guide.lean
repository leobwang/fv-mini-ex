/- Guide for M331 (XY routing on a mesh admits a channel numbering; adaptive minimal routing does not).
Part R: one reference entry per tactic, command or library name the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use the guide's own objects below, NOT the exercise's channels: a lift `Ride` (a floor and
a move `up` or `down`), its `fare`, a lift controller `pick`, and the floor bounds `inBuilding`.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics up to E033, and E173 (`Relation.TransGen`, `tail`, `single`).
-/

namespace M331Guide

/-- The two moves of a lift. -/
inductive Move where
  | up | down
  deriving Repr

/-- A lift ride: the floor it leaves and its move. -/
structure Ride where
  floor : Nat
  move : Move
  deriving Repr

/-- The floor a move leads to. -/
def next (u : Nat) (m : Move) : Nat :=
  match m with
  | .up => u + 1
  | .down => u - 1

/-- A lift controller: the move a passenger at floor `u` bound for floor `t` makes next. -/
def pick (u t : Nat) : Option Move :=
  if u < t then some .up else if t < u then some .down else none

/-- Both floors of the ride lie in a building with floors `0, …, n - 1`. -/
def inBuilding (n : Nat) (r : Ride) : Prop :=
  r.floor < n ∧
    match r.move with
    | .up => r.floor + 1 < n
    | .down => 0 < r.floor

/-! # Part R · Reference entries -/

/-! ## Designing a numbering -/

/-! ### R1. A definition by `match` on a field · goal: `simp [fare]` evaluates it on a value
`match r.move with | .up => … | .down => …` gives one formula per constructor. `⟨6, .down⟩` is the
structure value with `floor := 6` and `move := .down`; `.down` is short for `Move.down`. -/
def fare (r : Ride) : Nat :=
  match r.move with
  | .up => 2 * r.floor
  | .down => r.floor + 7

example (P : Nat → Prop) (h : P 13) : P (fare ⟨6, .down⟩) := by
  simp [fare]
  exact h

/-! ### R2. `Nat` subtraction stops at 0 · goal: `simp` evaluates `3 - 5` to `0`
So `n - x` counts down as `x` grows only while `x ≤ n`. `omega` proves the step down when it has
the bound as a hypothesis, and fails without it. -/
example (P : Nat → Prop) (h : P 0) : P (3 - 5) := by
  simp
  exact h

example (n x : Nat) (hx : x < n) : n - (x + 1) < n - x := by
  omega

/-! ### R3. `#eval l.filter fun p => !(f p.1 < f p.2)` · no goal: prints the pairs where `f` fails
`List.filter` keeps the elements for which the test is `true`; `!` negates it, and `f p.1 < f p.2` is
evaluated as a `Bool`. `[]` means `f` increases on every pair. This one prints `[(3, 1)]`. -/
#eval [(1, 2), (3, 1), (2, 5)].filter fun p => !(p.1 < p.2)

/-! ## Proving a numbering increases -/

/-! ### R4. `obtain ⟨ha, hb, t, ht⟩ := h` · context: `h : A ∧ B ∧ ∃ t, Q t` → its pieces
One name per conjunct, and two (the witness, then its property) for the `∃`. `h` leaves the context. -/
example (A B G : Prop) (Q : Nat → Prop) (h : A ∧ B ∧ ∃ t, Q t) (k : ∀ t, A → B → Q t → G) : G := by
  obtain ⟨ha, hb, t, ht⟩ := h
  exact k t ha hb ht

/-! ### R5. `grind [d₁, d₂]` · closes a goal: unfolds the listed definitions, splits every `if` and
`match` in them, and does linear arithmetic on what is left
Without a name in the list, `grind` treats that definition as an unknown function, and fails. -/
example (u t : Nat) (m : Move) (h : pick u t = some m) : next u m ≠ u := by
  grind [pick, next]

/-! ## Exhibiting a cycle -/

/-! ### R6. `intro h`, then `apply h ⟨6, .down⟩` · goal `¬ ∀ r, ¬ P r` → `P` at that value
`¬ Q` means `Q → False`, so `intro h` leaves `False`; `h ⟨6, .down⟩ : ¬ P ⟨6, .down⟩`. -/
example (P : Ride → Prop) (hp : P ⟨6, .down⟩) : ¬ ∀ r, ¬ P r := by
  intro h
  apply h ⟨6, .down⟩
  exact hp

/-! ### R7. `refine Relation.TransGen.tail (b := m) ?_ ?_` · goal list: a chain to `c` → a chain to
`m`, then the last hop `r m c` as its own goal -/
example {C : Type} (r : C → C → Prop) (a m c : C) (ham : Relation.TransGen r a m) (hmc : r m c) :
    Relation.TransGen r a c := by
  refine Relation.TransGen.tail (b := m) ?_ ?_
  exact ham
  exact hmc

/-! ### R8. `refine Relation.TransGen.single ?_` · goal: a chain of one step → that step -/
example {C : Type} (r : C → C → Prop) (a b : C) (hab : r a b) : Relation.TransGen r a b := by
  refine Relation.TransGen.single ?_
  exact hab

/-! ### R9. `refine ⟨?_, rfl, t, ?_⟩` · goal list: `A ∧ x = y ∧ ∃ t, Q t` → `A` and `Q t`
`rfl` proves an equation that holds by computation (`next 3 .up = 4`), `t` is the witness of the `∃`,
and each `?_` becomes a goal. -/
example (A : Prop) (Q : Nat → Prop) (ha : A) (hq : Q 5) : A ∧ next 3 .up = 4 ∧ ∃ t, Q t := by
  refine ⟨?_, rfl, 5, ?_⟩
  exact ha
  exact hq

/-! ### R10. `simp [inBuilding, pick]` · closes a fact about concrete values: it unfolds the names,
evaluates the `match`, `if`, pair projections such as `(4, 1).fst`, and the numerals
`decide` cannot do this: `inBuilding` is a definition with no `Decidable` instance. -/
example : inBuilding 5 ⟨(4, 1).fst, .down⟩ ∧ pick 3 0 = some .down := by
  simp [inBuilding, pick]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A numbering for up-rides: test it (R3), then `obtain` (R4) and `grind` (R5)
`upNext r r'`: a passenger bound for `t` rides `r` up and then takes `r'`. The `fare` of R1 grows
along it. The test prints `[]`. -/
def upNext (r r' : Ride) : Prop :=
  r.move = .up ∧ r'.floor = r.floor + 1 ∧
    ∃ t : Nat, pick r.floor t = some r.move ∧ pick r'.floor t = some r'.move

#eval [((⟨0, .up⟩ : Ride), (⟨1, .up⟩ : Ride)), (⟨1, .up⟩, ⟨2, .up⟩)].filter
  fun p => !(fare p.1 < fare p.2)

example (r r' : Ride) (h : upNext r r') : fare r < fare r' := by
  obtain ⟨hm, hf, t, h1, h2⟩ := h
  grind [pick, fare]

/-! ### W2. A two-hop cycle of a relation on rides: R6, R7, R8, then R9 and R10 on each hop
`bounce r r'`: ride `r` stays in a 2-floor building, `r'` leaves where `r` arrives, and the controller
sends some passenger bound for a floor `t < 2` on `r'`. -/
def bounce (r r' : Ride) : Prop :=
  inBuilding 2 r ∧ r'.floor = next r.floor r.move ∧ ∃ t : Nat, t < 2 ∧ pick r'.floor t = some r'.move

example : ¬ ∀ r, ¬ Relation.TransGen bounce r r := by
  intro h
  apply h ⟨0, .up⟩
  refine Relation.TransGen.tail (b := ⟨1, .down⟩) ?_ ?_
  refine Relation.TransGen.single ?_
  · refine ⟨?_, rfl, 0, ?_⟩ <;> simp [inBuilding, pick]
  · refine ⟨?_, rfl, 1, ?_⟩ <;> simp [inBuilding, pick]

end M331Guide
