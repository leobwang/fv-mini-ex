/- Guide for H127 (3-stage pipeline with forwarding refines the ISA).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `g` in an entry is only there to finish the example; it shows what the goal became.
The entries use the guide's own objects below, NOT the exercise's machine: the scoreboard of a game.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics (E001–E033), in particular `structure`, `inductive`, `match` and `induction`.
-/
import Mathlib.Logic.Function.Iterate

namespace H127Guide

/-- An event of the game: player `k` wins `n` points, or loses all points. -/
inductive Event where
  | win (k n : Nat)
  | lose (k : Nat)

/-- The player of an event. -/
def player : Event → Nat
  | .win k _ => k
  | .lose k => k

/-- The new score of the player, if the old one is `x`. -/
def score : Event → Nat → Nat
  | .win _ n, x => x + n
  | .lose _, _ => 0

/-- The scores after an event. `s k` is the score of player `k`. -/
def play (t : Event) (s : Nat → Nat) : Nat → Nat :=
  match t with
  | .win k n => Function.update s k (s k + n)
  | .lose k => Function.update s k 0

/-- The scores after an event that may be missing. -/
def after : Option Event → (Nat → Nat) → Nat → Nat
  | none, s => s
  | some t, s => play t s

/-- A referee: the scores, a player to look up next, and a note `(k, v, w)` about two players. -/
structure Referee where
  s : Nat → Nat
  todo : Option Nat
  note : Option (Nat × Nat × Nat)

/-- An honest referee: in the note `(k, v, w)`, player `k` has `v` points and player `k + 1` has `w`. -/
def Honest (d : Referee) : Prop :=
  ∀ k v w, d.note = some (k, v, w) → v = d.s k ∧ w = d.s (k + 1)

/-! # Part R · Reference entries -/

/-! ## Reading an updated function -/

/-! ### R1. `obtain _ | ⟨a, b⟩ := o` · goal → one goal for `none`, one for `some (a, b)` -/
example (P : Option (Nat × Nat) → Prop) (g₁ : P none) (g₂ : ∀ a b, P (some (a, b)))
    (o : Option (Nat × Nat)) : P o := by
  obtain _ | ⟨a, b⟩ := o
  exact g₁
  exact g₂ a b

/-! ### R2. `unfold f` · goal: the name `f` → its body, here a `match` -/
example (t : Event) (P : Nat → Prop) (g : P (match t with | .win k _ => k | .lose k => k)) :
    P (player t) := by
  unfold player
  exact g

/-! ### R3. `by_cases h : A` · goal → two goals, one with `h : A` and one with `h : ¬A` -/
example (A G : Prop) (g₁ : A → G) (g₂ : ¬A → G) : G := by
  by_cases h : A
  exact g₁ h
  exact g₂ h

/-! ### R4. `simp [h]` · goal: `h` decides an `if`; `h : ¬A` works too -/
example (k x y : Nat) (P : Nat → Prop) (h : k = 0) (g : P x) : P (if k = 0 then x else y) := by
  simp [h]
  exact g
example (k r x y : Nat) (P : Nat → Prop) (h : ¬k = 0) (hr : ¬k = r) (g : P y) :
    P (if k ≠ 0 ∧ k = r then x else y) := by
  simp [h, hr]
  exact g

/-! ### R5. `subst h` · context and goal: a variable is replaced everywhere; `h` disappears
With `h : e = r` the variable `r` is replaced by `e`, and with `h : r = e` too. -/
example (f : Nat → Nat) (j r : Nat) (P : Nat → Prop) (h : f j = r) (g : P (f j)) : P r := by
  subst h
  exact g
example (f : Nat → Nat) (j r : Nat) (P : Nat → Prop) (h : r = f j) (g : P (f j)) : P r := by
  subst h
  exact g

/-! ### R6. `Function.update_self` · goal: read an update where it was written -/
example {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) (P : β → Prop) (g : P v) :
    P (Function.update f a v a) := by
  rw [Function.update_self]
  exact g

/-! ### R7. `Function.update_of_ne` · goal: read an update somewhere else
The lemma wants (read) ≠ (written). `Ne.symm h` turns `h : ¬a = r` around. -/
example {α β : Type} [DecidableEq α] (f : α → β) (a r : α) (v : β) (P : β → Prop) (h : ¬a = r)
    (g : P (f r)) : P (Function.update f a v r) := by
  rw [Function.update_of_ne (Ne.symm h)]
  exact g

/-! ## An invariant with an `∀` and a latch -/

/-! ### R8. `obtain ⟨s, _ | k, o⟩ := d` · goal → one goal per value of the `Option` field
`⟨s, …, o⟩` names the fields; `_ | k` splits one of them into `none` and `some k`. -/
example (P : Referee → Prop) (g₁ : ∀ s o, P ⟨s, none, o⟩) (g₂ : ∀ s k o, P ⟨s, some k, o⟩)
    (d : Referee) : P d := by
  obtain ⟨s, _ | k, o⟩ := d
  exact g₁ s o
  exact g₂ s k o

/-! ### R9. `intro k v w h` · goal `∀ k v w, A → B` → context gains `k v w` and `h : A`
`Honest` is a name for such a statement. `intro` looks through the name; no `unfold` is needed. -/
example (s : Nat → Nat) (g : ∀ k v w, (none : Option (Nat × Nat × Nat)) = some (k, v, w) →
    v = s k ∧ w = s (k + 1)) : Honest ⟨s, none, none⟩ := by
  intro k v w h
  exact g k v w h

/-! ### R10. `contradiction` · closes the goal when a hypothesis is impossible
It computes far enough to see that `none` is not `some _`. -/
example (s : Nat → Nat) (k v w : Nat) (G : Prop)
    (h : (Referee.mk s none none).note = some (k, v, w)) : G := by
  contradiction

/-! ### R11. `cases h` with `h : some (a, b) = some (c, d)` · context: `c` is `a` and `d` is `b` everywhere
The left side may be a term such as `s k`; the right side must be variables. -/
example (s : Nat → Nat) (k j v : Nat) (P : Nat → Nat → Prop) (g : P k (s k))
    (h : some (k, s k) = some (j, v)) : P j v := by
  cases h
  exact g

/-! ### R12. `exact ⟨lem x, lem y⟩` · closes `A ∧ B` with one lemma, used at two values -/
example (f f' : Nat → Nat) (lem : ∀ r, f r = f' r) (x y : Nat) : f x = f' x ∧ f y = f' y := by
  exact ⟨lem x, lem y⟩

/-! ### R13. `cases t <;> rfl` · goal → one goal per kind of event; `rfl` computes each -/
theorem play_eq (t : Event) (s : Nat → Nat) :
    play t s = Function.update s (player t) (score t (s (player t))) := by
  cases t
  · rfl
  · rfl

/-! ### R14. `obtain ⟨hv, hw⟩ := h k v w rfl` · context: use a `∀ …, A → B ∧ C`
The `rfl` proves the premise `A`, here `some (k, v, w) = some (k, v, w)`. -/
example (s : Nat → Nat) (t : Option Nat) (k v w : Nat) (G : Prop)
    (h : Honest ⟨s, t, some (k, v, w)⟩) (g : v = s k → w = s (k + 1) → G) : G := by
  obtain ⟨hv, hw⟩ := h k v w rfl
  exact g hv hw

/-! ### R15. `dsimp only` (or `dsimp only at h`) · computes fields of a written-out state and known `match`es -/
example (s : Nat → Nat) (o : Option Nat) (k v : Nat) (G : Prop)
    (hv : v = (Referee.mk s o none).s k) (g : v = s k → G) : G := by
  dsimp only at hv
  exact g hv
example (k x : Nat) (P : Nat → Prop) (g : P (x + k)) :
    P (match some k with | none => x | some k => x + k) := by
  dsimp only
  exact g

/-! ## Refinement -/

/-! ### R16. `simp only [f, lem]` · goal: evaluate the definition `f` and rewrite with `lem`, nothing else -/
example (t : Event) (s : Nat → Nat) (P : (Nat → Nat) → Prop)
    (g : P (Function.update s (player t) (score t (s (player t))))) : P (after (some t) s) := by
  simp only [after, play_eq]
  exact g

/-! ### R17. `cases l[i]?` · goal → one goal for `none`, one for `some _`, in place of the expression
Any expression works, for example a field `d.todo`. `cases l[i]? with | none => … | some x => …` names
the element. In the exercise, write the tactics of each branch directly after its `=>`, in place of `?_`. -/
example (l : List Nat) (i : Nat) (P : Option Nat → Prop) (g₁ : P none) (g₂ : ∀ x, P (some x)) :
    P l[i]? := by
  cases l[i]? with | none => ?_ | some x => ?_
  exact g₁
  exact g₂ x

/-! ### R18. `rw [lem x h]`, `rw [← lem x h]` · goal: left side of the lemma's equation → right side, or back
Give the lemma its arguments, premises included. -/
example {σ : Type} (f f' : σ → Nat) (Q : σ → Prop) (lem : ∀ x, Q x → f x = f' x) (x : σ) (h : Q x)
    (P : Nat → Prop) (g : P (f' x)) : P (f x) := by
  rw [lem x h]
  exact g
example {σ : Type} (f f' : σ → Nat) (Q : σ → Prop) (lem : ∀ x, Q x → f x = f' x) (x : σ) (h : Q x)
    (P : Nat → Prop) (g : P (f x)) : P (f' x) := by
  rw [← lem x h]
  exact g

/-! ### R19. `induction n generalizing x with` · goal → two goals; `ih` holds for every `x` with `Q x`
Without `generalizing x`, `ih` is about the one state `x`, not about the state after the first step.
As in R17, write each case's tactics in place of `?_`. -/
example {σ : Type} (Q : σ → Prop) (P : Nat → σ → Prop) (g₀ : ∀ x, Q x → P 0 x)
    (g₁ : ∀ n, (∀ x, Q x → P n x) → ∀ x, Q x → P (n + 1) x) (n : Nat) (x : σ) (h : Q x) : P n x := by
  induction n generalizing x with | zero => ?_ | succ n ih => ?_
  · exact g₀ x h
  · exact g₁ n ih x h

/-! ### R20. `Function.iterate_succ_apply` · goal: `f^[n + 1] x` → `f^[n] (f x)`, the first step is done -/
example {σ : Type} (f : σ → σ) (n : Nat) (x : σ) (P : σ → Prop) (g : P (f^[n] (f x))) :
    P (f^[n + 1] x) := by
  rw [Function.iterate_succ_apply]
  exact g

/-! ## A counterexample -/

/-! ### R21. `refine ⟨a, b, fun h => ?_⟩` · goal `∃ x y, f x y ≠ f' x y` → `False`, with `h : f a b = f' a b`
`u ≠ v` means `u = v → False`, so its proof is a function that takes `h`. -/
example {σ : Type} (f f' : Nat → Nat → σ) (a b : Nat) (g : f a b = f' a b → False) :
    ∃ x y, f x y ≠ f' x y := by
  refine ⟨a, b, fun h => ?_⟩
  exact g h

/-! ### R22. `have h2 := congrArg (fun d => d.s 2) h` · context: from equal states to equal scores of player 2 -/
example (d d' : Referee) (G : Prop) (h : d = d') (g : d.s 2 = d'.s 2 → G) : G := by
  have h2 := congrArg (fun d => d.s 2) h
  exact g h2

/-! ### R23. `exact absurd h (by decide)` · closes the goal: `decide` evaluates `h` and finds it false -/
example (G : Prop) (h : score (.win 3 4) 1 = 0) : G := by
  exact absurd h (by decide)

/-! # Part W · Worked combinations -/

/-! ### W1. Writing the same value twice (R3, R5, R6, R7) -/
example (s : Nat → Nat) (k v r : Nat) :
    Function.update (Function.update s k v) k v r = Function.update s k v r := by
  by_cases hr : k = r
  · subst hr
    simp
  simp [Function.update_of_ne (Ne.symm hr)]

/-! ### W2. An invariant re-established by a step (R8, R9, R10, R11)
`look` writes a new note about the player in `todo`. After `cases h` the goal says `s k = s k` twice, up to
computation, and `rfl` proves it. -/
def look (d : Referee) : Referee where
  s := d.s
  todo := none
  note := match d.todo with
    | none => none
    | some k => some (k, d.s k, d.s (k + 1))

example (d : Referee) : Honest (look d) := by
  obtain ⟨s, _ | k, o⟩ := d
  · intro j v w h
    contradiction
  intro j v w h
  cases h
  exact ⟨rfl, rfl⟩

/-! ### W3. Two functions that look up the same thing (R2, R17, R16)
After the case split `simp only` evaluates both sides and uses `play_eq`. -/
def stage (l : List Event) (i : Nat) (s : Nat → Nat) : Nat → Nat :=
  match l[i]? with
  | none => s
  | some t => Function.update s (player t) (score t (s (player t)))

example (l : List Event) (i : Nat) (s : Nat → Nat) : after l[i]? s = stage l i s := by
  unfold stage
  cases l[i]? with | none => ?_ | some t => ?_
  · rfl
  simp only [after, play_eq]

/-- A walker: the position and the length of a step. -/
structure Walker where
  pos : Nat
  len : Nat

/-- One step. -/
def walk (q : Walker) : Walker := ⟨q.pos + q.len, q.len⟩

/-! ### W4. `n` steps of one machine are `n` steps of another (R19, R20, R18)
The fact `walk_pos` about one step needs `q.len = 2`, and so does `ih`. The next state `walk q` satisfies it
again: `h` proves that too, because `(walk q).len` computes to `q.len`. -/
theorem walk_pos (q : Walker) (h : q.len = 2) : (walk q).pos = q.pos + 2 := by
  unfold walk
  rw [h]

example (n : Nat) (q : Walker) (h : q.len = 2) : (walk^[n] q).pos = (fun x => x + 2)^[n] q.pos := by
  induction n generalizing q with | zero => ?_ | succ n ih => ?_
  · rfl
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  rw [ih (walk q) h]
  rw [walk_pos q h]

/-! ### W5. Two machines that differ, by example (R21, R22, R23)
`play` and `slip` agree on a lost game. They differ when a player wins a second time: `slip` forgets the old
score. The states are functions, so compare one score. -/
def slip (t : Event) (s : Nat → Nat) : Nat → Nat := Function.update s (player t) (score t 0)

example : ∃ t n, (slip t)^[n] (fun _ => 0) ≠ (play t)^[n] (fun _ => 0) := by
  refine ⟨.win 1 3, 2, fun h => ?_⟩
  have h2 := congrArg (fun s => s 1) h
  exact absurd h2 (by decide)

end H127Guide
