/- Guide for M251 (Implicit flows and the pc label).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P`, `Q` and `G` stand for "the rest of your goal": the step changes only the part shown. A
hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
The entries work on toy objects (tags `Tag` with `Tag.both` and `Tag.leq`, stores
`Store := Nat → Nat` with `agree` and `set`, and toy commands `Cmd` with `Cmd.exec` and
`Cmd.avoids`), NOT on the exercise's `Lbl`, `Mem`, `lowEq`, `upd`, `Com` and `pcOk`; every tactic
behaves the same way on both.
Part W: worked combinations on the toy objects.
Assumed: Lean basics (E001–E033), E148 and M250. Core Lean only.
-/

namespace M251Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- Two tags: `pub` (anyone may read) and `sec` (secret). -/
inductive Tag where
  | pub | sec
  deriving DecidableEq

/-- `a.both b` tags data built from `a`-data and `b`-data: `pub` only when both are. -/
def Tag.both : Tag → Tag → Tag
  | .pub, b => b
  | .sec, _ => .sec

/-- `a.leq b`: `a`-data may go where `b`-data goes. Only `sec` into `pub` is refused. -/
def Tag.leq : Tag → Tag → Bool
  | .sec, .pub => false
  | _, _ => true

theorem Tag.leq_pub (a : Tag) : a.leq .pub = true ↔ a = .pub := by
  cases a <;> simp [Tag.leq]

/-- A store gives every cell `i : Nat` a value. -/
abbrev Store := Nat → Nat

/-- `σ` and `τ` agree on every cell that `vis` tags `pub`. -/
def agree (vis : Nat → Tag) (σ τ : Store) : Prop :=
  ∀ i, vis i = .pub → σ i = τ i

/-- `σ` with cell `j` overwritten by `v`. -/
def set (σ : Store) (j : Nat) (v : Nat) : Store := fun i => if i = j then v else σ i

/-- Cell 7 is secret, every other cell is public. -/
def vis₀ : Nat → Tag := fun i => if i = 7 then .sec else .pub

/-- Toy commands: do nothing, write a constant, one after the other, branch on a cell. -/
inductive Cmd where
  | nop
  | put (j v : Nat)
  | both (c d : Cmd)
  | pick (i : Nat) (c d : Cmd)

/-- `pick i c d` runs `d` when cell `i` holds `0`, else `c`. -/
def Cmd.exec : Cmd → Store → Store
  | .nop, σ => σ
  | .put j v, σ => set σ j v
  | .both c d, σ => d.exec (c.exec σ)
  | .pick i c d, σ => if σ i = 0 then d.exec σ else c.exec σ

/-- `c.avoids k`: no `put` in `c` writes cell `k`. -/
def Cmd.avoids (k : Nat) : Cmd → Bool
  | .nop => true
  | .put j _ => j != k
  | .both c d => c.avoids k && d.avoids k
  | .pick _ c d => c.avoids k && d.avoids k

/-! # Part R · Reference entries -/

/-! ## A counterexample -/

/-! ### R1. `intro h` on `¬ P` · goal `¬ P` → `False`, context gains `h : P`
`¬ P` is `P → False`, so `intro` works on it like on any implication. -/
example (P : Prop) (k : P → False) : ¬ P := by
  intro h
  exact k h

/-! ### R2. `intro σ τ hs i hi` · context gains the names; goal: one cell
`intro` opens the `∀`s and `→`s, and looks through definitions such as `agree` that unfold to
more of them: here the last two names come from `agree`. -/
example (vis : Nat → Tag) (P : Store → Store → Nat → Prop)
    (k : ∀ σ τ i, agree vis σ τ → vis i = .pub → P σ τ i) :
    ∀ σ τ : Store, agree vis σ τ → ∀ i, vis i = .pub → P σ τ i := by
  intro σ τ hs i hi
  exact k σ τ i hs hi

/-! ### R3. `by_cases h : i = j` · goal list: the same goal twice, with `h : i = j` (`case pos`)
and with `h : ¬i = j` (`case neg`) -/
example (i j : Nat) (G : Prop) (hp : i = j → G) (hn : ¬i = j → G) : G := by
  by_cases h : i = j
  exact hp h
  exact hn h

/-! ### R4. `rw [h] at hi` · context: with `h : i = j`, `i` → `j` inside `hi` -/
example (vis : Nat → Tag) (i j : Nat) (h : i = j) (hi : vis i = .pub) (Q : Prop)
    (k : vis j = .pub → Q) : Q := by
  rw [h] at hi
  exact k hi

/-! ### R5. `cases h` on an impossible equation · closes the goal
When both sides of `h` compute to DIFFERENT constructors (`vis₀ 7` computes to `Tag.sec`), there
is no case to consider. It works the same on `h : Tag.sec = Tag.pub` directly. -/
example (G : Prop) (h : vis₀ 7 = .pub) : G := by
  cases h

/-! ### R6. `simp only [set, if_pos h]` · goal: `set σ j v i` with `h : i = j` → `v`
`simp only [set]` unfolds to `if i = j then v else σ i`; `if_pos h` picks the `then` branch. With
no definition, `if_pos h` picks the branch of every `if` whose condition is `h`'s. -/
example (σ : Store) (i j v : Nat) (h : i = j) (P : Nat → Prop) (k : P v) : P (set σ j v i) := by
  simp only [set, if_pos h]
  exact k

-- When `set` is hidden inside a command (`(Cmd.put j v).exec σ i`), name BOTH definitions:
-- `Cmd.exec` exposes `set`, then `set` exposes the `if`. `simp only [set, if_pos h]` alone makes
-- no progress there.
example (σ : Store) (i j v : Nat) (h : i = j) (P : Nat → Prop) (k : P v) :
    P ((Cmd.put j v).exec σ i) := by
  simp only [Cmd.exec, set, if_pos h]
  exact k

/-! ### R7. `simp only [set, if_neg h]` · goal: `set σ j v i` with `h : ¬i = j` → `σ i` -/
example (σ : Store) (i j v : Nat) (h : ¬i = j) (P : Nat → Prop) (k : P (σ i)) :
    P (set σ j v i) := by
  simp only [set, if_neg h]
  exact k

-- The same inside a command: `Cmd.exec` and `set` together.
example (σ : Store) (i j v : Nat) (h : ¬i = j) (P : Nat → Prop) (k : P (σ i)) :
    P ((Cmd.put j v).exec σ i) := by
  simp only [Cmd.exec, set, if_neg h]
  exact k

/-! ### R8. `have hq := h a b hab` · context gains `hq`: `h` fed arguments
The arguments go in order. A premise that holds by computation (`vis₀ 0 = Tag.pub`) is
proved by `rfl`. A proved theorem is fed its arguments the same way. -/
example (Q : Store → Nat → Prop) (h : ∀ (σ : Store) (i : Nat), vis₀ i = .pub → Q σ i)
    (σ : Store) : Q σ 0 := by
  have hq := h σ 0 rfl
  exact hq

/-! ### R9. `simp [f, g] at h` · closes the goal when `h` computes to `False`
On concrete stores, `simp` runs the definitions, decides the tests (`3 = 3`), and turns
`5 = 0` into `False`. A hypothesis `False` closes any goal. -/
example (G : Prop) (h : (Cmd.put 3 5).exec (fun _ => 0) 3 = 0) : G := by
  simp [Cmd.exec, set] at h

/-! ## Induction on commands -/

/-! ### R10. `induction c generalizing σ with` · goal list, one per constructor
Every IH is quantified over `σ` again (`∀ (σ : Store), …`), so it can be used at another store,
such as `c.exec σ`. A hypothesis that mentions `c` (here `h`) becomes a premise of every IH.
Without `generalizing σ`, the IHs speak about the one store `σ`. -/
example (k : Nat) (Q : Store → Cmd → Prop) (hQ : ∀ σ c, Q σ c) (c : Cmd) (σ : Store)
    (h : c.avoids k = true) : Q σ c := by
  induction c generalizing σ with
  | nop => ?_
  | put j v => ?_
  | both c d ihc ihd => ?_
  | pick i c d ihc ihd => ?_
  all_goals exact hQ _ _

/-! ### R11. `simp only [Cmd.avoids, Bool.and_eq_true] at h` · context: `(a && b) = true` → `∧`
`simp only [Cmd.avoids]` computes the checker on the constructor; `Bool.and_eq_true` is
`(a && b) = true ↔ a = true ∧ b = true`. -/
example (c d : Cmd) (k : Nat) (h : (c.both d).avoids k = true) (Q : Prop)
    (k' : c.avoids k = true ∧ d.avoids k = true → Q) : Q := by
  simp only [Cmd.avoids, Bool.and_eq_true] at h
  exact k' h

/-! ### R12. `obtain ⟨h₁, h₂⟩ := h` · context: `h : A ∧ B` → `h₁ : A`, `h₂ : B` -/
example (A B Q : Prop) (h : A ∧ B) (k : A → B → Q) : Q := by
  obtain ⟨h₁, h₂⟩ := h
  exact k h₁ h₂

/-! ## Chaining equations -/

/-! ### R13. `exact h₁.trans h₂` · closes `a = c` from `h₁ : a = b` and `h₂ : b = c` -/
example (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a = c := by
  exact h₁.trans h₂

/-! ## Taking a checker apart -/

/-! ### R14. `simp only [Tag.both, hj, Tag.leq_pub] at h` · context: one call computes `both`,
rewrites with the hypothesis `hj : vis j = Tag.pub`, then applies the `↔` lemma
With `Tag.sec` in place of `Tag.pub` on the left, `h` would become `Tag.sec = Tag.pub` (R5). -/
example (vis : Nat → Tag) (j : Nat) (a : Tag) (hj : vis j = .pub)
    (h : (Tag.pub.both a).leq (vis j) = true) (Q : Prop) (k : a = .pub → Q) : Q := by
  simp only [Tag.both, hj, Tag.leq_pub] at h
  exact k h

/-! ### R15. `exact hs i hi` · closes the goal with a hypothesis fed its arguments
`hs : agree vis σ τ` unfolds to `∀ i, vis i = Tag.pub → σ i = τ i`. An IH whose premise comes
first is fed the same way: premise, then the rest (`ih h₁ σ τ hs`). -/
example (vis : Nat → Tag) (σ τ : Store) (i : Nat) (hs : agree vis σ τ) (hi : vis i = .pub) :
    σ i = τ i := by
  exact hs i hi

/-! ### R16. `cases hb : t with | pub => … | sec => …` · goal list, one per value of `t`,
each with the equation `hb : t = …` in the context -/
example (vis : Nat → Tag) (i : Nat) (G : Prop) (hp : vis i = .pub → G) (hs : vis i = .sec → G) :
    G := by
  cases hb : vis i with
  | pub => ?_
  | sec => ?_
  exact hp hb
  exact hs hb

/-! ### R17. `simp only [Cmd.exec, hg]` · goal: unfold, then rewrite with `hg : σ i = τ i`
Both `if`s then test the same condition `τ i = 0`. -/
example (vis : Nat → Tag) (σ τ : Store) (i : Nat) (c d : Cmd) (hg : σ i = τ i)
    (k : agree vis (if τ i = 0 then d.exec σ else c.exec σ) (if τ i = 0 then d.exec τ else c.exec τ)) :
    agree vis ((Cmd.pick i c d).exec σ) ((Cmd.pick i c d).exec τ) := by
  simp only [Cmd.exec, hg]
  exact k

/-! ### R18. `simp only [Tag.both, hb] at h ⊢` · context and goal at once
`⊢` stands for the goal. Here both sides compute to the same thing, so `exact h` finishes. -/
example (a : Tag) (hb : a = .sec) (Q : Tag → Prop) (h : Q (Tag.pub.both a)) :
    Q (Tag.sec.both a) := by
  simp only [Tag.both, hb] at h ⊢
  exact h

/-! ## Symmetry -/

/-! ### R19. `h.symm` · turns `h : a = b` into `b = a`
On an `agree` hypothesis, feed it first: `(hs i hi).symm`, since `hs` itself is a `∀`. -/
example (a b : Nat) (h : a = b) : b = a := by
  exact h.symm

/-! # Part W · Worked combinations on the toy objects (not the exercise's) -/

/-! ### W1. A counterexample: R1, R8, R9 -/
example : ¬ ∀ σ : Store, (Cmd.put 3 5).exec σ 3 = σ 3 := by
  intro h
  have h0 := h (fun _ => 0)
  simp [Cmd.exec, set] at h0

/-! ### W2. A `both` step with its two IHs given: R11, R12, R13 -/
example (k : Nat) (c d : Cmd) (σ : Store)
    (ihc : ∀ σ : Store, c.avoids k = true → c.exec σ k = σ k)
    (ihd : ∀ σ : Store, d.avoids k = true → d.exec σ k = σ k)
    (h : (c.both d).avoids k = true) : (c.both d).exec σ k = σ k := by
  simp only [Cmd.avoids, Bool.and_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  exact (ihd (c.exec σ) h₂).trans (ihc σ h₁)

/-! ### W3. A `pick` on a cell both stores agree on: R17, R3, R6/R7, R15 -/
example (vis : Nat → Tag) (σ τ : Store) (i : Nat) (c d : Cmd) (hg : σ i = τ i)
    (hc : ∀ σ τ, agree vis σ τ → agree vis (c.exec σ) (c.exec τ))
    (hd : ∀ σ τ, agree vis σ τ → agree vis (d.exec σ) (d.exec τ)) (hs : agree vis σ τ) :
    agree vis ((Cmd.pick i c d).exec σ) ((Cmd.pick i c d).exec τ) := by
  simp only [Cmd.exec, hg]
  by_cases h : τ i = 0
  · simp only [if_pos h]
    exact hd σ τ hs
  · simp only [if_neg h]
    exact hc σ τ hs

/-! ### W4. Four stores, three `agree`s: R2, R19, R13 -/
example (vis : Nat → Tag) (σ σ' τ τ' : Store) (h₁ : agree vis σ σ') (hs : agree vis σ τ)
    (h₂ : agree vis τ τ') : agree vis σ' τ' := by
  intro i hi
  exact ((h₁ i hi).symm.trans (hs i hi)).trans (h₂ i hi)

end M251Guide
