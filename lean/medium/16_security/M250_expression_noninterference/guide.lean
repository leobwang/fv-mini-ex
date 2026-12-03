/- Guide for M250 (Noninterference for expressions and assignment).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries work on toy objects (tags `Tag` with `Tag.both`, stores `Store := Nat → Nat` with
`agree` and `set`, and terms `Tm` with `Tm.val` and `Tm.tag`), NOT on the exercise's `Lbl`, `Mem`,
`lowEq`, `upd` and `Expr`; every tactic behaves the same way on both.
Part W: worked combinations on the toy objects.
Assumed: Lean basics (E001–E033) and E148 (`intro` through a definition, `h x hx`). Core Lean only.
-/

namespace M250Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- Two tags: `pub` (anyone may read) and `sec` (secret). -/
inductive Tag where
  | pub | sec
  deriving DecidableEq

/-- `a.both b` tags data built from `a`-data and `b`-data: `pub` only when both are. -/
def Tag.both : Tag → Tag → Tag
  | .pub, b => b
  | .sec, _ => .sec

theorem Tag.both_eq_pub (a b : Tag) : a.both b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> simp [Tag.both]

/-- A store gives every cell `i : Nat` a value. -/
abbrev Store := Nat → Nat

/-- `σ` and `τ` agree on every cell that `vis` tags `pub`. -/
def agree (vis : Nat → Tag) (σ τ : Store) : Prop :=
  ∀ i, vis i = .pub → σ i = τ i

/-- `σ` with cell `j` overwritten by `v`. -/
def set (σ : Store) (j : Nat) (v : Nat) : Store := fun i => if i = j then v else σ i

/-- Terms: numerals, reading cell `i`, maximum, truncated subtraction. -/
inductive Tm where
  | num (n : Nat)
  | rd (i : Nat)
  | max (a b : Tm)
  | sub (a b : Tm)

def Tm.val : Tm → Store → Nat
  | .num n, _ => n
  | .rd i, σ => σ i
  | .max a b, σ => Nat.max (a.val σ) (b.val σ)
  | .sub a b, σ => a.val σ - b.val σ

def Tm.tag : Tm → (Nat → Tag) → Tag
  | .num _, _ => .pub
  | .rd i, vis => vis i
  | .max a b, vis => (a.tag vis).both (b.tag vis)
  | .sub a b, vis => (a.tag vis).both (b.tag vis)

/-! # Part R · Reference entries -/

/-! ## Taking a hypothesis apart -/

/-! ### R1. `simp only [f] at h` · context: `f` on a constructor inside `h` → that arm
The goal is untouched. Without `at h`, `simp only [f]` does the same to the goal. -/
example (vis : Nat → Tag) (a b : Tm) (h : (a.max b).tag vis = .pub) (Q : Prop)
    (k : (a.tag vis).both (b.tag vis) = .pub → Q) : Q := by
  simp only [Tm.tag] at h
  exact k h

/-! ### R2. `rw [Tag.both_eq_pub] at h` · context: an `↔` lemma rewrites a hypothesis
The left side of the `↔` is replaced by the right side inside `h`. -/
example (a b : Tag) (h : a.both b = .pub) (Q : Prop) (k : a = .pub ∧ b = .pub → Q) : Q := by
  rw [Tag.both_eq_pub] at h
  exact k h

/-! ### R3. `obtain ⟨ha, hb⟩ := h` · context: `h : A ∧ B` → two hypotheses `ha : A`, `hb : B` -/
example (A B Q : Prop) (h : A ∧ B) (k : A → B → Q) : Q := by
  obtain ⟨ha, hb⟩ := h
  exact k ha hb

/-! ## Induction on terms -/

/-! ### R4. `induction e with` when a hypothesis `h` mentions `e` · goal list, one per constructor
`induction` moves `h` into each goal, so every IH gets `h`'s statement as a PREMISE:
`iha : a.tag vis = Tag.pub → Q a`. Constructors with the same shape can share one alternative,
`| max a b iha ihb | sub a b iha ihb => …`; the IHs must have the same names in both. -/
example (vis : Nat → Tag) (Q : Tm → Prop) (hQ : ∀ t, Q t) (e : Tm) (h : e.tag vis = .pub) :
    Q e := by
  induction e with
  | num n => ?_
  | rd i => ?_
  | max a b iha ihb | sub a b iha ihb => ?_
  all_goals exact hQ _

/-! ## Closing with hypotheses -/

/-! ### R5. `exact hs i hi` · closes the goal: an `agree` hypothesis fed a cell and its tag
`agree vis σ τ` unfolds to `∀ i, vis i = Tag.pub → σ i = τ i`, so `hs i hi : σ i = τ i`. `exact`
also computes: `(Tm.rd i).val σ` IS `σ i` and `(Tm.rd i).tag vis` IS `vis i`. A proved theorem is
applied the same way: name, then its arguments in order. -/
example (vis : Nat → Tag) (σ τ : Store) (i : Nat) (hs : agree vis σ τ)
    (hi : (Tm.rd i).tag vis = .pub) : (Tm.rd i).val σ = (Tm.rd i).val τ := by
  exact hs i hi

/-! ### R6. `simp only [iha ha, ihb hb]` · goal: rewrite with IHs that have a premise
`iha : p → x₁ = x₂` is not an equation; `iha ha : x₁ = x₂` is, once `ha : p` supplies the premise.
After both rewrites the two sides are the same and `simp only` closes the goal. -/
example (F : Nat → Nat → Nat) (x₁ x₂ y₁ y₂ : Nat) (p q : Prop) (iha : p → x₁ = x₂)
    (ihb : q → y₁ = y₂) (ha : p) (hb : q) : F x₁ y₁ = F x₂ y₂ := by
  simp only [iha ha, ihb hb]

/-! ## Updated stores -/

/-! ### R7. `intro i hi` on `agree vis σ τ` · context gains `i` and `hi`; goal: one cell
`intro` looks through the name `agree` to its `∀ i, vis i = Tag.pub → …`. -/
example (vis : Nat → Tag) (σ τ : Store) (h : ∀ i, vis i = .pub → σ i = τ i) :
    agree vis σ τ := by
  intro i hi
  exact h i hi

/-! ### R8. `by_cases h : i = j` · goal list: the same goal twice, with `h : i = j` (`case pos`)
and with `h : ¬i = j` (`case neg`) -/
example (i j : Nat) (G : Prop) (hp : i = j → G) (hn : ¬i = j → G) : G := by
  by_cases h : i = j
  exact hp h
  exact hn h

/-! ### R9. `simp only [set, if_pos h]` · goal: `set σ j v i` with `h : i = j` → `v`
`simp only [set]` unfolds to `if i = j then v else σ i`; `if_pos h` picks the `then` branch. -/
example (σ : Store) (i j v : Nat) (h : i = j) (P : Nat → Prop) (k : P v) : P (set σ j v i) := by
  simp only [set, if_pos h]
  exact k

/-! ### R10. `simp only [set, if_neg h]` · goal: `set σ j v i` with `h : ¬i = j` → `σ i` -/
example (σ : Store) (i j v : Nat) (h : ¬i = j) (P : Nat → Prop) (k : P (σ i)) :
    P (set σ j v i) := by
  simp only [set, if_neg h]
  exact k

/-! ### R11. `rw [h] at hi` · context: with `h : i = j`, `i` → `j` inside `hi` -/
example (vis : Nat → Tag) (i j : Nat) (h : i = j) (hi : vis i = .pub) (Q : Prop)
    (k : vis j = .pub → Q) : Q := by
  rw [h] at hi
  exact k hi

/-! # Part W · Worked combinations on the toy objects (not the exercise's) -/

/-! ### W1. One `sub` node, its two IHs given: R1 → R2 → R3, compute `val`, R6 -/
example (vis : Nat → Tag) (σ τ : Store) (a b : Tm)
    (iha : a.tag vis = .pub → a.val σ = a.val τ) (ihb : b.tag vis = .pub → b.val σ = b.val τ)
    (h : (a.sub b).tag vis = .pub) : (a.sub b).val σ = (a.sub b).val τ := by
  simp only [Tm.tag] at h
  rw [Tag.both_eq_pub] at h
  obtain ⟨ha, hb⟩ := h
  simp only [Tm.val]
  simp only [iha ha, ihb hb]

/-! ### W2. Writing the SAME value into a cell keeps agreement: R7, R8, then R9 or R10, R5 -/
example (vis : Nat → Tag) (σ τ : Store) (j v : Nat) (hs : agree vis σ τ) :
    agree vis (set σ j v) (set τ j v) := by
  intro i hi
  by_cases h : i = j
  · simp only [set, if_pos h]
  · simp only [set, if_neg h]
    exact hs i hi

end M250Guide
