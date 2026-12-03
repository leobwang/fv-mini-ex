/- Guide for H149 (Volpano noninterference).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P`, `Q` and `G` stand for "the rest of your goal": the step changes only the part shown. A
hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
The entries work on toy objects (tags `Tag` with `Tag.both`, stores `Store := Nat → Nat` with
`agree` and `set`, toy commands `Cmd` with a loop `rep`, the toy run relation `Runs` and the toy
checking relation `Quiet`), NOT on the exercise's `Lbl`, `Mem`, `lowEq`, `upd`, `Com`, `BigStep`
and `WT`; every tactic behaves the same way on both.
Part W: worked combinations on the toy objects.
Assumed: Lean basics (E001–E033), E148, M250 and M251. Core Lean only.
-/

namespace H149Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- Two tags: `pub` (anyone may read) and `sec` (secret). -/
inductive Tag where
  | pub | sec
  deriving DecidableEq

/-- `a.both b` tags data built from `a`-data and `b`-data: `pub` only when both are. -/
def Tag.both : Tag → Tag → Tag
  | .pub, b => b
  | .sec, _ => .sec

/-- A store gives every cell `i : Nat` a value. -/
abbrev Store := Nat → Nat

/-- `σ` and `τ` agree on every cell that `vis` tags `pub`. -/
def agree (vis : Nat → Tag) (σ τ : Store) : Prop :=
  ∀ i, vis i = .pub → σ i = τ i

/-- `σ` with cell `j` overwritten by `v`. -/
def set (σ : Store) (j : Nat) (v : Nat) : Store := fun i => if i = j then v else σ i

/-- Toy commands: do nothing, write a constant, one after the other, and `rep i c`, which runs
`c` again and again while cell `i` is nonzero. -/
inductive Cmd where
  | nop
  | put (j v : Nat)
  | both (c d : Cmd)
  | rep (i : Nat) (c : Cmd)

/-- `Runs c σ τ`: `c`, started in `σ`, stops in `τ`. One rule per way a command can run; `rep`
has two, one for a zero cell (stop) and one for a nonzero cell (go once more). -/
inductive Runs : Cmd → Store → Store → Prop where
  | nop (σ : Store) : Runs .nop σ σ
  | put (j v : Nat) (σ : Store) : Runs (.put j v) σ (set σ j v)
  | both (c d : Cmd) (σ σ' τ : Store) : Runs c σ σ' → Runs d σ' τ → Runs (.both c d) σ τ
  | stop (i : Nat) (c : Cmd) (σ : Store) : σ i = 0 → Runs (.rep i c) σ σ
  | go (i : Nat) (c : Cmd) (σ σ' τ : Store) :
      σ i ≠ 0 → Runs c σ σ' → Runs (.rep i c) σ' τ → Runs (.rep i c) σ τ

/-- `Quiet vis t c`: in a context tagged `t`, `c` writes a `pub` cell only when `t = pub`, and the
body of `rep i c` is checked in the context `t.both (vis i)`. -/
inductive Quiet (vis : Nat → Tag) : Tag → Cmd → Prop where
  | nop (t : Tag) : Quiet vis t .nop
  | put (t : Tag) (j v : Nat) : (vis j = .pub → t = .pub) → Quiet vis t (.put j v)
  | both (t : Tag) (c d : Cmd) : Quiet vis t c → Quiet vis t d → Quiet vis t (.both c d)
  | rep (t : Tag) (i : Nat) (c : Cmd) : Quiet vis (t.both (vis i)) c → Quiet vis t (.rep i c)

/-! # Part R · Reference entries -/

/-! ## Rule induction and inversion -/

/-! ### R1. `induction h with` on a derivation · goal list, one goal per rule
`h : Runs c σ τ` is a derivation: induction runs over the rules that built it. Each rule's
premises that are derivations get an IH. A hypothesis that mentions `c` (here `hq`) is moved into
every goal and becomes a premise of every IH (`ihc : Quiet vis t c → …`). -/
example (vis : Nat → Tag) (t : Tag) (Q : Cmd → Store → Store → Prop) (hQ : ∀ c σ τ, Q c σ τ)
    (c : Cmd) (σ τ : Store) (hq : Quiet vis t c) (h : Runs c σ τ) : Q c σ τ := by
  induction h with
  | nop σ => ?_
  | put j v σ => ?_
  | both c d σ σ' τ hc hd ihc ihd => ?_
  | stop i c σ hi => ?_
  | go i c σ σ' τ hi hc hr ihc ihr => ?_
  all_goals exact hQ _ _ _

/-! ### R2. `cases hq with | rep _ _ _ hc => …` on a checking derivation · context
`hq : Quiet vis t (Cmd.rep i c)` can only come from the rule `rep`, so `cases` gives that rule's
premise `hc`, and `hq` itself is gone. Write `_` for the arguments Lean already knows. -/
example (vis : Nat → Tag) (t : Tag) (i : Nat) (c : Cmd) (hq : Quiet vis t (.rep i c)) (Q : Prop)
    (k : Quiet vis (t.both (vis i)) c → Q) : Q := by
  cases hq with
  | rep _ _ _ hc => ?_
  exact k hc

/-! ### R3. `cases hp hj` on an impossible computed equation · closes the goal
`hp hj : Tag.sec.both a = Tag.pub`, and `Tag.sec.both a` computes to `Tag.sec`: two different
constructors, so there is no case to consider. -/
example (vis : Nat → Tag) (j : Nat) (a : Tag) (hp : vis j = .pub → Tag.sec.both a = .pub)
    (hj : vis j = .pub) (G : Prop) : G := by
  cases hp hj

/-! ## Working with `agree` (as in M251) -/

/-! ### R4. `intro i hi` · goal `agree vis σ τ` → one cell; context gains `i`, `hi`
`intro` looks through `agree`, which unfolds to `∀ i, vis i = Tag.pub → …`. -/
example (vis : Nat → Tag) (σ τ : Store) (k : ∀ i, vis i = .pub → σ i = τ i) : agree vis σ τ := by
  intro i hi
  exact k i hi

/-! ### R5. `by_cases h : i = j` · goal list: the same goal with `h : i = j` and with `h : ¬i = j` -/
example (i j : Nat) (G : Prop) (hp : i = j → G) (hn : ¬i = j → G) : G := by
  by_cases h : i = j
  exact hp h
  exact hn h

/-! ### R6. `rw [h] at hi` · context: with `h : i = j`, `i` → `j` inside `hi` -/
example (vis : Nat → Tag) (i j : Nat) (h : i = j) (hi : vis i = .pub) (Q : Prop)
    (k : vis j = .pub → Q) : Q := by
  rw [h] at hi
  exact k hi

/-! ### R7. `simp only [set, if_neg h]` · goal: `set σ j v i` with `h : ¬i = j` → `σ i`
When both sides then agree, the goal closes. -/
example (σ : Store) (i j v : Nat) (h : ¬i = j) (P : Nat → Prop) (k : P (σ i)) :
    P (set σ j v i) := by
  simp only [set, if_neg h]
  exact k

/-! ### R8. `exact h₁.trans h₂` and `h.symm` · chain equations
`h₁.trans h₂ : a = c` from `h₁ : a = b`, `h₂ : b = c`; `h.symm : b = a` from `h : a = b`. On an
`agree` hypothesis, feed it first: `(hs i hi).symm`. -/
example (a b c : Nat) (h₁ : b = a) (h₂ : b = c) : a = c := by
  exact h₁.symm.trans h₂

/-! ### R9. `have k := ih hq` · context gains `ih` fed its arguments
Arguments go in the order of `ih`'s binders. A proved theorem is fed the same way. -/
example (vis : Nat → Tag) (t : Tag) (c : Cmd) (σ τ : Store) (hq : Quiet vis t c)
    (ih : Quiet vis t c → agree vis σ τ) : agree vis σ τ := by
  have k := ih hq
  exact k

/-! ## Two runs at once -/

/-! ### R10. `induction h generalizing σ₂ τ₂ with` · goal list; every IH is `∀ σ₂ τ₂, …`
The second run `h₂` and `hs` mention `σ₂`, `τ₂`, so they become premises of the IHs, after the
generalized stores: `ihc : ∀ (σ₂ τ₂ : Store), Runs c σ₂ τ₂ → agree vis σ σ₂ → …`. -/
example (vis : Nat → Tag) (Q : Store → Store → Prop) (hQ : ∀ τ τ₂, Q τ τ₂) (c : Cmd)
    (σ τ σ₂ τ₂ : Store) (h : Runs c σ τ) (h₂ : Runs c σ₂ τ₂) (hs : agree vis σ σ₂) : Q τ τ₂ := by
  induction h generalizing σ₂ τ₂ with
  | nop σ => ?_
  | put j v σ => ?_
  | both c d σ σ' τ hc hd ihc ihd => ?_
  | stop i c σ hi => ?_
  | go i c σ σ' τ hi hc hr ihc ihr => ?_
  all_goals exact hQ _ _

/-! ### R11. `cases h₂` when the only rule fixes the result · goal: `τ₂` → `σ₂`
`Runs .nop σ₂ τ₂` holds only by the rule `nop`, whose result is its start, so `τ₂` is replaced by
`σ₂` everywhere. -/
example (σ₂ τ₂ : Store) (P : Store → Prop) (h₂ : Runs .nop σ₂ τ₂) (k : P σ₂) : P τ₂ := by
  cases h₂
  exact k

/-! ### R12. `cases h₂ with | both _ _ _ σ₂' _ h₃ h₄ => …` · context: one rule, its premises named
Name the intermediate store yourself (`σ₂'`); `_` for the ones Lean already knows. -/
example (c d : Cmd) (σ₂ τ₂ : Store) (h₂ : Runs (.both c d) σ₂ τ₂) (Q : Prop)
    (k : ∀ σ₂', Runs c σ₂ σ₂' → Runs d σ₂' τ₂ → Q) : Q := by
  cases h₂ with
  | both _ _ _ σ₂' _ h₃ h₄ => ?_
  exact k σ₂' h₃ h₄

/-! ### R13. `cases h₂ with | stop … | go …` · goal list: one goal per rule that fits
Both `rep` rules conclude `Runs (Cmd.rep i c) …`, so both stay; each brings its own test on the
cell. -/
example (i : Nat) (c : Cmd) (σ₂ τ₂ : Store) (h₂ : Runs (.rep i c) σ₂ τ₂) (G : Prop)
    (k₀ : σ₂ i = 0 → G) (k₁ : σ₂ i ≠ 0 → G) : G := by
  cases h₂ with
  | stop _ _ _ h0 => ?_
  | go _ _ _ σ₂' _ hne h₃ h₄ => ?_
  exact k₀ h0
  exact k₁ hne

/-! ### R14. `simp only [set, if_pos h]` · goal: `set σ j v i` with `h : i = j` → `v` -/
example (σ : Store) (i j v : Nat) (h : i = j) (P : Nat → Prop) (k : P v) : P (set σ j v i) := by
  simp only [set, if_pos h]
  exact k

/-! ## Public or secret test -/

/-! ### R15. `cases hb : vis i with | pub => … | sec => …` · goal list, one per value, each with
the equation `hb` -/
example (vis : Nat → Tag) (i : Nat) (G : Prop) (hp : vis i = .pub → G) (hs : vis i = .sec → G) :
    G := by
  cases hb : vis i with
  | pub => ?_
  | sec => ?_
  exact hp hb
  exact hs hb

/-! ### R16. `simp only [hb, Tag.both] at h₁ h₂` · context: rewrite and compute in two hypotheses -/
example (vis : Nat → Tag) (i : Nat) (c d : Cmd) (hb : vis i = .sec)
    (h₁ : Quiet vis (Tag.pub.both (vis i)) c) (h₂ : Quiet vis (Tag.pub.both (vis i)) d) (Q : Prop)
    (k : Quiet vis .sec c → Quiet vis .sec d → Q) : Q := by
  simp only [hb, Tag.both] at h₁ h₂
  exact k h₁ h₂

/-! ### R17. A rule used as a function: `.go _ _ _ _ _ hi h₁ h₂` · builds a derivation
Each rule is a function from its arguments and premises to its conclusion; `_` lets Lean fill the
arguments from the premises and the expected type. A premise whose label still has to compute
(`Tag.sec.both (vis i)` here) is accepted as it is: Lean computes it to `Tag.sec`. -/
example (i : Nat) (c : Cmd) (σ σ' τ : Store) (hi : σ i ≠ 0) (h₁ : Runs c σ σ')
    (h₂ : Runs (.rep i c) σ' τ) (vis : Nat → Tag) (hc : Quiet vis .sec c) (P : Prop)
    (k : Quiet vis .sec (.rep i c) → Runs (.rep i c) σ τ → P) : P := by
  exact k (.rep _ _ _ hc) (.go _ _ _ _ _ hi h₁ h₂)

/-! ### R18. `rw [hg] at hne`, then `exact absurd h0 hne` · closes the goal
With `hg : σ i = σ₂ i`, `hne : σ i ≠ 0` becomes `σ₂ i ≠ 0`, which contradicts `h0 : σ₂ i = 0`.
`absurd h0 hne` proves any goal from `h0 : A` and `hne : ¬A`. -/
example (σ σ₂ : Store) (i : Nat) (hg : σ i = σ₂ i) (hne : σ i ≠ 0) (h0 : σ₂ i = 0) (G : Prop) :
    G := by
  rw [hg] at hne
  exact absurd h0 hne

/-! # Part W · Worked combinations on the toy objects (not the exercise's) -/

/-! ### W1. A checked `both` run: invert the check, then chain the two IHs (R2, R4, R8) -/
example (vis : Nat → Tag) (c d : Cmd) (σ σ' τ : Store)
    (ih₁ : Quiet vis .sec c → agree vis σ σ') (ih₂ : Quiet vis .sec d → agree vis σ' τ)
    (hq : Quiet vis .sec (.both c d)) : agree vis σ τ := by
  cases hq with
  | both _ _ _ hc hd =>
    intro i hi
    exact (ih₁ hc i hi).trans (ih₂ hd i hi)

/-! ### W2. Two runs of `both`, with the IHs given: invert the second run, feed the IHs (R12, R9) -/
example (vis : Nat → Tag) (c d : Cmd) (σ σ' τ σ₂ τ₂ : Store)
    (ih₁ : ∀ σ₂ τ₂ : Store, Runs c σ₂ τ₂ → agree vis σ σ₂ → agree vis σ' τ₂)
    (ih₂ : ∀ σ₂ τ₂ : Store, Runs d σ₂ τ₂ → agree vis σ' σ₂ → agree vis τ τ₂)
    (h₂ : Runs (.both c d) σ₂ τ₂) (hs : agree vis σ σ₂) : agree vis τ τ₂ := by
  cases h₂ with
  | both _ _ _ σ₂' _ h₃ h₄ => exact ih₂ σ₂' τ₂ h₄ (ih₁ σ₂ σ₂' h₃ hs)

/-! ### W3. Two runs of `rep` on a cell both stores agree on: the mixed case is impossible (R13, R18) -/
example (i : Nat) (c : Cmd) (σ σ₂ τ₂ : Store) (hne : σ i ≠ 0) (hg : σ i = σ₂ i)
    (h₂ : Runs (.rep i c) σ₂ τ₂) (G : Prop) (k : ∀ σ₂', Runs c σ₂ σ₂' → Runs (.rep i c) σ₂' τ₂ → G) :
    G := by
  cases h₂ with
  | stop _ _ _ h0 => rw [hg] at hne; exact absurd h0 hne
  | go _ _ _ σ₂' _ _ h₃ h₄ => exact k σ₂' h₃ h₄

/-! ### W4. Four stores, three `agree`s (R4, R8) -/
example (vis : Nat → Tag) (σ σ' τ τ' : Store) (h₁ : agree vis σ σ') (hs : agree vis σ τ)
    (h₂ : agree vis τ τ') : agree vis σ' τ' := by
  intro i hi
  exact ((h₁ i hi).symm.trans (hs i hi)).trans (h₂ i hi)

end H149Guide
