/- M250 | Noninterference for expressions and assignment | 10-15 min | inductive, structural induction, induction hypothesis with a premise, rw at, obtain, by_cases, if-then-else, information flow
GOAL
  An `Expr` (literal, variable, `+`, `*`, `<`) has value `e.eval s` and label `e.label Γ` (the join of the labels
  of the variables it reads; `Lbl`, `Mem`, `lowEq` as in E148). Prove `expr_ni`: a `low` expression has equal
  values in low-equivalent memories; `assign_ni`: if `Γ x = low → e.label Γ = low`, `x := e` (`upd`) keeps `lowEq`.

BANNED: grind, try?, simp_all

GUIDE
  Entries R1–R11: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M250

-- BEGIN SPEC
inductive Lbl where
  | low | high
  deriving DecidableEq

def Lbl.join : Lbl → Lbl → Lbl
  | .low, b => b
  | .high, _ => .high

theorem join_eq_low (a b : Lbl) : a.join b = .low ↔ a = .low ∧ b = .low := by
  cases a <;> simp [Lbl.join]

abbrev Mem := String → Int

def lowEq (Γ : String → Lbl) (s₁ s₂ : Mem) : Prop :=
  ∀ x, Γ x = .low → s₁ x = s₂ x

def upd (s : Mem) (x : String) (v : Int) : Mem := fun y => if y = x then v else s y

inductive Expr where
  | lit (n : Int)
  | var (x : String)
  | add (a b : Expr)
  | mul (a b : Expr)
  | lt (a b : Expr)

def Expr.eval : Expr → Mem → Int
  | .lit n, _ => n
  | .var x, s => s x
  | .add a b, s => a.eval s + b.eval s
  | .mul a b, s => a.eval s * b.eval s
  | .lt a b, s => if a.eval s < b.eval s then 1 else 0

def Expr.label : Expr → (String → Lbl) → Lbl
  | .lit _, _ => .low
  | .var x, Γ => Γ x
  | .add a b, Γ => (a.label Γ).join (b.label Γ)
  | .mul a b, Γ => (a.label Γ).join (b.label Γ)
  | .lt a b, Γ => (a.label Γ).join (b.label Γ)
-- END SPEC

/- SKELETON · expr_ni
  1. Induct on `e`, one goal per constructor. `he` mentions `e`, so every IH carries
     `he`'s statement as a premise (`iha : a.label Γ = Lbl.low → a.eval s₁ = a.eval s₂`).
     `add`, `mul`, `lt` have the same proof: give them one shared alternative:        R4
  2. lit: both sides compute to `n`:                                                   rfl
  3. var: the goal computes to `s₁ x = s₂ x` and `he` to `Γ x = Lbl.low`:              R5
  4. add / mul / lt:
       compute `label` inside `he`, then split the join:                               R1 → R2
       name the two halves `ha`, `hb`:                                                 R3
       compute `eval` in the goal:                                                     simp only [Expr.eval]
       rewrite with the IHs fed their premises, `iha ha` and `ihb hb`:                  R6
-/
-- BEGIN SPEC
theorem expr_ni (Γ : String → Lbl) (s₁ s₂ : Mem) (e : Expr) (he : e.label Γ = .low)
    (hs : lowEq Γ s₁ s₂) : e.eval s₁ = e.eval s₂ :=
-- END SPEC
  by
    induction e with
    | lit n => rfl
    | var x => exact hs x he
    | add a b iha ihb | mul a b iha ihb | lt a b iha ihb =>
      simp only [Expr.label, join_eq_low] at he
      obtain ⟨ha, hb⟩ := he
      simp only [Expr.eval]
      simp only [iha ha, ihb hb]

/- SKELETON · assign_ni
  1. Open `lowEq` in the goal: a variable `y` and `hy : Γ y = Lbl.low`:                R7
  2. Is `y` the assigned variable? Split on `y = x`:                                   R8
  3. y = x: both `upd`s return the new values, leaving `e.eval s₁ = e.eval s₂`:        R9
       turn `hy` into `Γ x = Lbl.low`:                                                 R11
       close with expr_ni, applied like R5; its label premise is `hflow hy`:           R5
  4. ¬ y = x: both `upd`s return the old values `s₁ y`, `s₂ y`:                         R10
       instantiate `hs`:                                                               R5
-/
-- BEGIN SPEC
theorem assign_ni (Γ : String → Lbl) (s₁ s₂ : Mem) (x : String) (e : Expr)
    (hflow : Γ x = .low → e.label Γ = .low) (hs : lowEq Γ s₁ s₂) :
    lowEq Γ (upd s₁ x (e.eval s₁)) (upd s₂ x (e.eval s₂)) :=
-- END SPEC
  by
    intro y hy
    by_cases h : y = x
    · simp only [upd, if_pos h]
      rw [h] at hy
      exact expr_ni Γ s₁ s₂ e (hflow hy) hs
    · simp only [upd, if_neg h]
      exact hs y hy

end M250

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `expr_ni` is a structural induction on `e`; the hypothesis `he` rides along into every IH as a
    premise (R4). For a binary node, `join_eq_low` turns `he` into "both halves are low", which is
    exactly what the two IHs need. `assign_ni` then needs no induction: it is one variable at a time.
H2. `expr_ni`: `induction e with`, `rfl` for `lit`, `hs x he` for `var`; in the binary cases
    `simp only [Expr.label, join_eq_low] at he`, `obtain ⟨ha, hb⟩ := he`, then `simp only [Expr.eval]`
    and rewrite with `iha ha`, `ihb hb`. `assign_ni`: `intro y hy`, `by_cases h : y = x`, and unfold
    `upd` with `if_pos h` / `if_neg h`.
H3. The binary case in one alternative:
      `| add a b iha ihb | mul a b iha ihb | lt a b iha ihb =>
          simp only [Expr.label, join_eq_low] at he
          obtain ⟨ha, hb⟩ := he
          simp only [Expr.eval, iha ha, ihb hb]`
    and in `assign_ni`'s `y = x` case: `rw [h] at hy; exact expr_ni Γ s₁ s₂ e (hflow hy) hs`.
-/
