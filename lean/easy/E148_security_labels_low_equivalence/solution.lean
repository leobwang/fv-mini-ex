/- E148 | Security labels and low-equivalence | 2-3 min | inductive, cases, Iff, Equivalence, constructor, intro, information flow
GOAL
  `Lbl` has two security labels, `low` (public) and `high` (secret); `a.join b` labels data computed
  from `a`-data and `b`-data. `Γ : String → Lbl` labels every variable, and a memory `Mem := String → Int`
  gives every variable a value. `lowEq Γ s₁ s₂` (low-equivalence) says `s₁` and `s₂` agree on every
  variable that `Γ` labels `low`: an attacker who sees only low variables cannot tell them apart.
  Prove that `a.join b` is `low` exactly when `a` and `b` are both `low`, and that `lowEq Γ` is an
  equivalence relation (reflexive, symmetric, transitive).

GUIDE
  Entries R1–R9: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace E148

-- BEGIN SPEC
inductive Lbl where
  | low | high
  deriving DecidableEq

def Lbl.join : Lbl → Lbl → Lbl
  | .low, b => b
  | .high, _ => .high

abbrev Mem := String → Int

def lowEq (Γ : String → Lbl) (s₁ s₂ : Mem) : Prop :=
  ∀ x, Γ x = .low → s₁ x = s₂ x
-- END SPEC

/- SKELETON · join_eq_low
  1. `join` matches on its FIRST argument, so split `a` (not `b`):                  R1
  2. On both goals (`<;>`, TACTIC_STATES): compute `join` on the constructor, then
     simplify `c = c`, `Lbl.high = Lbl.low` and `True ∧ q` until both sides agree:   R2 → R3
     (one call does both: `simp` given the definition's name)
-/
-- BEGIN SPEC
theorem join_eq_low (a b : Lbl) : a.join b = .low ↔ a = .low ∧ b = .low :=
-- END SPEC
  by
    cases a <;> simp [Lbl.join]

/- SKELETON · lowEq_equiv
  1. `Equivalence` is a structure with three fields: one goal per field
     (`case refl`, `case symm`, `case trans`):                                       R4
  2. In each goal, introduce the memories (the braces `{x y}` too), the hypotheses,
     then the variable `x` and `hx : Γ x = Lbl.low`; `intro` sees through `lowEq`:    R5, R6
  3. refl: the two sides are the same:                                              rfl
     symm: instantiate the hypothesis at `x` and `hx`, then flip the equation:       R7 → R8
     trans: instantiate both hypotheses at `x` and `hx`, then chain them:            R7 → R9
-/
-- BEGIN SPEC
theorem lowEq_equiv (Γ : String → Lbl) : Equivalence (lowEq Γ) :=
-- END SPEC
  by
    constructor
    · intro s x _
      rfl
    · intro s₁ s₂ h x hx
      exact (h x hx).symm
    · intro s₁ s₂ s₃ h₁ h₂ x hx
      exact (h₁ x hx).trans (h₂ x hx)

end E148

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `Lbl.join` matches on its first argument, so `a.join b` computes as soon as `a` is a constructor
    (R1, R2). `lowEq Γ s₁ s₂` is by definition a `∀`, so `intro` opens it (R6).
H2. `join_eq_low`: split `a`, then `simp` with `Lbl.join` on both goals. `lowEq_equiv`: `constructor`
    gives refl, symm and trans (R4); in each, `intro` everything down to `x hx`, and what is left is one
    equation between integers, closed by `rfl`, `Eq.symm` or `Eq.trans` (R7–R9).
H3. `cases a <;> simp [Lbl.join]`. refl: `intro s x _; rfl`. symm: `intro s₁ s₂ h x hx; exact (h x hx).symm`.
    trans: the same with two hypotheses and `Eq.trans`.
-/
