/- M251 | Implicit flows and the pc label | 20 min | inductive, induction generalizing, cases with an equation, Bool, by_cases, if-then-else, counterexample, information flow
GOAL
  `Com` (skip, `x := e`, `c; d`, `if e ≠ 0 then c else d`) runs as `c.run s`; `NI Γ c`: low-equivalent memories stay
  low-equivalent (`Lbl`, `Mem`, `lowEq`, `upd`, `Expr` as in M250). `pcOk Γ pc c` checks `c` at context label `pc`:
  `x := e` needs `pc ⊔ label e ⊑ Γ x`, and both branches of an `if` are checked at `pc ⊔ label guard`
  (`⊔` is `Lbl.join`, `⊑` is `Lbl.flows`). Prove `leak_not_NI` (`naiveOk` accepts this leak, `NI` fails);
  `confine`: code accepted at `pc = high` changes no low variable (`lowEq Γ s (c.run s)`); and `pc_sound`:
  code accepted at `pc = low` is noninterferent.

BANNED: grind, try?, simp_all

GUIDE
  Entries R1–R19: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M251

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

/-- Expression noninterference, given and proved. -/
theorem expr_ni (Γ : String → Lbl) (s₁ s₂ : Mem) (e : Expr) (he : e.label Γ = .low)
    (hs : lowEq Γ s₁ s₂) : e.eval s₁ = e.eval s₂ := by
  induction e with
  | lit n => rfl
  | var x => exact hs x he
  | add a b iha ihb | mul a b iha ihb | lt a b iha ihb =>
    simp only [Expr.label, join_eq_low] at he
    simp only [Expr.eval, iha he.1, ihb he.2]

/-- `a.flows b`: data labelled `a` may be stored in a variable labelled `b` (`a ⊑ b`). -/
def Lbl.flows : Lbl → Lbl → Bool
  | .high, .low => false
  | _, _ => true

theorem flows_low (a : Lbl) : a.flows .low = true ↔ a = .low := by
  cases a <;> simp [Lbl.flows]

/-- Loop-free commands. `ite b c d` runs `c` when `b` evaluates to a nonzero value, else `d`. -/
inductive Com where
  | skip
  | assign (x : String) (e : Expr)
  | seq (c d : Com)
  | ite (b : Expr) (c d : Com)

def Com.run : Com → Mem → Mem
  | .skip, s => s
  | .assign x e, s => upd s x (e.eval s)
  | .seq c d, s => d.run (c.run s)
  | .ite b c d, s => if b.eval s = 0 then d.run s else c.run s

/-- The naive checker: only explicit flows, `x := e` needs `label e ⊑ Γ x`. -/
def naiveOk (Γ : String → Lbl) : Com → Bool
  | .skip => true
  | .assign x e => (e.label Γ).flows (Γ x)
  | .seq c d => naiveOk Γ c && naiveOk Γ d
  | .ite _ c d => naiveOk Γ c && naiveOk Γ d

/-- The pc checker: `x := e` needs `pc ⊔ label e ⊑ Γ x`, and both branches of `ite b c d` are
checked at `pc ⊔ label b`. -/
def pcOk (Γ : String → Lbl) : Lbl → Com → Bool
  | _, .skip => true
  | pc, .assign x e => (pc.join (e.label Γ)).flows (Γ x)
  | pc, .seq c d => pcOk Γ pc c && pcOk Γ pc d
  | pc, .ite b c d => pcOk Γ (pc.join (b.label Γ)) c && pcOk Γ (pc.join (b.label Γ)) d

/-- Noninterference: an observer of the low variables at start and end learns nothing more. -/
def NI (Γ : String → Lbl) (c : Com) : Prop :=
  ∀ s₁ s₂, lowEq Γ s₁ s₂ → lowEq Γ (c.run s₁) (c.run s₂)

/-- The variable `"h"` is secret; every other variable is public. -/
def Γ₀ : String → Lbl := fun x => if x = "h" then .high else .low

/-- `if h ≠ 0 then l := 1 else l := 0`: copies one bit of `h` into `l` without reading `h` in
an assignment. -/
def leak : Com := .ite (.var "h") (.assign "l" (.lit 1)) (.assign "l" (.lit 0))

theorem naive_accepts : naiveOk Γ₀ leak = true := by decide

theorem pc_rejects : pcOk Γ₀ .low leak = false := by decide
-- END SPEC

/- SKELETON · leak_not_NI
  1. `¬ NI Γ₀ leak` is `NI Γ₀ leak → False`: introduce `hni : NI Γ₀ leak`:                            R1
  2. Two memories that differ only at the secret: `upd (fun _ => 0) "h" 1` and `fun _ => 0`.
     `have hs : lowEq Γ₀ (upd (fun _ => 0) "h" 1) (fun _ => 0)`, proved by:
       open `lowEq`: a variable `y` and `hy : Γ₀ y = Lbl.low`:                                        R2
       split on `y = "h"`:                                                                            R3
       y = "h": move `hy` to `"h"`; `Γ₀ "h"` computes to `high`, so `hy` is impossible:          R4 → R5
       otherwise `upd` returns the old value, and that closes the goal:                               R7
  3. The attacker reads `"l"`: feed `hni` the two memories, `hs`, `"l"`, and `rfl` for the
     premise `Γ₀ "l" = Lbl.low` (it holds by computation):                                            R8
  4. Run `leak` on both memories inside that hypothesis; it says `1 = 0`:                             R9
-/
-- BEGIN SPEC
theorem leak_not_NI : ¬ NI Γ₀ leak :=
-- END SPEC
  by
    intro hni
    have hs : lowEq Γ₀ (upd (fun _ => 0) "h" 1) (fun _ => 0) := by
      intro y hy
      by_cases h : y = "h"
      · rw [h] at hy
        cases hy
      · simp only [upd, if_neg h]
    have hl := hni (upd (fun _ => 0) "h" 1) (fun _ => 0) hs "l" rfl
    simp [Com.run, leak, upd, Expr.eval] at hl

/- SKELETON · confine
  1. Induct on `c`. The seq case needs the IH at the memory `c.run s`, not at `s`, so
     generalize `s`: each IH reads `∀ (s : Mem), pcOk Γ Lbl.high c = true → …`:                      R10
  2. skip: open `lowEq`; the goal `s y = Com.skip.run s y` holds by computation:                 R2, rfl
  3. assign x e: open `lowEq` and split on `y = x`:                                               R2, R3
       y = x: move `hy` to `x`, then compute `pcOk` and `join` in `hc` and rewrite with `hy`
       and `flows_low`, all in one call: `hc` becomes `Lbl.high = Lbl.low`:                R4 → R14 → R5
       otherwise unfold `Com.run` AND `upd` (both: `upd` appears only after `Com.run` is
       unfolded) and pick the `else` branch; the old value closes it:        R7 with `Com.run, upd`
  4. seq: compute `pcOk` in `hc`, split the `&&` and name the halves `hc₁ hc₂`:                 R11, R12
     open `lowEq`; chain the IH for `c` at `s` with the IH for `d` at `c.run s`:                 R2, R13
  5. ite b c d: compute `pcOk` and `join` in `hc` (`join` matches on its FIRST argument, and
     that is `high`), then split the `&&`:                                                      R11, R12
     split on `b.eval s = 0`; unfold `Com.run` and pick the branch (R6/R7 with `Com.run`
     in place of `set`); that branch's IH at `s` closes it:                               R3, R6/R7, R15
-/
-- BEGIN SPEC
theorem confine (Γ : String → Lbl) (s : Mem) (c : Com) (hc : pcOk Γ .high c = true) :
    lowEq Γ s (c.run s) :=
-- END SPEC
  by
    induction c generalizing s with
    | skip => intro y hy; rfl
    | assign x e =>
      intro y hy
      by_cases h : y = x
      · rw [h] at hy
        simp only [pcOk, Lbl.join, hy, flows_low] at hc
        cases hc
      · simp only [Com.run, upd, if_neg h]
    | seq c d ihc ihd =>
      simp only [pcOk, Bool.and_eq_true] at hc
      obtain ⟨hc₁, hc₂⟩ := hc
      intro y hy
      exact (ihc s hc₁ y hy).trans (ihd (c.run s) hc₂ y hy)
    | ite b c d ihc ihd =>
      simp only [pcOk, Lbl.join, Bool.and_eq_true] at hc
      obtain ⟨hc₁, hc₂⟩ := hc
      by_cases h : b.eval s = 0
      · simp only [Com.run, if_pos h]
        exact ihd s hc₂
      · simp only [Com.run, if_neg h]
        exact ihc s hc₁

/- SKELETON · pc_sound
  1. Induct on `c`, no `generalizing`: `NI` already quantifies over the memories. `hc` rides
     along, so `ihc : pcOk Γ Lbl.low c = true → NI Γ c`:                                             R10
     in each case, `intro` opens `NI` (and then `lowEq`, when you need a variable):                   R2
  2. skip: `hs` is the goal:                                                                    exact hs
  3. assign x e: as in `confine`, but now `hc` becomes `e.label Γ = Lbl.low`:           R2, R3, R4 → R14
       y = x: unfold `Com.run` AND `upd` and pick the `then` branch (R6 with `Com.run, upd`
             in place of `set`); close with the proved spec lemma `expr_ni`:                     R6, R15
       otherwise: the same with the `else` branch (R7 with `Com.run, upd`); then `hs`:           R7, R15
  4. seq: split `hc` (R11, R12); run `ihc` on `hs`, then feed the result to `ihd`:                   R15
  5. ite b c d: is the guard public? Split on `b.label Γ`, keeping the equation `hb`:                R16
     low:  `hbe : b.eval s₁ = b.eval s₂` from `expr_ni`:                                              R8
           compute `pcOk` in `hc` using `hb`, split it:                                         R11, R12
           unfold `Com.run` and rewrite the first guard with `hbe`:                                  R17
           split on `b.eval s₂ = 0`; `simp only [if_pos h]` (R6 without `set`) picks the
           branch on both sides; that branch's IH closes it:                              R3, R6/R7, R15
     high: the IHs want `pcOk` at `low`, `hc` only gives it at `high`. Use `confine` on the
           WHOLE `ite`, once per run:
           `have hc' : pcOk Γ .high (.ite b c d) = true`: compute both with `hb`:                    R18
           `have h₁ := confine …` for `s₁`, and `h₂` for `s₂`:                                        R8
           open `lowEq`; chain `run s₁ y = s₁ y = s₂ y = run s₂ y`:                         R2, R19, R13
-/
-- BEGIN SPEC
theorem pc_sound (Γ : String → Lbl) (c : Com) (hc : pcOk Γ .low c = true) : NI Γ c :=
-- END SPEC
  by
    induction c with
    | skip => intro s₁ s₂ hs; exact hs
    | assign x e =>
      intro s₁ s₂ hs y hy
      by_cases h : y = x
      · rw [h] at hy
        simp only [pcOk, Lbl.join, hy, flows_low] at hc
        simp only [Com.run, upd, if_pos h]
        exact expr_ni Γ s₁ s₂ e hc hs
      · simp only [Com.run, upd, if_neg h]
        exact hs y hy
    | seq c d ihc ihd =>
      simp only [pcOk, Bool.and_eq_true] at hc
      obtain ⟨hc₁, hc₂⟩ := hc
      intro s₁ s₂ hs
      exact ihd hc₂ _ _ (ihc hc₁ s₁ s₂ hs)
    | ite b c d ihc ihd =>
      intro s₁ s₂ hs
      cases hb : b.label Γ with
      | low =>
        have hbe : b.eval s₁ = b.eval s₂ := expr_ni Γ s₁ s₂ b hb hs
        simp only [pcOk, hb, Lbl.join, Bool.and_eq_true] at hc
        obtain ⟨hc₁, hc₂⟩ := hc
        simp only [Com.run, hbe]
        by_cases h : b.eval s₂ = 0
        · simp only [if_pos h]
          exact ihd hc₂ s₁ s₂ hs
        · simp only [if_neg h]
          exact ihc hc₁ s₁ s₂ hs
      | high =>
        have hc' : pcOk Γ .high (.ite b c d) = true := by
          simp only [pcOk, hb, Lbl.join] at hc ⊢
          exact hc
        have h₁ := confine Γ s₁ (.ite b c d) hc'
        have h₂ := confine Γ s₂ (.ite b c d) hc'
        intro y hy
        exact ((h₁ y hy).symm.trans (hs y hy)).trans (h₂ y hy)

end M251

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `leak` assigns only constants, so `naiveOk` sees nothing wrong, yet the secret picks the branch:
    two memories that differ only at `"h"` end with different `"l"`. For soundness the new idea is
    confinement: code checked at `pc = high` never changes a low variable (`confine`). Under a high
    guard, each run's low part then stays as it was, whichever branch it takes.
H2. `leak_not_NI`: `intro hni`, a `have hs : lowEq Γ₀ … …`, then `have hl := hni … "l" rfl` and
    `simp [Com.run, leak, upd, Expr.eval] at hl`. `confine`: `induction c generalizing s with`.
    `pc_sound`: `induction c with`, and in the `ite` case `cases hb : b.label Γ with | low => … | high => …`.
H3. `confine`, seq case: `exact (ihc s hc₁ y hy).trans (ihd (c.run s) hc₂ y hy)`.
    `pc_sound`, high guard:
      `have hc' : pcOk Γ .high (.ite b c d) = true := by simp only [pcOk, hb, Lbl.join] at hc ⊢; exact hc`
      `have h₁ := confine Γ s₁ (.ite b c d) hc'` (and `h₂` for `s₂`), then
      `intro y hy; exact ((h₁ y hy).symm.trans (hs y hy)).trans (h₂ y hy)`.
-/
