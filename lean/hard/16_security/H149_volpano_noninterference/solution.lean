/- H149 | Volpano noninterference | 1-1.5 h | inductive relation, big-step semantics, type system, rule induction, induction generalizing, cases inversion, information flow [R53]
GOAL
  `Com` adds `whileDo b c` (repeat `c` while `b ≠ 0`) to M251's commands; `BigStep c s t` says `c` started in `s` stops in
  `t`; `WT Γ pc c` is Volpano-Smith-Irvine typing at context label `pc` (`Lbl`, `Mem`, `lowEq`, `upd`, `Expr` as in M250).
  Prove `volpano_ni`: a command typed at `pc = low` turns low-equivalent memories into low-equivalent final memories,
  whenever both runs terminate (termination-insensitive noninterference).

BANNED: grind, try?, simp_all

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace H149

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

/-- Commands with loops. `ite b c d` runs `c` when `b` evaluates to a nonzero value, else `d`;
`whileDo b c` repeats `c` while `b` is nonzero. -/
inductive Com where
  | skip
  | assign (x : String) (e : Expr)
  | seq (c d : Com)
  | ite (b : Expr) (c d : Com)
  | whileDo (b : Expr) (c : Com)

/-- Big-step semantics: `BigStep c s t` says that `c`, started in `s`, terminates in `t`. -/
inductive BigStep : Com → Mem → Mem → Prop where
  | skip (s : Mem) : BigStep .skip s s
  | assign (x : String) (e : Expr) (s : Mem) : BigStep (.assign x e) s (upd s x (e.eval s))
  | seq (c d : Com) (s s' t : Mem) : BigStep c s s' → BigStep d s' t → BigStep (.seq c d) s t
  | iteT (b : Expr) (c d : Com) (s t : Mem) :
      b.eval s ≠ 0 → BigStep c s t → BigStep (.ite b c d) s t
  | iteF (b : Expr) (c d : Com) (s t : Mem) :
      b.eval s = 0 → BigStep d s t → BigStep (.ite b c d) s t
  | whileF (b : Expr) (c : Com) (s : Mem) : b.eval s = 0 → BigStep (.whileDo b c) s s
  | whileT (b : Expr) (c : Com) (s s' t : Mem) :
      b.eval s ≠ 0 → BigStep c s s' → BigStep (.whileDo b c) s' t → BigStep (.whileDo b c) s t

/-- Volpano-Smith-Irvine typing. `WT Γ pc c`: `c` is well typed in a context of label `pc`.
`x := e` needs `pc ⊔ label e ⊑ Γ x`, which on two labels reads `Γ x = low → pc ⊔ label e = low`.
The body of an `ite` or a `whileDo` is typed at `pc ⊔ label b`. -/
inductive WT (Γ : String → Lbl) : Lbl → Com → Prop where
  | skip (pc : Lbl) : WT Γ pc .skip
  | assign (pc : Lbl) (x : String) (e : Expr) :
      (Γ x = .low → pc.join (e.label Γ) = .low) → WT Γ pc (.assign x e)
  | seq (pc : Lbl) (c d : Com) : WT Γ pc c → WT Γ pc d → WT Γ pc (.seq c d)
  | ite (pc : Lbl) (b : Expr) (c d : Com) :
      WT Γ (pc.join (b.label Γ)) c → WT Γ (pc.join (b.label Γ)) d → WT Γ pc (.ite b c d)
  | whileDo (pc : Lbl) (b : Expr) (c : Com) :
      WT Γ (pc.join (b.label Γ)) c → WT Γ pc (.whileDo b c)
-- END SPEC

/- SKELETON · confine   (milestone 1: used by ni_high)
  High-context code never changes a low variable, loops included.
  1. Induct on the derivation `h`, one goal per rule. `hc` mentions the command, so every IH
     takes the typing of its own sub-command as a premise (`ihc : WT Γ Lbl.high c → …`):    R1
  2. skip, whileF: open `lowEq`; the two sides are the same memory:                         R4, rfl
  3. assign: open `lowEq`, split on `y = x`:                                                R4, R5
       y = x: move `hy` to `x` (R6); invert `hc` to get its premise `hflow`; `hflow hy`
       says `Lbl.high.join … = Lbl.low`, which is impossible:                               R6, R2, R3
       otherwise `upd` returns the old value:                                               R7
  4. seq: invert `hc` into the typings of `c` and `d`; open `lowEq`; chain the two IHs:      R2, R4, R8
  5. iteT, iteF: invert `hc`. The branch is typed at `Lbl.high.join (b.label Γ)`, which
     computes to `Lbl.high`, so the IH accepts it as it is:                                 R2, R9
  6. whileT: the IH for the rest of the loop wants `hc` itself, and `cases hc` removes `hc`.
     Feed it first (`have k := ihw hc`), then invert `hc` for the body; chain:              R9, R2, R4, R8
-/
-- MILESTONE (optional: change or delete)
theorem confine (Γ : String → Lbl) (s t : Mem) (c : Com) (hc : WT Γ .high c)
    (h : BigStep c s t) : lowEq Γ s t := by
  induction h with
  | skip s => intro y hy; rfl
  | assign x e s =>
    intro y hy
    by_cases h : y = x
    · rw [h] at hy
      cases hc with
      | assign _ _ _ hflow => cases hflow hy
    · simp only [upd, if_neg h]
  | seq c d s s' t hcd hdt ihc ihd =>
    cases hc with
    | seq _ _ _ hc₁ hc₂ =>
      intro y hy
      exact (ihc hc₁ y hy).trans (ihd hc₂ y hy)
  | iteT b c d s t hne hct ih =>
    cases hc with
    | ite _ _ _ _ hc₁ hc₂ => exact ih hc₁
  | iteF b c d s t h0 hdt ih =>
    cases hc with
    | ite _ _ _ _ hc₁ hc₂ => exact ih hc₂
  | whileF b c s h0 => intro y hy; rfl
  | whileT b c s s' t hne hcs hw ihc ihw =>
    have k := ihw hc
    cases hc with
    | whileDo _ _ _ hc₁ =>
      intro y hy
      exact (ihc hc₁ y hy).trans (k y hy)

/- SKELETON · ni_high   (milestone 2: the high-guard cases of volpano_ni)
  Prove confine first.
  1. confine once per run: `k₁ : lowEq Γ s₁ t₁` and `k₂ : lowEq Γ s₂ t₂`:                   R9
  2. Open `lowEq`; chain `t₁ y = s₁ y = s₂ y = t₂ y`, starting with `k₁` backwards:         R4, R8
-/
-- MILESTONE (optional: change or delete)
theorem ni_high (Γ : String → Lbl) (s₁ s₂ t₁ t₂ : Mem) (c : Com) (hc : WT Γ .high c)
    (h₁ : BigStep c s₁ t₁) (h₂ : BigStep c s₂ t₂) (hs : lowEq Γ s₁ s₂) : lowEq Γ t₁ t₂ := by
  have k₁ := confine Γ s₁ t₁ c hc h₁
  have k₂ := confine Γ s₂ t₂ c hc h₂
  intro y hy
  exact ((k₁ y hy).symm.trans (hs y hy)).trans (k₂ y hy)

/- SKELETON · volpano_ni
  Prove ni_high first (it needs confine).
  1. Induct on the first run `h₁`, generalizing the second run's memories `s₂ t₂`. Each IH
     then reads `∀ (s₂ t₂ : Mem), WT Γ Lbl.low c → BigStep c s₂ t₂ → lowEq Γ s s₂ → …`:      R10
  2. skip: invert `h₂`; it fixes `t₂` to `s₂`, and `hs` is the goal:                         R11
  3. assign: invert `h₂` (R11) and `hwt` (R2); open `lowEq`, split on `y = x`:      R11, R2, R4, R5
       y = x: move `hy` (R6), pick the new values (R14), then `expr_ni`, fed `hflow hy`
       as it is (`Lbl.low.join l` computes to `l`):                                        R6, R14, R9
       otherwise: the old values, then `hs`:                                                R7, R9
  4. seq: invert `h₂`, naming its middle memory `s₂'`, and `hwt`; feed the IH for `c`, then
     the IH for `d` at `s₂'`:                                                              R12, R2, R9
  5. iteT, iteF, whileF, whileT: split on the guard's label, keeping `hb`:                   R15
     high: the two runs may take different branches. Get the guard-free typing at `high`
       (invert `hwt`, then compute its premises with `hb` and `Lbl.join`: R2, R16); rebuild
       the whole first run and the whole `WT Γ Lbl.high …` from their rules (R17); ni_high
       on the whole command, the second run being `h₂` itself:                             R9
     low: `hbe : b.eval s = b.eval s₂` from `expr_ni` (R9). Invert `h₂` with both rules (R13):
       the rule that disagrees with the first run is impossible:                           R18
       the matching rule: compute the typing with `hb` (R16), then feed the IHs as in step 4
       (whileF has no IH: the memories are unchanged, so `hs` is the goal).
     whileT is the only case that needs `hwt` itself again (for the rest of the loop):
       copy it before you invert it (`have hwt' := hwt`, TACTIC_STATES "Adding facts").
-/
-- BEGIN SPEC
theorem volpano_ni (Γ : String → Lbl) (s₁ s₂ t₁ t₂ : Mem) (c : Com) (hwt : WT Γ .low c)
    (h₁ : BigStep c s₁ t₁) (h₂ : BigStep c s₂ t₂) (hs : lowEq Γ s₁ s₂) : lowEq Γ t₁ t₂ :=
-- END SPEC
  by
    induction h₁ generalizing s₂ t₂ with
    | skip s =>
      cases h₂
      exact hs
    | assign x e s =>
      cases h₂
      cases hwt with
      | assign _ _ _ hflow =>
        intro y hy
        by_cases h : y = x
        · rw [h] at hy
          simp only [upd, if_pos h]
          exact expr_ni Γ s s₂ e (hflow hy) hs
        · simp only [upd, if_neg h]
          exact hs y hy
    | seq c d s s' t hcd hdt ihc ihd =>
      cases h₂ with
      | seq _ _ _ s₂' _ hcd₂ hdt₂ =>
        cases hwt with
        | seq _ _ _ hw₁ hw₂ =>
          exact ihd s₂' t₂ hw₂ hdt₂ (ihc s₂ s₂' hw₁ hcd₂ hs)
    | iteT b c d s t hne hct ih =>
      cases hwt with
      | ite _ _ _ _ hw₁ hw₂ =>
        cases hb : b.label Γ with
        | high =>
          simp only [hb, Lbl.join] at hw₁ hw₂
          exact ni_high Γ s s₂ t t₂ _ (.ite _ _ _ _ hw₁ hw₂) (.iteT _ _ _ _ _ hne hct) h₂ hs
        | low =>
          have hbe := expr_ni Γ s s₂ b hb hs
          simp only [hb, Lbl.join] at hw₁
          cases h₂ with
          | iteT _ _ _ _ _ _ hct₂ => exact ih s₂ t₂ hw₁ hct₂ hs
          | iteF _ _ _ _ _ h0 _ => rw [hbe] at hne; exact absurd h0 hne
    | iteF b c d s t h0 hdt ih =>
      cases hwt with
      | ite _ _ _ _ hw₁ hw₂ =>
        cases hb : b.label Γ with
        | high =>
          simp only [hb, Lbl.join] at hw₁ hw₂
          exact ni_high Γ s s₂ t t₂ _ (.ite _ _ _ _ hw₁ hw₂) (.iteF _ _ _ _ _ h0 hdt) h₂ hs
        | low =>
          have hbe := expr_ni Γ s s₂ b hb hs
          simp only [hb, Lbl.join] at hw₂
          cases h₂ with
          | iteT _ _ _ _ _ hne₂ _ => rw [hbe] at h0; exact absurd h0 hne₂
          | iteF _ _ _ _ _ _ hdt₂ => exact ih s₂ t₂ hw₂ hdt₂ hs
    | whileF b c s h0 =>
      cases hwt with
      | whileDo _ _ _ hw₁ =>
        cases hb : b.label Γ with
        | high =>
          simp only [hb, Lbl.join] at hw₁
          exact ni_high Γ s s₂ s t₂ _ (.whileDo _ _ _ hw₁) (.whileF _ _ _ h0) h₂ hs
        | low =>
          have hbe := expr_ni Γ s s₂ b hb hs
          cases h₂ with
          | whileF _ _ _ _ => exact hs
          | whileT _ _ _ _ _ hne₂ _ _ => rw [hbe] at h0; exact absurd h0 hne₂
    | whileT b c s s' t hne hcs hw ihc ihw =>
      -- WHY: `cases hwt` removes `hwt`, and the IH for the rest of the loop (`ihw`) needs it.
      have hwt' := hwt
      cases hwt with
      | whileDo _ _ _ hw₁ =>
        cases hb : b.label Γ with
        | high =>
          simp only [hb, Lbl.join] at hw₁
          exact ni_high Γ s s₂ t t₂ _ (.whileDo _ _ _ hw₁) (.whileT _ _ _ _ _ hne hcs hw) h₂ hs
        | low =>
          have hbe := expr_ni Γ s s₂ b hb hs
          simp only [hb, Lbl.join] at hw₁
          cases h₂ with
          | whileF _ _ _ h0₂ => rw [hbe] at hne; exact absurd h0₂ hne
          | whileT _ _ _ s₂' _ _ hcs₂ hw₂ =>
            exact ihw s₂' t₂ hwt' hw₂ (ihc s₂ s₂' hw₁ hcs₂ hs)

end H149

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two facts carry the proof. Under a LOW guard, `expr_ni` makes both runs take the same branch
    (or make the same loop decision), so the IHs apply. Under a HIGH guard the runs may diverge,
    but everything inside is typed at `high`, and high-context code never writes a low variable
    (`confine`, by rule induction on the run). Each run then keeps its low part (`ni_high`).
H2. `confine`: `induction h with`, and `cases hc with` in each case to read off the typing of the
    parts. `volpano_ni`: `induction h₁ generalizing s₂ t₂ with`; in each case invert `hwt`, and
    `h₂` too except under a high guard (there `h₂` goes whole to `ni_high`), with `cases … with`;
    for a guard, `cases hb : b.label Γ with | high => … | low => …`.
H3. High guard of `iteT`: after `simp only [hb, Lbl.join] at hw₁ hw₂`,
      `exact ni_high Γ s s₂ t t₂ _ (.ite _ _ _ _ hw₁ hw₂) (.iteT _ _ _ _ _ hne hct) h₂ hs`.
    Low guard of `whileT`, matching rule (with `hwt'` a copy of `hwt` made before inverting it):
      `exact ihw s₂' t₂ hwt' hw₂ (ihc s₂ s₂' hw₁ hcs₂ hs)`.
-/
