/- H150 | Constant-time type system | 1-1.5 h | inductive relation, rule induction, induction generalizing, cases inversion, obtain, absurd, omega, existential witnesses, constant time, information flow
GOAL
  `Exec T cached c s t tr cyc`: `c : Com` (with the lookup `x := T[e]`, public table `T`) runs from `s` to `t`, leaking the
  trace `tr` (branches, lookup addresses) in `cyc` cycles (a lookup: 1 if `cached`, else 10). `CT Γ c`: low guards, indices
  and flows (`Lbl`, `lowEq`, `Expr`: M250). Prove `ct_secure` (same trace and time, low-equivalent ends) and `sbox_leaks`.
BANNED: grind, try?, simp_all

GUIDE
  Entries R1–R21: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace H150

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

/-- Commands. `load x e` is the table lookup `x := T[e]`. `ite b c d` and `while b c` take
the branch or run the body when `b` evaluates to a nonzero value. -/
inductive Com where
  | skip
  | assign (x : String) (e : Expr)
  | load (x : String) (e : Expr)
  | seq (c d : Com)
  | ite (b : Expr) (c d : Com)
  | while (b : Expr) (c : Com)

/-- What the attacker observes, one item per executed instruction (the baseline constant-time
model): `op` for an assignment (no data), `branch taken` for a test, `addr a` for a lookup of
the table at address `a`. -/
inductive Obs where
  | op
  | branch (taken : Bool)
  | addr (a : Int)
  deriving DecidableEq

/-- Cycle cost table: 1 per assignment and per test; a lookup costs 1 on a cache hit, 10 on a
miss. The cache is a fixed predicate `cached` on addresses. -/
def Obs.cost (cached : Int → Bool) : Obs → Nat
  | .op => 1
  | .branch _ => 1
  | .addr a => if cached a then 1 else 10

/-- The cost of a trace: the sum of the costs of its observations. -/
def cost (cached : Int → Bool) : List Obs → Nat
  | [] => 0
  | o :: os => o.cost cached + cost cached os

/-- Big-step semantics with leakage: `Exec T cached c s t tr n` says that `c` runs from `s` to
`t`, emitting the trace `tr` and taking `n` cycles, with public table `T` and cache `cached`. -/
inductive Exec (T : Int → Int) (cached : Int → Bool) : Com → Mem → Mem → List Obs → Nat → Prop where
  | skip (s : Mem) : Exec T cached .skip s s [] 0
  | assign (x : String) (e : Expr) (s : Mem) :
      Exec T cached (.assign x e) s (upd s x (e.eval s)) [.op] 1
  | load (x : String) (e : Expr) (s : Mem) :
      Exec T cached (.load x e) s (upd s x (T (e.eval s))) [.addr (e.eval s)]
        (if cached (e.eval s) then 1 else 10)
  | seq (c d : Com) (s u t : Mem) (tr₁ tr₂ : List Obs) (n₁ n₂ : Nat) :
      Exec T cached c s u tr₁ n₁ → Exec T cached d u t tr₂ n₂ →
      Exec T cached (.seq c d) s t (tr₁ ++ tr₂) (n₁ + n₂)
  | ifTrue (b : Expr) (c d : Com) (s t : Mem) (tr : List Obs) (n : Nat) :
      b.eval s ≠ 0 → Exec T cached c s t tr n →
      Exec T cached (.ite b c d) s t (.branch true :: tr) (n + 1)
  | ifFalse (b : Expr) (c d : Com) (s t : Mem) (tr : List Obs) (n : Nat) :
      b.eval s = 0 → Exec T cached d s t tr n →
      Exec T cached (.ite b c d) s t (.branch false :: tr) (n + 1)
  | whileFalse (b : Expr) (c : Com) (s : Mem) :
      b.eval s = 0 → Exec T cached (.while b c) s s [.branch false] 1
  | whileTrue (b : Expr) (c : Com) (s u t : Mem) (tr₁ tr₂ : List Obs) (n₁ n₂ : Nat) :
      b.eval s ≠ 0 → Exec T cached c s u tr₁ n₁ → Exec T cached (.while b c) u t tr₂ n₂ →
      Exec T cached (.while b c) s t (.branch true :: (tr₁ ++ tr₂)) (n₁ + n₂ + 1)

/-- The constant-time type system: guards and lookup indices must be low, and a low target
must get a low right-hand side. A lookup result may go anywhere: `T` is public. -/
def CT (Γ : String → Lbl) : Com → Prop
  | .skip => True
  | .assign x e => Γ x = .low → e.label Γ = .low
  | .load _ e => e.label Γ = .low
  | .seq c d => CT Γ c ∧ CT Γ d
  | .ite b c d => b.label Γ = .low ∧ CT Γ c ∧ CT Γ d
  | .while b c => b.label Γ = .low ∧ CT Γ c

/-- The variable `"h"` is secret; every other variable is public. -/
def Γ₀ : String → Lbl := fun x => if x = "h" then .high else .low

/-- A cache that holds only address 0. -/
def cached₀ : Int → Bool := fun a => a == 0

/-- One S-box step on the secret, `h := T[h]`, as in a table-based AES round. -/
def sbox : Com := .load "h" (.var "h")
-- END SPEC

/- SKELETON · cost_append   (prove this first; used in `cycles_of_trace`, cases seq and whileTrue)
  1. Induct on `tr₁`:                                                                         R1
  2. nil: turn `[] ++ tr₂` into `tr₂` and compute `cost` on `[]`, in one `simp only`;
     then finish the arithmetic:                                                         R2, R3 → R4
  3. cons o os ih: turn `(o :: os) ++ tr₂` into `o :: (os ++ tr₂)` and compute one step of
     `cost`, in one `simp only`; then finish (`omega` uses `ih` from the context):       R2, R3 → R4
-/
-- MILESTONE (optional: change or delete)
theorem cost_append (cached : Int → Bool) (tr₁ tr₂ : List Obs) :
    cost cached (tr₁ ++ tr₂) = cost cached tr₁ + cost cached tr₂ := by
  induction tr₁ with
  | nil =>
    simp only [List.nil_append, cost]
    omega
  | cons o os ih =>
    simp only [List.cons_append, cost]
    omega

/- SKELETON · cycles_of_trace   (second; used in `ct_secure`)
  1. Rule induction on `h`: one goal per `Exec` rule, with an IH for each `Exec` premise.
     Name each rule's fields in its constructor's order: arguments, premises, then IHs:       R5
  2. skip, assign, load, whileFalse: the cycle count and the cost of the trace compute to
     the same number:                                                                       rfl
  3. seq: rewrite with the two IHs, then with `cost_append`:                              rw [h]
  4. ifTrue, ifFalse: compute `cost` AND `Obs.cost` (name both, or an `Obs.cost` term is
     left that `omega` cannot read); finish (`omega` uses the IH from the context):         R3 → R4
  5. whileTrue: `cost`, `Obs.cost` and `cost_append` in one `simp only`; finish (`omega`
     uses both IHs from the context):                                                   R3 → R4
-/
-- MILESTONE (optional: change or delete)
theorem cycles_of_trace (T : Int → Int) (cached : Int → Bool) (c : Com) (s t : Mem)
    (tr : List Obs) (cyc : Nat) (h : Exec T cached c s t tr cyc) : cyc = cost cached tr := by
  induction h with
  | skip s => rfl
  | assign x e s => rfl
  | load x e s => rfl
  | seq c d s u t trc trd nc nd hc hd ihc ihd =>
    rw [ihc, ihd, cost_append]
  | ifTrue b c d s t tr n hb hc ih =>
    simp only [cost, Obs.cost]
    omega
  | ifFalse b c d s t tr n hb hd ih =>
    simp only [cost, Obs.cost]
    omega
  | whileFalse b c s hb => rfl
  | whileTrue b c s u t trc trw nc nw hb hc hw ihc ihw =>
    simp only [cost, Obs.cost, cost_append]
    omega

/- SKELETON · upd_lowEq   (third; used in `trace_eq`, cases assign and load)
  1. Open `lowEq` in the goal: a variable `y` and `hy : Γ y = Lbl.low`:                      R6
  2. Is `y` the updated variable? Split on `y = x`:                                           R7
  3. y = x: both `upd`s return the new values; move `hy` to `x`; feed it to `hv`:   R8, R10, R11
  4. ¬ y = x: both `upd`s return the old values; feed `hs`:                               R9, R11
-/
-- MILESTONE (optional: change or delete)
theorem upd_lowEq (Γ : String → Lbl) (s₁ s₂ : Mem) (x : String) (v₁ v₂ : Int)
    (hv : Γ x = .low → v₁ = v₂) (hs : lowEq Γ s₁ s₂) : lowEq Γ (upd s₁ x v₁) (upd s₂ x v₂) := by
  intro y hy
  by_cases h : y = x
  · simp only [upd, if_pos h]
    rw [h] at hy
    exact hv hy
  · simp only [upd, if_neg h]
    exact hs y hy

/- SKELETON · trace_eq   (fourth, the heart of the problem; used in `ct_secure`)
  1. Rule induction on the FIRST run `h₁`, generalizing what the second run fixes:
     `s₂ t₂ tr₂ cyc₂`. Lean adds `hc`, `hs`, `h₂` to every IH as premises, and puts them
     back into every case under the same names. Call the case's own run premises `hc₁`,
     `hd₁` (not `hc`, which the returning check would hide):                                 R12
  2. In every case, take the second run `h₂` apart: its command is now a constructor, so
     only that constructor's rules remain. Name their fields with `cases h₂ with`:      R13, R14
  3. skip: the traces are both `[]`, and the memories are the start memories:              R18
  4. assign: `⟨rfl, upd_lowEq …⟩`. `hc` is an implication: the value premise is
     `expr_ni` with label premise `hc hx`:                                             R18, R11
  5. load: `hc` is the index's label. Rewrite the first index into the second
     (`rw [expr_ni …]`); then as assign, with value premise `fun _ => rfl`:         rw [h], R18
  6. seq: split `hc` into `hcc hcd`:                                                         R15
     the IH for `c` at `hs`, then the IH for `d` at the `lowEq` of the middle memories it
     gives; rewrite both trace equations; finish:                               R16, rw [h], R18
  7. ifTrue, ifFalse: split `hc` into the guard's label and the two branch checks:          R15
     the two guards agree: `have hbe := expr_ni …`                                  have
     same branch: the IH, as in seq:                                            R16, rw [h], R18
     other branch: move `hb` to the second memory with `hbe`, then contradiction. The
     `= 0` fact goes first in `absurd`, so the order flips: `hb₂` first when the first run
     took the branch, `hb` first when the second run did:                             R10, R17
  8. whileFalse, whileTrue: as ifTrue/ifFalse. In whileTrue/whileTrue the IH for the loop
     needs `CT Γ (Com.while b c)` again, but `obtain` used up `hc`: rebuild it from its
     two halves:                                                                           R18
-/
-- MILESTONE (optional: change or delete)
theorem trace_eq (T : Int → Int) (cached : Int → Bool) (Γ : String → Lbl) (s₁ s₂ t₁ t₂ : Mem)
    (c : Com) (tr₁ tr₂ : List Obs) (cyc₁ cyc₂ : Nat) (hc : CT Γ c) (hs : lowEq Γ s₁ s₂)
    (h₁ : Exec T cached c s₁ t₁ tr₁ cyc₁) (h₂ : Exec T cached c s₂ t₂ tr₂ cyc₂) :
    tr₁ = tr₂ ∧ lowEq Γ t₁ t₂ := by
  -- WHY: in seq and whileTrue the IHs are used at the middle memories, not at `s₂`/`t₂`.
  induction h₁ generalizing s₂ t₂ tr₂ cyc₂ with
  | skip s =>
    cases h₂
    exact ⟨rfl, hs⟩
  | assign x e s =>
    cases h₂
    exact ⟨rfl, upd_lowEq Γ _ _ x _ _ (fun hx => expr_ni Γ s s₂ e (hc hx) hs) hs⟩
  | load x e s =>
    cases h₂
    rw [expr_ni Γ s s₂ e hc hs]
    exact ⟨rfl, upd_lowEq Γ _ _ x _ _ (fun _ => rfl) hs⟩
  | seq c d s u t trc trd nc nd hc₁ hd₁ ihc ihd =>
    obtain ⟨hcc, hcd⟩ := hc
    cases h₂ with
    | seq _ _ _ u₂ _ trc₂ trd₂ nc₂ nd₂ hc₂ hd₂ =>
      obtain ⟨htc, hu⟩ := ihc _ _ _ _ hcc hs hc₂
      obtain ⟨htd, ht⟩ := ihd _ _ _ _ hcd hu hd₂
      rw [htc, htd]
      exact ⟨rfl, ht⟩
  | ifTrue b c d s t tr n hb hc₁ ih =>
    obtain ⟨hbl, hcc, hcd⟩ := hc
    have hbe := expr_ni Γ s s₂ b hbl hs
    cases h₂ with
    | ifTrue _ _ _ _ _ tr₂ n₂ hb₂ hc₂ =>
      obtain ⟨htr, ht⟩ := ih _ _ _ _ hcc hs hc₂
      rw [htr]
      exact ⟨rfl, ht⟩
    | ifFalse _ _ _ _ _ tr₂ n₂ hb₂ hd₂ =>
      rw [hbe] at hb
      exact absurd hb₂ hb
  | ifFalse b c d s t tr n hb hd₁ ih =>
    obtain ⟨hbl, hcc, hcd⟩ := hc
    have hbe := expr_ni Γ s s₂ b hbl hs
    cases h₂ with
    | ifTrue _ _ _ _ _ tr₂ n₂ hb₂ hc₂ =>
      rw [hbe] at hb
      exact absurd hb hb₂
    | ifFalse _ _ _ _ _ tr₂ n₂ hb₂ hd₂ =>
      obtain ⟨htr, ht⟩ := ih _ _ _ _ hcd hs hd₂
      rw [htr]
      exact ⟨rfl, ht⟩
  | whileFalse b c s hb =>
    obtain ⟨hbl, hcc⟩ := hc
    have hbe := expr_ni Γ s s₂ b hbl hs
    cases h₂ with
    | whileFalse _ _ _ hb₂ =>
      exact ⟨rfl, hs⟩
    | whileTrue _ _ _ u₂ _ trc₂ trw₂ nc₂ nw₂ hb₂ hc₂ hw₂ =>
      rw [hbe] at hb
      exact absurd hb hb₂
  | whileTrue b c s u t trc trw nc nw hb hc₁ hw₁ ihc ihw =>
    obtain ⟨hbl, hcc⟩ := hc
    have hbe := expr_ni Γ s s₂ b hbl hs
    cases h₂ with
    | whileFalse _ _ _ hb₂ =>
      rw [hbe] at hb
      exact absurd hb₂ hb
    | whileTrue _ _ _ u₂ _ trc₂ trw₂ nc₂ nw₂ hb₂ hc₂ hw₂ =>
      obtain ⟨htc, hu⟩ := ihc _ _ _ _ hcc hs hc₂
      -- WHY: `obtain` used up `hc`; the loop's IH needs `CT Γ (Com.while b c)` rebuilt.
      obtain ⟨htw, ht⟩ := ihw _ _ _ _ ⟨hbl, hcc⟩ hu hw₂
      rw [htc, htw]
      exact ⟨rfl, ht⟩

/- SKELETON · ct_secure   (milestones first: `trace_eq`, `cycles_of_trace`)
  1. Split `trace_eq`'s conclusion (fed all its arguments) into `htr` and `ht`:              R15
  2. Two of the three conjuncts are `htr` and `ht`:                          refine ⟨htr, ?_, ht⟩
  3. The cycles: rewrite each count with `cycles_of_trace` (fed its run), then with `htr`:
                                                                                         rw [h]
-/
-- BEGIN SPEC
theorem ct_secure (T : Int → Int) (cached : Int → Bool) (Γ : String → Lbl) (s₁ s₂ t₁ t₂ : Mem)
    (c : Com) (tr₁ tr₂ : List Obs) (cyc₁ cyc₂ : Nat) (hc : CT Γ c) (hs : lowEq Γ s₁ s₂)
    (h₁ : Exec T cached c s₁ t₁ tr₁ cyc₁) (h₂ : Exec T cached c s₂ t₂ tr₂ cyc₂) :
    tr₁ = tr₂ ∧ cyc₁ = cyc₂ ∧ lowEq Γ t₁ t₂ :=
-- END SPEC
  by
    obtain ⟨htr, ht⟩ := trace_eq T cached Γ s₁ s₂ t₁ t₂ c tr₁ tr₂ cyc₁ cyc₂ hc hs h₁ h₂
    refine ⟨htr, ?_, ht⟩
    rw [cycles_of_trace T cached c s₁ t₁ tr₁ cyc₁ h₁, cycles_of_trace T cached c s₂ t₂ tr₂ cyc₂ h₂, htr]

/- SKELETON · sbox_leaks
  1. Two memories that differ only at the secret: all zeros, and all zeros with `"h"` set
     to 1. Write `_` for the final memories, traces and counts: the runs fix them. Give
     both runs as `Exec.load` terms, and `?_` for the three remaining facts, all in one
     `refine`:                                                                         R19, R20
  2. Each `lowEq`: open it and split on `y = "h"`:                                       R6, R7
       y = "h": move `hy` to `"h"`; `Γ₀ "h"` computes to `high`, so `hy` is impossible:  R10, R21
       otherwise both `upd`s return the old value:                                           R9
  3. The two cycle counts are concrete (`1` and `10`): let Lean evaluate:                decide
-/
-- BEGIN SPEC
theorem sbox_leaks (T : Int → Int) : ∃ (s₁ s₂ t₁ t₂ : Mem) (tr₁ tr₂ : List Obs) (cyc₁ cyc₂ : Nat),
    lowEq Γ₀ s₁ s₂ ∧ Exec T cached₀ sbox s₁ t₁ tr₁ cyc₁ ∧ Exec T cached₀ sbox s₂ t₂ tr₂ cyc₂ ∧
    lowEq Γ₀ t₁ t₂ ∧ cyc₁ ≠ cyc₂ :=
-- END SPEC
  by
    refine ⟨fun _ => 0, upd (fun _ => 0) "h" 1, _, _, _, _, _, _, ?_,
      Exec.load "h" (.var "h") _, Exec.load "h" (.var "h") _, ?_, ?_⟩
    · intro y hy
      by_cases h : y = "h"
      · rw [h] at hy
        cases hy
      · simp only [upd, if_neg h]
    · intro y hy
      by_cases h : y = "h"
      · rw [h] at hy
        cases hy
      · simp only [upd, if_neg h]
    · decide

end H150

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove the milestones in order. `cost_append` is a list induction, `cycles_of_trace` a rule
    induction on one run, `upd_lowEq` is M250's `assign_ni` with the values abstracted. `trace_eq`
    is the real work: induct on the first run and take the second apart in every case. Because
    `CT` forces low guards, both runs always take the same branch, so no confinement lemma is needed.
    `ct_secure` is then three lines.
H2. `trace_eq`: `induction h₁ generalizing s₂ t₂ tr₂ cyc₂ with`, then `cases h₂ with` inside each
    case. An IH takes the four generalized values first: `ihc _ _ _ _ hcc hs hc₂`. For a guard:
    `have hbe := expr_ni Γ s s₂ b hbl hs`; a mismatched branch closes with
    `rw [hbe] at hb; exact absurd hb₂ hb` (or `absurd hb hb₂`, by which side has the `≠`).
    `sbox_leaks`: `refine ⟨fun _ => 0, upd (fun _ => 0) "h" 1, _, _, _, _, _, _, ?_, Exec.load …, Exec.load …, ?_, ?_⟩`.
H3. The seq case of `trace_eq`:
      `| seq c d s u t trc trd nc nd hc₁ hd₁ ihc ihd =>
          obtain ⟨hcc, hcd⟩ := hc
          cases h₂ with
          | seq _ _ _ u₂ _ trc₂ trd₂ nc₂ nd₂ hc₂ hd₂ =>
            obtain ⟨htc, hu⟩ := ihc _ _ _ _ hcc hs hc₂
            obtain ⟨htd, ht⟩ := ihd _ _ _ _ hcd hu hd₂
            rw [htc, htd]
            exact ⟨rfl, ht⟩`
    In whileTrue/whileTrue, the loop's IH is fed `⟨hbl, hcc⟩` for `CT Γ (Com.while b c)`.
    `ct_secure`: `rw [cycles_of_trace T cached c s₁ t₁ tr₁ cyc₁ h₁, cycles_of_trace … h₂, htr]`.
-/
