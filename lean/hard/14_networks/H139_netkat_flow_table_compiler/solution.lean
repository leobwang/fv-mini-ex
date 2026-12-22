/- H139 | Compiling conditional forwarding to a first-match flow table | 45-75 min | networks, NetKAT, OpenFlow, compiler correctness, structural induction, firstMatch over append, Option.or, Decidable instance, Function.update, mathlib
GOAL
  A network switch forwards packets with a flow table: a list of rules, tried in order. An operator
  would rather write nested if-then-else. Write the compiler from the second form to the first.
  A packet `pk` is a record of header fields: `pk f` is the number stored in field `f`. The policies are
  the deterministic (one packet in, at most one out) part of the network language NetKAT:
    `drop` throws the packet away,
    `act ms` sends the packet on after the writes `ms`, a list of pairs (field, new value),
    `ite f v p q` behaves like `p` if field `f` holds `v`, and like `q` otherwise.
  `eval p pk` is the packet that `p` sends on, `none` if there is none.
  A rule has a pattern `pat`, a list of pairs (field, value) that must ALL hold for the packet, and an
  action: `none` drops the packet, `some ms` does the writes `ms`. The first rule that matches decides
  alone; a packet that matches no rule is dropped. `lookup tbl pk` is the packet that table `tbl` sends on.
  This is a named subset of OpenFlow: a rule tests some fields for exact values and ignores the others (no
  masks or prefixes, no "field is not v"); one table, priority = position in the list, no counters, ports
  or groups.
  Write `compile`, prove that `compile p` and `p` treat every packet alike, and prove that the table is
  small: at most one rule per node of the policy (`size p` counts the nodes).

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H139

-- BEGIN SPEC
/-- A packet: the value of every header field. `F` is the type of field names. -/
abbrev Packet (F : Type) := F → ℕ

/-- Forwarding policies. -/
inductive Pol (F : Type) where
  | drop
  | act (mods : List (F × ℕ))
  | ite (f : F) (v : ℕ) (p q : Pol F)

/-- The number of nodes of a policy. -/
def size {F : Type} : Pol F → ℕ
  | .drop => 1
  | .act _ => 1
  | .ite _ _ p q => size p + size q + 1

/-- Do the writes `ms` from left to right. -/
def applyMods {F : Type} [DecidableEq F] (ms : List (F × ℕ)) (pk : Packet F) : Packet F :=
  ms.foldl (fun x fv => Function.update x fv.1 fv.2) pk

/-- What a policy does to a packet. `none` means dropped. -/
def eval {F : Type} [DecidableEq F] : Pol F → Packet F → Option (Packet F)
  | .drop, _ => none
  | .act ms, pk => some (applyMods ms pk)
  | .ite f v p q, pk => if pk f = v then eval p pk else eval q pk

/-- One line of a flow table: all tests in `pat` must hold; `action = none` means drop. -/
structure Rule (F : Type) where
  pat : List (F × ℕ)
  action : Option (List (F × ℕ))

/-- Every test of the pattern holds for the packet. The empty pattern matches every packet. -/
def Matches {F : Type} (pat : List (F × ℕ)) (pk : Packet F) : Prop :=
  ∀ fv ∈ pat, pk fv.1 = fv.2

/-- `Matches` can be checked by running down the list, so it may stand in an `if`. -/
instance decMatches {F : Type} (pat : List (F × ℕ)) (pk : Packet F) : Decidable (Matches pat pk) :=
  inferInstanceAs (Decidable (∀ fv ∈ pat, pk fv.1 = fv.2))

/-- The first rule, in list order, whose pattern matches. -/
def firstMatch {F : Type} : List (Rule F) → Packet F → Option (Rule F)
  | [], _ => none
  | r :: tbl, pk => if Matches r.pat pk then some r else firstMatch tbl pk

/-- What a flow table does to a packet: the action of the first match, or drop. -/
def lookup {F : Type} [DecidableEq F] (tbl : List (Rule F)) (pk : Packet F) : Option (Packet F) :=
  match firstMatch tbl pk with
  | none => none
  | some r => r.action.map fun ms => applyMods ms pk
-- END SPEC

/-- `r` with one more test in front of its pattern: field `f` must hold `v`. For use in `compile`
(optional: change or delete). -/
def guardRule {F : Type} (f : F) (v : ℕ) (r : Rule F) : Rule F := { r with pat := (f, v) :: r.pat }

/- SKELETON · compile
  Replace the line `| _ => sorry` by one line per policy.                          R1
  1. drop, act: at most one rule each. Which pattern matches every packet?         R2
  2. ite: build one list from `compile p` and `compile q`. Answer three questions:
       a. Which packets may the rules of `p` catch? `guardRule` on every rule.     R3
       b. The rules of `q` cannot say "field f is NOT v". What makes that harmless?
       c. A packet has `pk f = v`, but no rule of `p` matches it. What must happen
          to it, and what does your table do? You may add a rule.                  R2, R3
  Test before you prove. Put these below `compile`:
       #eval lookup (compile (F := Fin 2) (.ite 0 7 .drop (.act [(1, 5)]))) ![7, 1]
       #eval lookup (compile (F := Fin 2) (.ite 0 7 .drop (.act [(1, 5)]))) ![8, 1]
     They must print `none` and `some ![8, 5]`. (`Fin 2`: the fields are 0 and 1;
     `![7, 1]` is the packet with 7 in field 0 and 1 in field 1.)
-/
-- BEGIN SPEC
/-- The compiler. It sees the policy only, never a packet. -/
def compile {F : Type} : Pol F → List (Rule F)
-- END SPEC
  | .drop => []
  | .act ms => [⟨[], some ms⟩]
  -- WHY: the middle rule. Without it, a packet with `pk f = v` that `p` drops falls through to q's rules.
  | .ite f v p q => (compile p).map (guardRule f v) ++ ⟨[(f, v)], none⟩ :: compile q

/- SKELETON · matches_cons   (milestone 1: used by milestone 3)
  1. Replace `Matches` by its definition, on both sides:                           R4
  2. "for all of (f, v) :: pat" → "for (f, v), and for all of pat":                R5
-/
-- MILESTONE (optional: change or delete)
theorem matches_cons {F : Type} (f : F) (v : ℕ) (pat : List (F × ℕ)) (pk : Packet F) :
    Matches ((f, v) :: pat) pk ↔ pk f = v ∧ Matches pat pk := by
  simp only [Matches]
  rw [List.forall_mem_cons]

/- SKELETON · firstMatch_append   (milestone 2: used by compile_correct)
  `o₁.or o₂` is `o₁` if that is a `some`, and `o₂` otherwise.
  1. Induction on `t₁`. nil: both sides compute to the same thing:                 R6, `rfl`
  2. cons: move the first rule out of the `++`, unfold, use `ih`:                  R7 → R8
       checkpoint:
         ⊢ (if Matches r.pat pk then some r else (firstMatch t pk).or (firstMatch t₂ pk)) =
             (if Matches r.pat pk then some r else firstMatch t pk).or (firstMatch t₂ pk)
  3. Split on the `if`. Each case is one computation step of `Option.or`:          R9 → R10
-/
-- MILESTONE (optional: change or delete)
theorem firstMatch_append {F : Type} (t₁ t₂ : List (Rule F)) (pk : Packet F) :
    firstMatch (t₁ ++ t₂) pk = (firstMatch t₁ pk).or (firstMatch t₂ pk) := by
  induction t₁ with
  | nil => rfl
  | cons r t ih =>
    rw [List.cons_append]
    simp only [firstMatch, ih]
    split_ifs
    · rfl
    · rfl

/- SKELETON · firstMatch_guard   (milestone 3: used by compile_correct)
  1. Induction on `tbl`. nil: `simp` with `firstMatch`:                            R6
  2. cons: move the first rule out of the `map`, unfold `firstMatch`, use `ih`:    R11 → R8
     Leave `guardRule` folded.
       checkpoint:
         ⊢ (if Matches (guardRule f v r).pat pk then some (guardRule f v r)
             else if pk f = v then Option.map (guardRule f v) (firstMatch t pk) else none) =
             if pk f = v then Option.map (guardRule f v) (if Matches r.pat pk then some r else firstMatch t pk)
             else none
  3. Milestone 1 for this rule, as a fact:                                         R12
       hg : Matches (guardRule f v r).pat pk ↔ pk f = v ∧ Matches r.pat pk
  4. Cases on `pk f = v`; if it holds, cases on `Matches r.pat pk`:                R13
     In each case `simp` with `hg` and the case facts:                             R14
-/
-- MILESTONE (optional: change or delete)
theorem firstMatch_guard {F : Type} (f : F) (v : ℕ) (tbl : List (Rule F)) (pk : Packet F) :
    firstMatch (tbl.map (guardRule f v)) pk =
      if pk f = v then (firstMatch tbl pk).map (guardRule f v) else none := by
  induction tbl with
  | nil => simp [firstMatch]
  | cons r t ih =>
    rw [List.map_cons]
    simp only [firstMatch, ih]
    have hg : Matches (guardRule f v r).pat pk ↔ pk f = v ∧ Matches r.pat pk :=
      matches_cons f v r.pat pk
    by_cases h : pk f = v
    · by_cases hr : Matches r.pat pk
      · simp [hg, h, hr]
      · simp [hg, h, hr]
    · simp [hg, h]

/- SKELETON · compile_correct
  Replace the `sorry` by `by` and indented tactics (the same holds for compile_size).
  1. Induction on `p`. drop, act: both sides compute to the same thing:            R6, `rfl`
  2. ite: unfold `eval` ONLY, and turn `eval p pk`, `eval q pk` back into lookups:  R15
       checkpoint:
         ⊢ lookup (compile (Pol.ite f v p q)) pk =
             if pk f = v then lookup (compile p) pk else lookup (compile q) pk
  3. Unfold `compile`, `lookup`, `firstMatch`; milestones 2 and 3 take the big
     table apart:                                                                  R8
     Now everything is about `firstMatch (compile p) pk`, `firstMatch (compile q) pk`
     and the test `pk f = v`.
  4. Cases on `pk f = v`:                                                          R13
       it fails: `simp` with the case fact and `Matches`. Only q's rules are left  R14
       it holds: cases on the value of `firstMatch (compile p) pk`:                R16
         none     question c of the `compile` skeleton. `simp` as above            R14, R17
         some r   the same action on both sides. `simp`, with `guardRule`          R14, R17
-/
-- BEGIN SPEC
theorem compile_correct {F : Type} [DecidableEq F] (p : Pol F) (pk : Packet F) :
    lookup (compile p) pk = eval p pk :=
-- END SPEC
  by
  induction p with
  | drop => rfl
  | act ms => rfl
  | ite f v p q ihp ihq =>
    simp only [eval, ← ihp, ← ihq]
    simp only [compile, lookup, firstMatch_append, firstMatch_guard, firstMatch]
    by_cases h : pk f = v
    · cases hp : firstMatch (compile p) pk with
      | none => simp [h, Matches]
      | some r => simp [h, guardRule]
    · simp [h, Matches]

/- SKELETON · compile_size
  1. Induction on `p`. drop, act: `simp` with the two definitions:                 R6
  2. ite: unfold, and turn the length of the big list into a sum:                  R18
  3. Linear arithmetic with the two induction hypotheses:                          `omega`
-/
-- BEGIN SPEC
theorem compile_size {F : Type} (p : Pol F) : (compile p).length ≤ size p :=
-- END SPEC
  by
  induction p with
  | drop => simp [compile, size]
  | act ms => simp [compile, size]
  | ite f v p q ihp ihq =>
    simp only [compile, size, List.length_append, List.length_map, List.length_cons]
    omega

end H139

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. First match wins, so order does the work of "not". Once every packet with `pk f = v` has been caught by an
    earlier rule, the rules of `q` see only packets with `pk f ≠ v`. So make sure that every packet with
    `pk f = v` really is caught, also when the policy `p` drops it.
H2. The table of `ite f v p q` has three parts, in this order: the rules of `compile p`, each with the extra test
    (R3); one rule that drops everything with `pk f = v`; the rules of `compile q`, unchanged.
    For the proofs: one lemma per list operation (`++`, `map`), each by induction on the list (R6–R12). Then
    `compile_correct` needs no induction on a table, only on the policy, and two case splits (R13, R16).
H3. The `ite` line of `compile`:
      `| .ite f v p q => (compile p).map (guardRule f v) ++ ⟨[(f, v)], none⟩ :: compile q`
    In `compile_correct`, use the hypotheses backwards before you unfold `compile`: `simp only [eval, ← ihp, ← ihq]`
    (R15). Milestones 2 and 3 are rewrite rules for the `simp only` after it.
-/
