/- M252 | Bell-LaPadula: no read up, no write down | 15-20 min | inductive predicate, induction on a derivation, state-machine invariant, cases, by_cases, if-then-else, List.mem_cons, List.mem_filter, PartialOrder, le_trans, information flow, mathlib
GOAL
  Bell-LaPadula: levels `L` are partially ordered by `≤` ("at most as secret as"); subject `s` has clearance
  `clr s`, object `o` has class `cls o`. A state `b` lists the open accesses `(s, o, m)`, `m` = `read` | `write`.
  `step` runs a request: `get s o m` adds the access only if `granted` (read: `cls o ≤ clr s`, no read up; write:
  `clr s ≤ cls o`, no write down), `release s o m` removes it. `Reach b`: `b` is reachable from `[]`. Prove
  `reach_secure` (reachable states satisfy `SimpleSecurity` and `StarProperty`) and `no_downward_flow`.

BANNED: grind, try?, simp_all, aesop

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Order.Basic

namespace M252

-- BEGIN SPEC
variable {S O L : Type} [PartialOrder L] [DecidableLE L] [DecidableEq S] [DecidableEq O]

inductive Mode where
  | read | write
  deriving DecidableEq

/-- The access rule: read only down (or across), write only up (or across). -/
def granted (clr : S → L) (cls : O → L) (s : S) (o : O) : Mode → Prop
  | .read => cls o ≤ clr s
  | .write => clr s ≤ cls o

instance grantedDecidable (clr : S → L) (cls : O → L) (s : S) (o : O) (m : Mode) :
    Decidable (granted clr cls s o m) :=
  match m with
  | .read => inferInstanceAs (Decidable (cls o ≤ clr s))
  | .write => inferInstanceAs (Decidable (clr s ≤ cls o))

inductive Op (S O : Type) where
  | get (s : S) (o : O) (m : Mode)
  | release (s : S) (o : O) (m : Mode)

/-- One request to the reference monitor. -/
def step (clr : S → L) (cls : O → L) : Op S O → List (S × O × Mode) → List (S × O × Mode)
  | .get s o m, b => if granted clr cls s o m then (s, o, m) :: b else b
  | .release s o m, b => b.filter (fun t => t ≠ (s, o, m))

/-- The states reachable from no open accesses. -/
inductive Reach (clr : S → L) (cls : O → L) : List (S × O × Mode) → Prop
  | init : Reach clr cls []
  | next (op : Op S O) (b : List (S × O × Mode)) :
      Reach clr cls b → Reach clr cls (step clr cls op b)

/-- Simple security: no open read access reads up. -/
def SimpleSecurity (clr : S → L) (cls : O → L) (b : List (S × O × Mode)) : Prop :=
  ∀ s o, (s, o, Mode.read) ∈ b → cls o ≤ clr s

/-- The *-property: no open write access writes down. -/
def StarProperty (clr : S → L) (cls : O → L) (b : List (S × O × Mode)) : Prop :=
  ∀ s o, (s, o, Mode.write) ∈ b → clr s ≤ cls o
-- END SPEC

/- SKELETON · reach_secure
  1. Induct on the derivation `hb`, NOT on the list `b`: one goal per `Reach` rule. In
     `next op b hb ih`, `ih` is the invariant for the state BEFORE the step:                  R1
  2. init: split the `∧`, open each property; `h : … ∈ []` is impossible:           constructor, R2, R3
  3. next: `step` only computes on a concrete request, so split `op` first:                   R4
  4. get s o m: is the request granted? Split on `granted clr cls s o m`:                     R5
     granted: compute `step`, taking the `then` branch: the state is `(s, o, m) :: b`:        R6
       split the `∧`, open each property with fresh names `s' o' h`:                constructor, R2
       a member of a cons is the new triple or an old one; split the `∨`:                     R7 → R8
       new triple: the triple equation gives `s' = s`, `o' = o` and fixes `m`
         (`subst` fails on it), and then `hg` already says the goal:                         R9 → R10
       old triple: the matching half of `ih` (`.1` or `.2`) applies:                          R11
     denied: compute `step`, taking the `else` branch; the state is unchanged:        R12, exact ih
  5. release s o m: compute `step` to a `List.filter`; split and open as in 4:     R13, constructor, R2
       a member of the filtered list is a member of `b`, then as in 4:                        R14 → R11
-/
-- BEGIN SPEC
theorem reach_secure (clr : S → L) (cls : O → L) (b : List (S × O × Mode))
    (hb : Reach clr cls b) : SimpleSecurity clr cls b ∧ StarProperty clr cls b :=
-- END SPEC
  by
    induction hb with
    | init =>
      constructor
      · intro s o h
        cases h
      · intro s o h
        cases h
    | next op b hb ih =>
      cases op with
      | get s o m =>
        by_cases hg : granted clr cls s o m
        · simp only [step, if_pos hg]
          constructor
          · intro s' o' h
            rw [List.mem_cons] at h
            rcases h with h | h
            · -- WHY: `subst h` fails: the equation is between triples, not `variable = term`.
              cases h
              exact hg
            · exact ih.1 s' o' h
          · intro s' o' h
            rw [List.mem_cons] at h
            rcases h with h | h
            · cases h
              exact hg
            · exact ih.2 s' o' h
        · simp only [step, if_neg hg]
          exact ih
      | release s o m =>
        simp only [step]
        constructor
        · intro s' o' h
          rw [List.mem_filter] at h
          exact ih.1 s' o' h.1
        · intro s' o' h
          rw [List.mem_filter] at h
          exact ih.2 s' o' h.1

/- SKELETON · no_downward_flow
  1. Apply `reach_secure` to `hb` and split the pair, naming the halves `hss`, `hstar`:         R15
  2. Chain the two links: `hss s o₁ h₁ : cls o₁ ≤ clr s` and `hstar s o₂ h₂ : clr s ≤ cls o₂`.
     `le_trans` takes the LEFT link (`cls o₁ ≤ …`) first:                                      R16
-/
-- BEGIN SPEC
theorem no_downward_flow (clr : S → L) (cls : O → L) (b : List (S × O × Mode))
    (hb : Reach clr cls b) (s : S) (o₁ o₂ : O) (h₁ : (s, o₁, Mode.read) ∈ b)
    (h₂ : (s, o₂, Mode.write) ∈ b) : cls o₁ ≤ cls o₂ :=
-- END SPEC
  by
    obtain ⟨hss, hstar⟩ := reach_secure clr cls b hb
    exact le_trans (hss s o₁ h₁) (hstar s o₂ h₂)

end M252

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `reach_secure` is a state-machine invariant: induct on how `b` was reached (`hb`, R1) and show that
    each request keeps both properties. Only a granted `get` adds a triple, and `granted` is exactly
    the property that triple needs. `no_downward_flow` needs no induction: `reach_secure`, then `≤` is
    transitive.
H2. `induction hb with | init => … | next op b hb ih => …`, then `cases op with | get s o m => …
    | release s o m => …`. In `get`: `by_cases hg : granted clr cls s o m`, then
    `simp only [step, if_pos hg]` or `simp only [step, if_neg hg]`. In `release`: `simp only [step]`,
    then `rw [List.mem_filter] at h`. Open each property with `intro s' o' h`.
H3. One half of the granted case:
      `intro s' o' h
       rw [List.mem_cons] at h
       rcases h with h | h
       · cases h
         exact hg
       · exact ih.1 s' o' h`
    and the corollary: `exact le_trans (hss s o₁ h₁) (hstar s o₂ h₂)`.
-/
