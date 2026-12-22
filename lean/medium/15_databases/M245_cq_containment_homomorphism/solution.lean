/- M245 | Conjunctive-query containment via homomorphisms (Chandra–Merlin) | 10-15 min | conjunctive queries, query containment, canonical database, homomorphism, decide, mathlib
GOAL
  A *conjunctive query* (CQ) such as `Q(x₀, x₂) :- E(x₀, x₁), E(x₁, x₂)` joins copies of one stored
  two-column table `E`. Each `E(xᵢ, xⱼ)` is an *atom*; the list of atoms is the *body*, and
  `(x₀, x₂)` is the *head*. A *valuation* gives every variable a value; if it turns every atom into a
  row of `E`, the values of the head variables are an answer. `Q₁` is *contained* in `Q₂` when, on
  every database (here `E` may be any set of rows, finite or infinite), each answer of `Q₁` is an
  answer of `Q₂`. A *homomorphism* from `Q₂` to `Q₁` maps the variables of `Q₂` to variables of `Q₁`
  so that atoms land on atoms and the head on the head.
  Prove the Chandra–Merlin theorem: `Q₁` is contained in `Q₂` iff there is a homomorphism from `Q₂`
  to `Q₁`. Then use it to settle containment for three concrete queries by a finite search.

GUIDE
  Entries R1–R10: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M245

-- BEGIN SPEC
-- A conjunctive query with variables x₀, …, x₍ₖ₋₁₎, named by their numbers in `Fin k`.
-- The atom `(i, j)` in `body` stands for E(xᵢ, xⱼ); the head is the pair of variables
-- `head 0`, `head 1`.
structure CQ (k : ℕ) where
  body : List (Fin k × Fin k)
  head : Fin 2 → Fin k

-- The answers of `Q` when the table E is the set of rows `D`, with values of any type `V`.
-- `ν` is the valuation; `ν ∘ Q.head` is the row `fun i => ν (Q.head i)`.
def ans {k : ℕ} {V : Type} (Q : CQ k) (D : Set (V × V)) : Set (Fin 2 → V) :=
  {t | ∃ ν : Fin k → V, (∀ a ∈ Q.body, (ν a.1, ν a.2) ∈ D) ∧ t = ν ∘ Q.head}

-- `Q₁` is contained in `Q₂`: for every type of values and every database over it,
-- all answers of `Q₁` are answers of `Q₂`.
def Contained {k₁ k₂ : ℕ} (Q₁ : CQ k₁) (Q₂ : CQ k₂) : Prop :=
  ∀ (V : Type) (D : Set (V × V)), ans Q₁ D ⊆ ans Q₂ D

-- `θ` is a homomorphism from `Q₂` to `Q₁`: atoms go to atoms, the head goes to the head.
def IsHom {k₁ k₂ : ℕ} (Q₂ : CQ k₂) (Q₁ : CQ k₁) (θ : Fin k₂ → Fin k₁) : Prop :=
  (∀ a ∈ Q₂.body, (θ a.1, θ a.2) ∈ Q₁.body) ∧ θ ∘ Q₂.head = Q₁.head

-- For given queries and a given `θ`, Lean can compute whether `IsHom` holds. `decide` uses this.
instance decIsHom {k₁ k₂ : ℕ} (Q₂ : CQ k₂) (Q₁ : CQ k₁) (θ : Fin k₂ → Fin k₁) :
    Decidable (IsHom Q₂ Q₁ θ) := by
  unfold IsHom; infer_instance

-- Q(x₀, x₂) :- E(x₀, x₁), E(x₁, x₂), E(x₀, x₃), E(x₃, x₂): two steps, found twice.
def twoWays : CQ 4 := ⟨[(0, 1), (1, 2), (0, 3), (3, 2)], ![0, 2]⟩
-- Q(x₀, x₂) :- E(x₀, x₁), E(x₁, x₂): two steps.
def path : CQ 3 := ⟨[(0, 1), (1, 2)], ![0, 2]⟩
-- Q(x₀, x₁) :- E(x₀, x₁): one step.
def edge : CQ 2 := ⟨[(0, 1)], ![0, 1]⟩
-- END SPEC

/- SKELETON · contained_iff_hom
  1. Split the `↔`:                                                            R1
  First goal: containment gives a homomorphism.
  2. `h : Contained Q₁ Q₂` speaks about every database, so choose the one that knows most about Q₁:
     the *canonical database*. Its values are the variables of Q₁, its rows are the atoms of Q₁.
     Prove first that `Q₁.head` itself is an answer of Q₁ there. Which valuation works?
       hc : Q₁.head ∈ ans Q₁ <canonical database>                              R4
     With a valuation chosen, two goals are left: the atoms, and the head:     R2 → R6, R7
  3. Give `h` that type, that database and `hc`: `Q₁.head` is an answer of Q₂:  R3
  4. Open that answer. Its valuation maps variables of Q₂ to variables of Q₁:  R5
       checkpoint   θ : Fin k₂ → Fin k₁
                    hb : ∀ a ∈ Q₂.body, (θ a.1, θ a.2) ∈ {a | a ∈ Q₁.body}
                    hh : Q₁.head = θ ∘ Q₂.head
                    ⊢ ∃ θ, IsHom Q₂ Q₁ θ
  5. Assemble the homomorphism; one equation must be turned around:            R4, R6, R7
  Second goal: a homomorphism gives containment.
  6. Open the homomorphism, take a database and an answer of Q₁, open it too:  R5, R2
       checkpoint   hb : ∀ a ∈ Q₂.body, (θ a.1, θ a.2) ∈ Q₁.body
                    hh : θ ∘ Q₂.head = Q₁.head
                    hν : ∀ a ∈ Q₁.body, (ν a.1, ν a.2) ∈ D
                    ⊢ ν ∘ Q₁.head ∈ ans Q₂ D
  7. Find a valuation for Q₂: first to a variable of Q₁, then to its value:    R4
  8. Its atoms are rows of D: `hb`, then `hν`:                                 R2 → R6
  9. Its head is the answer: use `hh`, then compare compositions:              R7
       checkpoint   ⊢ ν ∘ Q₁.head = (ν ∘ θ) ∘ Q₂.head
-/
-- BEGIN SPEC
-- Chandra–Merlin: containment is the same as a homomorphism in the opposite direction.
theorem contained_iff_hom {k₁ k₂ : ℕ} (Q₁ : CQ k₁) (Q₂ : CQ k₂) :
    Contained Q₁ Q₂ ↔ ∃ θ : Fin k₂ → Fin k₁, IsHom Q₂ Q₁ θ :=
-- END SPEC
  by
    constructor
    · intro h
      -- WHY: over the canonical database, a valuation of `Q₂` is a map to the variables of `Q₁`.
      have hc : Q₁.head ∈ ans Q₁ {a | a ∈ Q₁.body} := ⟨id, fun a ha => ha, rfl⟩
      obtain ⟨θ, hb, hh⟩ := h (Fin k₁) _ hc
      exact ⟨θ, hb, hh.symm⟩
    · rintro ⟨θ, hb, hh⟩ V D t ⟨ν, hν, rfl⟩
      refine ⟨ν ∘ θ, ?_, ?_⟩
      · intro a ha
        exact hν _ (hb a ha)
      · rw [← hh]
        rfl

/- SKELETON · two_ways_equiv_path
  1. Split the `∧`:                                                            R1
  2. In each goal, turn containment into a homomorphism with your theorem:     R8
       checkpoint   ⊢ ∃ θ, IsHom path twoWays θ        (first goal)
                    ⊢ ∃ θ, IsHom twoWays path θ        (second goal)
  3. Give the map on paper, then as a vector; let Lean check it, or search:    R9, R10
-/
-- BEGIN SPEC
-- The two extra atoms of `twoWays` are redundant: the queries have the same answers everywhere.
theorem two_ways_equiv_path : Contained twoWays path ∧ Contained path twoWays :=
-- END SPEC
  by
    constructor
    · rw [contained_iff_hom]
      exact ⟨![0, 1, 2], by decide⟩
    · rw [contained_iff_hom]
      exact ⟨![0, 1, 2, 1], by decide⟩

/- SKELETON · path_not_in_edge
  1. Turn containment into a homomorphism, under the `¬`:                      R8
       checkpoint   ⊢ ¬∃ θ, IsHom edge path θ
  2. There are only 3 · 3 maps `Fin 2 → Fin 3`. Try them all:                  R9
-/
-- BEGIN SPEC
-- Some database has a two-step answer that is not a one-step answer.
theorem path_not_in_edge : ¬ Contained path edge :=
-- END SPEC
  by
    rw [contained_iff_hom]
    decide

end M245

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Containment to homomorphism: the hypothesis holds for every type `V`, so `V` may be `Fin k₁`, the
    variables of `Q₁` (R3). The valuation that makes `Q₁.head` an answer sends each variable to
    itself. Homomorphism to containment: compose the two maps.
H2. First goal: `have hc : Q₁.head ∈ ans Q₁ {a | a ∈ Q₁.body}` with the valuation `id` (R4), then open
    `h (Fin k₁) _ hc` (R3, R5). Second goal: `rintro ⟨θ, hb, hh⟩ V D t ⟨ν, hν, rfl⟩` (R5, R2), then the
    valuation `ν ∘ θ` (R4). The concrete queries: `rw [contained_iff_hom]` (R8), then `decide` (R9).
H3. `have hc : Q₁.head ∈ ans Q₁ {a | a ∈ Q₁.body} := ⟨id, fun a ha => ha, rfl⟩`, then
    `obtain ⟨θ, hb, hh⟩ := h (Fin k₁) _ hc` and `⟨θ, hb, hh.symm⟩`. Second goal: the atom `a` is
    `hν _ (hb a ha)`, and the head is `rw [← hh]; rfl`. The homomorphisms are `![0, 1, 2]` from `path`
    to `twoWays` and `![0, 1, 2, 1]` from `twoWays` to `path` (R10).
-/
