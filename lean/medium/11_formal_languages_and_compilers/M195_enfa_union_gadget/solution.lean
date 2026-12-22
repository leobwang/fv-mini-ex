/- M195 | Union of two ε-NFAs | 20 min | εNFA, IsPath, path induction, Sum, Set.image, Language, mathlib
GOAL
  An ε-NFA (nondeterministic finite automaton with ε-moves) is a graph on states. An edge carries a letter
  `some c`, or `none` for an ε-move, which reads nothing. It accepts a word (a list of letters) if a path from
  a state in `start` to one in `accept` spells the word, once every `none` is dropped. `union M₁ M₂` puts two
  ε-NFAs side by side: its states are `.inl s` for `s` in `M₁` and `.inr s` for `s` in `M₂`. Prove that the
  words it accepts (`accepts`) are the union, written `+`, of those that `M₁` and `M₂` accept.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Computability.EpsilonNFA
import Mathlib.Tactic

namespace M195

-- BEGIN SPEC
/-- `M₁` and `M₂` side by side: no edge leads from one part to the other. -/
def union {α σ₁ σ₂ : Type} (M₁ : εNFA α σ₁) (M₂ : εNFA α σ₂) : εNFA α (σ₁ ⊕ σ₂) where
  step
    | .inl s, a => Sum.inl '' M₁.step s a
    | .inr s, a => Sum.inr '' M₂.step s a
  start := Sum.inl '' M₁.start ∪ Sum.inr '' M₂.start
  accept := Sum.inl '' M₁.accept ∪ Sum.inr '' M₂.accept
-- END SPEC

/- SKELETON · union_accepts
  1. Before touching the languages, relate paths, for ALL states and labels, with four `have`s:
       lift₁ : a path of `M₁` is also a path of `union M₁ M₂`; between which states?
       inv₁  : a path of `union M₁ M₂` that starts in an `.inl` state; where does it end, and
               which path of `M₁` is it?
       lift₂, inv₂ : the same for `M₂` and `.inr` (copy the two proofs, change the names)
     a. lift₁: induction on the path of `M₁`, then rebuild it edge by edge:     R8 → R6, R7 (R10)
     b. inv₁: the path must start in a variable `p`, and "`p` is an `.inl` state" is an
        equation AFTER the path, as in W2. Induction on the path:               R8
          no edge: the path of `M₁` has no edge either                          R9, R6
          one more edge: `hstep` says which states can come after `p`           R9, R10
          use the induction hypothesis for that state, then add the edge        R11, R7
  2. Equality of languages → an `↔` for one word `w`; `w ∈ … + …` → an `∨`:     R1, R2
  3. Every `w ∈ ….accepts` → there is an accepting path:                        R3
  4. Left to right. Take the path apart, and split on where it starts:          R4, R5, R10
       inv₁ (or inv₂) says where it ends                                        R11
       that state is accepting in `union M₁ M₂`: two cases, one impossible.
       It is already tagged, so `rfl` fails in the pattern; name the equation   R5, R10, R12
       choose the side of the `∨`, and give the path                            R13
  5. Right to left. Two cases; lift the path:                                   R4, R13 with R10
-/
-- BEGIN SPEC
theorem union_accepts {α σ₁ σ₂ : Type} (M₁ : εNFA α σ₁) (M₂ : εNFA α σ₂) :
    (union M₁ M₂).accepts = M₁.accepts + M₂.accepts :=
-- END SPEC
  by
    have lift₁ : ∀ s t x, M₁.IsPath s t x → (union M₁ M₂).IsPath (.inl s) (.inl t) x := by
      intro s t x h
      induction h with
      | nil s => exact .nil _
      | cons t s u a x hstep _ ih => exact .cons _ _ _ _ _ ⟨t, hstep, rfl⟩ ih
    have lift₂ : ∀ s t x, M₂.IsPath s t x → (union M₁ M₂).IsPath (.inr s) (.inr t) x := by
      intro s t x h
      induction h with
      | nil s => exact .nil _
      | cons t s u a x hstep _ ih => exact .cons _ _ _ _ _ ⟨t, hstep, rfl⟩ ih
    -- WHY: `induction` needs a variable as the start state, so `p = .inl s` is a separate equation.
    have inv₁ : ∀ p q x, (union M₁ M₂).IsPath p q x →
        ∀ s, p = .inl s → ∃ t, q = .inl t ∧ M₁.IsPath s t x := by
      intro p q x h
      induction h with
      | nil p =>
        rintro s rfl
        exact ⟨s, rfl, .nil _⟩
      | cons r p q a x hstep _ ih =>
        rintro s rfl
        obtain ⟨s', hs', rfl⟩ := hstep
        obtain ⟨t, rfl, ht⟩ := ih s' rfl
        exact ⟨t, rfl, .cons _ _ _ _ _ hs' ht⟩
    have inv₂ : ∀ p q x, (union M₁ M₂).IsPath p q x →
        ∀ s, p = .inr s → ∃ t, q = .inr t ∧ M₂.IsPath s t x := by
      intro p q x h
      induction h with
      | nil p =>
        rintro s rfl
        exact ⟨s, rfl, .nil _⟩
      | cons r p q a x hstep _ ih =>
        rintro s rfl
        obtain ⟨s', hs', rfl⟩ := hstep
        obtain ⟨t, rfl, ht⟩ := ih s' rfl
        exact ⟨t, rfl, .cons _ _ _ _ _ hs' ht⟩
    ext w
    rw [Language.mem_add]
    simp only [εNFA.mem_accepts_iff_exists_path]
    constructor
    · rintro ⟨p, q, x, hp, hq, hx, h⟩
      rcases hp with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · obtain ⟨t, rfl, ht⟩ := inv₁ _ _ _ h s rfl
        rcases hq with ⟨t', ht', e⟩ | ⟨t', ht', e⟩ <;> cases e
        exact .inl ⟨s, t, x, hs, ht', hx, ht⟩
      · obtain ⟨t, rfl, ht⟩ := inv₂ _ _ _ h s rfl
        rcases hq with ⟨t', ht', e⟩ | ⟨t', ht', e⟩ <;> cases e
        exact .inr ⟨s, t, x, hs, ht', hx, ht⟩
    · rintro (⟨s, t, x, hs, ht, hx, h⟩ | ⟨s, t, x, hs, ht, hx, h⟩)
      · exact ⟨.inl s, .inl t, x, .inl ⟨s, hs, rfl⟩, .inl ⟨t, ht, rfl⟩, hx, lift₁ _ _ _ h⟩
      · exact ⟨.inr s, .inr t, x, .inr ⟨s, hs, rfl⟩, .inr ⟨t, ht, rfl⟩, hx, lift₂ _ _ _ h⟩

end M195

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. No edge joins the two parts, so a path that starts in the `M₁` part stays there, and it is a path of
    `M₁` with every state wrapped in `.inl`. Prove that by induction on the path (R8). W2 in the guide
    shows how to state a fact about paths whose first state has a given form.
H2. The statements (and the same for `M₂`, `.inr`):
      lift₁ : ∀ s t x, M₁.IsPath s t x → (union M₁ M₂).IsPath (.inl s) (.inl t) x
      inv₁  : ∀ p q x, (union M₁ M₂).IsPath p q x →
                ∀ s, p = .inl s → ∃ t, q = .inl t ∧ M₁.IsPath s t x
    Then `ext w` (R1), `rw [Language.mem_add]` (R2), `simp only [εNFA.mem_accepts_iff_exists_path]` (R3).
H3. lift₁, one more edge: `exact .cons _ _ _ _ _ ⟨t, hstep, rfl⟩ ih`.
    inv₁, one more edge: `rintro s rfl`, `obtain ⟨s', hs', rfl⟩ := hstep`,
    `obtain ⟨t, rfl, ht⟩ := ih s' rfl`, `exact ⟨t, rfl, .cons _ _ _ _ _ hs' ht⟩`.
    Step 4, start in `.inl s`: `obtain ⟨t, rfl, ht⟩ := inv₁ _ _ _ h s rfl`, then
    `rcases hq with ⟨t', ht', e⟩ | ⟨t', ht', e⟩ <;> cases e`, then `exact .inl ⟨s, t, x, hs, ht', hx, ht⟩`
    (`cases e` has replaced `t'` by `t`, so now `ht' : t ∈ M₁.accept`).
-/
