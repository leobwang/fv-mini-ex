/- H117 | Thompson's construction: regex to ε-NFA | 1-2 h | εNFA, IsPath, RegularExpression, matches', Thompson's construction, types by recursion, Finite, path induction, isPath_append, reduceOption, Language.mem_mul, Kleene star, mathlib
GOAL
  A word is a list of letters, `List α`, and a language is a set of words. A regular expression `r` is
  syntax: a tree built from `zero` (no word), `epsilon` (only the empty word), `char c` (only the word
  `[c]`), `plus` (either), `comp` (first one, then the other) and `star` (any number of rounds).
  `r.matches'` is the language it describes.
  An ε-NFA (nondeterministic finite automaton with ε-moves) is a graph on states. An edge carries a letter
  `some c`, or `none` for an ε-move, which reads nothing. `M.accepts` is the set of words that some path from
  a state in `M.start` to a state in `M.accept` spells, once the `none` labels are dropped.
  Thompson's construction `thompson r` turns `r` into an ε-NFA, one small automaton (a gadget) per node of
  the tree. Its type of states `St r` is computed from `r` too. Prove
  (1) `St r` is finite;
  (2) `thompson r` accepts exactly the language of `r`.
  The gadget for `star` is a problem of its own (H118). Here (2) takes its theorem as the hypothesis `hstar`:
  for every ε-NFA `M`, `star M` accepts exactly the words of `M.accepts∗`, that is, any number of words that
  `M` accepts, joined one after the other.

BANNED: grind, try?

GUIDE
  Entries R1–R24: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Computability.EpsilonNFA
import Mathlib.Computability.RegularExpressions
import Mathlib.Tactic

open Computability

namespace H117

-- BEGIN SPEC
/-- The states of the automaton for a regular expression, by recursion on the expression. -/
def St {α : Type} : RegularExpression α → Type
  | .zero => Unit
  | .epsilon => Unit
  | .char _ => Bool
  | .plus P Q => St P ⊕ St Q
  | .comp P Q => St P ⊕ St Q
  | .star P => Option (St P)

/-- Two states and one edge, labelled `c`, from `false` to `true`. -/
def charA {α : Type} (c : α) : εNFA α Bool where
  step
    | false, some x => {t | x = c ∧ t = true}
    | _, _ => ∅
  start := {false}
  accept := {true}

/-- `M₁` and `M₂` side by side: no edge leads from one part to the other. -/
def union {α σ₁ σ₂ : Type} (M₁ : εNFA α σ₁) (M₂ : εNFA α σ₂) : εNFA α (σ₁ ⊕ σ₂) where
  step
    | .inl s, a => Sum.inl '' M₁.step s a
    | .inr s, a => Sum.inr '' M₂.step s a
  start := Sum.inl '' M₁.start ∪ Sum.inr '' M₂.start
  accept := Sum.inl '' M₁.accept ∪ Sum.inr '' M₂.accept

/-- `M₁`, then `M₂`: an ε-move leads from each accepting state of `M₁` to each start state of `M₂`. -/
def concat {α σ₁ σ₂ : Type} (M₁ : εNFA α σ₁) (M₂ : εNFA α σ₂) : εNFA α (σ₁ ⊕ σ₂) where
  step
    | .inl s, some c => Sum.inl '' M₁.step s (some c)
    | .inl s, none => Sum.inl '' M₁.step s none ∪ {t | s ∈ M₁.accept ∧ t ∈ Sum.inr '' M₂.start}
    | .inr s, a => Sum.inr '' M₂.step s a
  start := Sum.inl '' M₁.start
  accept := Sum.inr '' M₂.accept

/-- `M` in a loop through a new state `none`, the only start state and the only accepting state. -/
def star {α σ : Type} (M : εNFA α σ) : εNFA α (Option σ) where
  step
    | none, none => some '' M.start
    | none, some _ => ∅
    | some s, some c => some '' M.step s (some c)
    | some s, none => some '' M.step s none ∪ {t | s ∈ M.accept ∧ t = none}
  start := {none}
  accept := {none}

/-- Thompson's construction: one gadget for each constructor of the regular expression. -/
def thompson {α : Type} : (r : RegularExpression α) → εNFA α (St r)
  | .zero => (0 : εNFA α Unit)
  | .epsilon => (1 : εNFA α Unit)
  | .char c => charA c
  | .plus P Q => union (thompson P) (thompson Q)
  | .comp P Q => concat (thompson P) (thompson Q)
  | .star P => star (thompson P)
-- END SPEC

/- SKELETON · St_finite
  1. Induction on the tree `r`: one case per constructor, six in all                        R21
  2. In each case, say which type `St …` is. Lean does not look inside `St` by itself       R22
     Checkpoint (`plus`): `ihP : Finite (St P), ihQ : Finite (St Q) ⊢ Finite (St P ⊕ St Q)`
  3. Lean finds the proof, with the induction hypotheses                                    R23
-/
-- BEGIN SPEC
theorem St_finite {α : Type} (r : RegularExpression α) : Finite (St r) :=
-- END SPEC
  by
    induction r with
    | zero => change Finite Unit; infer_instance
    | epsilon => change Finite Unit; infer_instance
    | char c => change Finite Bool; infer_instance
    | plus P Q ihP ihQ => change Finite (St P ⊕ St Q); infer_instance
    | comp P Q ihP ihQ => change Finite (St P ⊕ St Q); infer_instance
    | star P ih => change Finite (Option (St P)); infer_instance

/- SKELETON · zero_one_accepts   (milestone 1: the gadgets for `zero` and `epsilon`)
  `0` is the automaton without start states, accepting states and edges. `1` has no edges either, but every
  state is a start state and accepting.
  1. One goal for each automaton                                                            constructor
  2. In both: language equation → an `↔` for one word; accepted → an accepting path         R1, R2
  3. `0`, left to right: which part of an accepting path does not exist?                    R3, R5
     `0`, right to left: no word is in the language `0`                                     R5
  4. `1`: the language `1` contains only the empty word                                     R6
     Left to right: take the path apart. Can it have an edge?                               R3, R11, R5
     Right to left: give the two states, the labels and the path                            R3, R4, R9
       `() ∈ εNFA.start 1` is no equation: the start states of `1` are all states, and
       so are the accepting states                                                          R24
-/
-- MILESTONE (optional: change or delete)
theorem zero_one_accepts {α : Type} :
    (0 : εNFA α Unit).accepts = 0 ∧ (1 : εNFA α Unit).accepts = 1 := by
  constructor
  · ext w
    simp only [εNFA.mem_accepts_iff_exists_path]
    constructor
    · rintro ⟨s, t, x, hs, ht, hx, h⟩
      exact hs.elim
    · intro h
      exact h.elim
  · ext w
    simp only [εNFA.mem_accepts_iff_exists_path]
    rw [Language.mem_one]
    constructor
    · rintro ⟨s, t, x, hs, ht, rfl, h⟩
      cases h with
      | nil s => rfl
      | cons t s u a x hstep hp => exact hstep.elim
    · rintro rfl
      exact ⟨(), (), [], trivial, trivial, rfl, .nil _⟩

/- SKELETON · charA_accepts   (milestone 2: the gadget for `char c`)
  1. As before: one word, an accepting path                                                 R1, R2
  2. Left to right. `s ∈ (charA c).start` is the equation `s = false`, so `rfl` in the
     pattern puts `false` for `s`; likewise `t` becomes `true`                              R3
     Checkpoint: `h : (charA c).IsPath false true x ⊢ x.reduceOption ∈ {[c]}`
  3. The path has a first edge, because `false` is not `true`                               R11
       its label is ε: there is no such edge                                                R19, R5
       its label is a letter `b`: `hstep` holds two equations                               R3
     Checkpoint: `hp : (charA b).IsPath true true x ⊢ (some b :: x).reduceOption ∈ {[b]}`
     Can the rest of the path have an edge?                                                 R11, R5
     If not, the goal is `[some b].reduceOption ∈ {[b]}`: an equation by definition         R6
  4. Right to left: `w ∈ {[c]}` is the equation `w = [c]`, so `rfl` in the pattern uses it  R6, R3
     Give the two states, the labels and the path                                           R4, R10, R9
       its edge, `true ∈ (charA c).step false (some c)`, is a pair of equations
-/
-- MILESTONE (optional: change or delete)
theorem charA_accepts {α : Type} (c : α) : (charA c).accepts = {[c]} := by
  ext w
  simp only [εNFA.mem_accepts_iff_exists_path]
  constructor
  · rintro ⟨s, t, x, rfl, rfl, rfl, h⟩
    cases h with
    | cons t s u a x hstep hp =>
      cases a with
      | none => exact hstep.elim
      | some b =>
        obtain ⟨rfl, rfl⟩ := hstep
        cases hp with
        | nil s => rfl
        | cons t s u a x hstep hp => exact hstep.elim
  · rintro rfl
    exact ⟨false, true, [some c], rfl, rfl, rfl, .cons _ _ _ _ _ ⟨rfl, rfl⟩ (.nil _)⟩

/- SKELETON · union_accepts   (milestone 3: the gadget for `plus`)
  This is the theorem of M195. If you have solved it, your proof fits here unchanged.
  1. Before touching the languages, relate paths, for ALL states and labels, with four `have`s:
       lift₁ : a path of `M₁` is also a path of `union M₁ M₂`; between which states?
       inv₁  : a path of `union M₁ M₂` that starts in an `.inl` state; where does it end, and
               which path of `M₁` is it?
       lift₂, inv₂ : the same for `M₂` and `.inr` (copy the two proofs, change the names)
     lift₁: induction on the path, then rebuild it edge by edge                             R12, R9, R10, R16
     inv₁: the path must start in a variable `p`, and "`p` is an `.inl` state" is an
       equation AFTER the path, as in W1                                                    R12
         no edge: the path of `M₁` has no edge either                                       R15, R9
         one more edge: `hstep` says which states can come after `p`; use the
         induction hypothesis for that state, then add the edge                             R15, R16, R17, R10
  2. One word, an `∨`, accepting paths                                                      R1, R7, R2
  3. Left to right: split on where the path starts; inv₁ (or inv₂) says where it ends       R3, R18, R17
       that state is accepting: two cases, one impossible. Then choose the side             R18, R20, R4
  4. Right to left: two cases; lift the path                                                R3, R4, R16
-/
-- MILESTONE (optional: change or delete)
theorem union_accepts {α σ₁ σ₂ : Type} (M₁ : εNFA α σ₁) (M₂ : εNFA α σ₂) :
    (union M₁ M₂).accepts = M₁.accepts + M₂.accepts := by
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

/- SKELETON · concat_split   (milestone 4: cut a path of `concat M₁ M₂` where it changes parts)
  In words: a path from the `M₁` part to the `M₂` part takes exactly one ε-move between the parts, from an
  accepting state `m` of `M₁` to a start state `n` of `M₂`. What comes before is a path of `M₁`, labelled `y`,
  and what comes after is a path of `M₂`, labelled `z`.
  `induction h` refuses this `h` (W1). So prove two `have`s about ALL paths of `concat M₁ M₂`, each with
  two equations after the path, one for its first and one for its last state:
       stay  : what is a path from an `.inr` state to an `.inr` state?
       split : a path from an `.inl` state to an `.inr` state (the statement of this milestone)
  1. stay: induction on the path                                                            R12
       no edge: both equations speak about the same state                                   R15, R20, R9
       one more edge: `hstep` gives the next state, `ih` the rest                           R15, R16, R10
  2. split: induction on the path                                                           R12
     a. no edge: can one state have both forms?                                             R15, R20
     b. one more edge: is its label a letter or ε?                                          R15, R19
     c. a letter: the next state is in the `M₁` part. Use `ih` for it; in front of which
        of `y` and `z` does the new label go? (the pattern of W2)                           R16, R17, R4, R10
     d. ε: does it stay in the `M₁` part (as in c) or change parts?                         R18, R16
        Checkpoint (it changes parts): `hs : s ∈ M₁.accept, hn : n ∈ M₂.start`, and
        `hp : (concat M₁ M₂).IsPath (Sum.inr n) (Sum.inr t) x`
        What are `m`, `y` and `z` now? The path for `z` is `stay`                           R4, R9
  3. `h` is one of the paths in split; both equations hold by `rfl`                         exact
-/
-- MILESTONE (optional: change or delete)
theorem concat_split {α σ₁ σ₂ : Type} (M₁ : εNFA α σ₁) (M₂ : εNFA α σ₂) (s : σ₁) (t : σ₂)
    (x : List (Option α)) (h : (concat M₁ M₂).IsPath (.inl s) (.inr t) x) :
    ∃ m ∈ M₁.accept, ∃ n ∈ M₂.start, ∃ y z,
      x = y ++ none :: z ∧ M₁.IsPath s m y ∧ M₂.IsPath n t z := by
  have stay : ∀ p q x, (concat M₁ M₂).IsPath p q x →
      ∀ s t, p = .inr s → q = .inr t → M₂.IsPath s t x := by
    intro p q x h
    induction h with
    | nil p =>
      rintro s t rfl e
      cases e
      exact .nil _
    | cons r p q a x hstep _ ih =>
      rintro s t rfl rfl
      obtain ⟨s', hs', rfl⟩ := hstep
      exact .cons _ _ _ _ _ hs' (ih s' t rfl rfl)
  -- WHY: `induction` needs variables as states, so `.inl s` and `.inr t` are equations after the path.
  have split : ∀ p q x, (concat M₁ M₂).IsPath p q x → ∀ s t, p = .inl s → q = .inr t →
      ∃ m ∈ M₁.accept, ∃ n ∈ M₂.start, ∃ y z,
        x = y ++ none :: z ∧ M₁.IsPath s m y ∧ M₂.IsPath n t z := by
    intro p q x h
    induction h with
    | nil p =>
      rintro s t rfl e
      cases e
    | cons r p q a x hstep hp ih =>
      rintro s t rfl rfl
      cases a with
      | some c =>
        obtain ⟨s', hs', rfl⟩ := hstep
        obtain ⟨m, hm, n, hn, y, z, rfl, hy, hz⟩ := ih s' t rfl rfl
        exact ⟨m, hm, n, hn, some c :: y, z, rfl, .cons _ _ _ _ _ hs' hy, hz⟩
      | none =>
        rcases hstep with ⟨s', hs', rfl⟩ | ⟨hs, n, hn, rfl⟩
        · obtain ⟨m, hm, n, hn, y, z, rfl, hy, hz⟩ := ih s' t rfl rfl
          exact ⟨m, hm, n, hn, none :: y, z, rfl, .cons _ _ _ _ _ hs' hy, hz⟩
        · exact ⟨s, hs, n, hn, [], x, rfl, .nil _, stay _ _ _ hp n t rfl rfl⟩
  exact split _ _ _ h s t rfl rfl

/- SKELETON · concat_accepts   (milestone 5: the gadget for `comp`)
  1. Two `have`s, for all states and labels:
       lift₁ : a path of `M₁` is a path of `concat M₁ M₂` between `.inl` states             R12, R9, R10
               Here `concat` has two rules for an edge: is the label a letter or ε?         R19, R4, R16
       lift₂ : the same for `M₂` and `.inr` (one rule only)                                 R12, R9, R10, R16
  2. One word; `w ∈ … * …` → `w` is `u ++ v`; accepted → accepting paths                    R1, R8, R2
  3. Left to right: where does the path start, and where does it end?                       R3 with R16
       cut it with `concat_split`                                                           obtain
       which `u` and which `v`? Prove that they join up to `w`                              R4, R14
  4. Right to left: you have a path `y` of `M₁` and a path `z` of `M₂`                      R3
       which labels has the joined path? Give them with the two states                      R4, R16
       they spell `u ++ v`                                                                  R14
       the path: cut it after `y`. In which state?                                          R13, R4
         first part: lift₁. Second part: the ε-move, then lift₂                             R10
-/
-- MILESTONE (optional: change or delete)
theorem concat_accepts {α σ₁ σ₂ : Type} (M₁ : εNFA α σ₁) (M₂ : εNFA α σ₂) :
    (concat M₁ M₂).accepts = M₁.accepts * M₂.accepts := by
  have lift₁ : ∀ s t x, M₁.IsPath s t x → (concat M₁ M₂).IsPath (.inl s) (.inl t) x := by
    intro s t x h
    induction h with
    | nil s => exact .nil _
    | cons t s u a x hstep _ ih =>
      refine .cons (.inl t) _ _ _ _ ?_ ih
      cases a with
      | none => exact .inl ⟨t, hstep, rfl⟩
      | some c => exact ⟨t, hstep, rfl⟩
  have lift₂ : ∀ s t x, M₂.IsPath s t x → (concat M₁ M₂).IsPath (.inr s) (.inr t) x := by
    intro s t x h
    induction h with
    | nil s => exact .nil _
    | cons t s u a x hstep _ ih => exact .cons _ _ _ _ _ ⟨t, hstep, rfl⟩ ih
  ext w
  rw [Language.mem_mul]
  simp only [εNFA.mem_accepts_iff_exists_path]
  constructor
  · rintro ⟨p, q, x, ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩, rfl, h⟩
    obtain ⟨m, hm, n, hn, y, z, rfl, hy, hz⟩ := concat_split M₁ M₂ s t x h
    refine ⟨y.reduceOption, ⟨s, m, y, hs, hm, rfl, hy⟩, z.reduceOption, ⟨n, t, z, hn, ht, rfl, hz⟩, ?_⟩
    rw [List.reduceOption_append, List.reduceOption_cons_of_none]
  · rintro ⟨u, ⟨s, m, y, hs, hm, rfl, hy⟩, v, ⟨n, t, z, hn, ht, rfl, hz⟩, rfl⟩
    refine ⟨.inl s, .inr t, y ++ none :: z, ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩, ?_, ?_⟩
    · rw [List.reduceOption_append, List.reduceOption_cons_of_none]
    · rw [εNFA.isPath_append]
      exact ⟨.inl m, lift₁ _ _ _ hy, .cons (.inr n) _ _ _ _ (.inr ⟨hm, n, hn, rfl⟩) (lift₂ _ _ _ hz)⟩

/- SKELETON · thompson_correct
  1. Induction on the tree `r`                                                              R21
  2. `zero`, `epsilon`, `char`: milestones 1 and 2                                          exact
  3. `plus`, `comp`, `star`: write the goal with the gadget on the left, and an operation
     on languages (`+`, `*`, `∗`) on the right                                              R22
     Checkpoint (`comp`): `(concat (thompson P) (thompson Q)).accepts = P.matches' * Q.matches'`
  4. Rewrite with the gadget's theorem, then with the induction hypotheses                  rw
     Which milestone for `plus`, for `comp`? For `star` it is `hstar`.
-/
-- BEGIN SPEC
theorem thompson_correct {α : Type}
    (hstar : ∀ (σ : Type) (M : εNFA α σ), (star M).accepts = M.accepts∗) (r : RegularExpression α) :
    (thompson r).accepts = r.matches' :=
-- END SPEC
  by
    induction r with
    | zero => exact zero_one_accepts.1
    | epsilon => exact zero_one_accepts.2
    | char c => exact charA_accepts c
    | plus P Q ihP ihQ =>
      change (union (thompson P) (thompson Q)).accepts = P.matches' + Q.matches'
      rw [union_accepts, ihP, ihQ]
    | comp P Q ihP ihQ =>
      change (concat (thompson P) (thompson Q)).accepts = P.matches' * Q.matches'
      rw [concat_accepts, ihP, ihQ]
    | star P ih =>
      change (star (thompson P)).accepts = P.matches'∗
      rw [hstar, ih]

end H117

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove one theorem per gadget; for `union` and `concat`, for arbitrary automata `M₁` and `M₂`. Then
    `thompson_correct` is a short induction on `r` that only puts the gadget theorems together. For `union`
    and `concat`, do not think about words: compare the paths of the gadget with the paths of its parts.
    Only `concat` has an edge between the parts, and that edge leads one way. So a path from the `M₁` part to
    the `M₂` part uses it exactly once.
H2. The statements inside `concat_split`:
      stay  : ∀ p q x, (concat M₁ M₂).IsPath p q x → ∀ s t, p = .inr s → q = .inr t → M₂.IsPath s t x
      split : ∀ p q x, (concat M₁ M₂).IsPath p q x → ∀ s t, p = .inl s → q = .inr t →
                ∃ m ∈ M₁.accept, ∃ n ∈ M₂.start, ∃ y z,
                  x = y ++ none :: z ∧ M₁.IsPath s m y ∧ M₂.IsPath n t z
    Both by `induction h` (R12). In `split`, one more edge with label `a`: `cases a` (R19). If the edge stays
    in the `M₁` part, `y` gets the label `a` in front. If it changes parts, `m := s` and `y := []`.
    For `union_accepts`, `lift₁` and `inv₁` are
      ∀ s t x, M₁.IsPath s t x → (union M₁ M₂).IsPath (.inl s) (.inl t) x
      ∀ p q x, (union M₁ M₂).IsPath p q x → ∀ s, p = .inl s → ∃ t, q = .inl t ∧ M₁.IsPath s t x
    In `concat_accepts`, right to left, the labels are `y ++ none :: z`, and the cut is at `.inl m` (R13).
H3. `split`, one more edge, after `rintro s t rfl rfl` and `cases a`:
      letter `c`: `obtain ⟨s', hs', rfl⟩ := hstep`, `obtain ⟨m, hm, n, hn, y, z, rfl, hy, hz⟩ := ih s' t rfl rfl`,
        `exact ⟨m, hm, n, hn, some c :: y, z, rfl, .cons _ _ _ _ _ hs' hy, hz⟩`
      ε: `rcases hstep with ⟨s', hs', rfl⟩ | ⟨hs, n, hn, rfl⟩`; the second case ends with
        `exact ⟨s, hs, n, hn, [], x, rfl, .nil _, stay _ _ _ hp n t rfl rfl⟩`
    The joined path in `concat_accepts`, after `rw [εNFA.isPath_append]`:
      `exact ⟨.inl m, lift₁ _ _ _ hy, .cons (.inr n) _ _ _ _ (.inr ⟨hm, n, hn, rfl⟩) (lift₂ _ _ _ hz)⟩`
    `St_finite`, case `comp P Q ihP ihQ`: `change Finite (St P ⊕ St Q)`, then `infer_instance`.
-/
