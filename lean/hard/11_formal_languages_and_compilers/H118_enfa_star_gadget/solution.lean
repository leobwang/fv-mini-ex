/- H118 | The Kleene-star gadget for ε-NFAs | 1-1.5 h | εNFA, IsPath, path induction, two-part invariant, isPath_append, Language, mem_kstar, List.flatten, reduceOption, Option, Set.image, mathlib
GOAL
  An ε-NFA (nondeterministic finite automaton with ε-moves) is a graph on states. An edge carries a letter
  `some c`, or `none` for an ε-move, which reads nothing. It accepts a word (a list of letters) if some path
  from a state in `start` to a state in `accept` spells the word, once the `none` labels are dropped.
  `M.accepts` is the language of `M`: the set of the words it accepts. For a language `L`, the Kleene star
  `L∗` holds every word made by joining words of `L`, any number of them (zero of them give the empty word).
  Thompson's translation of regular expressions into automata needs a gadget for the star. `star M` adds one
  new state to `M`, the *hub* `none`; a state `s` of `M` is now called `some s`. ε-moves lead from the hub to
  every start state of `M`, and from every accepting state of `M` back to the hub. The hub is the only start
  state and the only accepting state. Prove that `star M` accepts exactly the words of `M.accepts∗`.

GUIDE
  Entries R1–R26: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Computability.EpsilonNFA
import Mathlib.Tactic

open Computability

namespace H118

-- BEGIN SPEC
/-- `M` in a loop through a new state `none`, the only start state and the only accepting state. -/
def star {α σ : Type} (M : εNFA α σ) : εNFA α (Option σ) where
  step
    | none, none => some '' M.start
    | none, some _ => ∅
    | some s, some c => some '' M.step s (some c)
    | some s, none => some '' M.step s none ∪ {t | s ∈ M.accept ∧ t = none}
  start := {none}
  accept := {none}
-- END SPEC

/- SKELETON · lift_path   (milestone 1: used by `loop_of_accepts`)
  A path of `M` is also a path of `star M`, between the same states under their new names.
  1. Induction on the path of `M`:                                                    R1
  2. No edge: a path without edges again:                                             R2
  3. One more edge: name the state after the first edge; the rest is `ih`:            R3
     Checkpoint: `hstep : t ∈ M.step s a ⊢ some t ∈ (star M).step (some s) a`.
  4. `star` treats letters and ε differently, so split the label `a` first:           R4
       ε: the edge is in the left part of a union:                                    R6 with R5
       a letter: the set is a plain image:                                            R5
-/
-- MILESTONE (optional: change or delete)
theorem lift_path {α σ : Type} {M : εNFA α σ} {s t : σ} {x : List (Option α)}
    (h : M.IsPath s t x) : (star M).IsPath (some s) (some t) x := by
  induction h with
  | nil s => exact .nil _
  | cons t s u a x hstep hp ih =>
    refine .cons (some t) _ _ _ _ ?_ ih
    -- WHY: `star` has one line for a letter and one for ε, so `step` computes only after this split.
    cases a with
    | none => exact .inl ⟨t, hstep, rfl⟩
    | some c => exact ⟨t, hstep, rfl⟩

/- SKELETON · loop_of_accepts   (milestone 2: used by `star_sup`)
  One accepted word is one round trip from the hub to the hub.
  1. Turn `hw` into an accepting path of `M` and take it apart; use the equation for `w` at once:
                                                                                      R7 → R8
     Checkpoint: `hs : s ∈ M.start, ht : t ∈ M.accept, hp : M.IsPath s t x`,
       `⊢ ∃ x_1, x_1.reduceOption = x.reduceOption ∧ (star M).IsPath none none x_1`.
  2. Which labels does the round trip have? One edge leads into `M`, then comes the path of `M`,
     then one edge leads back. Give that list; two goals remain:                      refine ⟨list, ?_, ?_⟩
  3. The word: the new labels disappear:                                              R9 → R10 → R9 → R11
  4. The path: take off the first edge (from the hub to which state?):                R3 with R5
     Cut the rest where the path of `M` ends, and name the state there:               R12
     The first piece is milestone 1. The second is one edge back to the hub:          R3 with R6, R2
-/
-- MILESTONE (optional: change or delete)
theorem loop_of_accepts {α σ : Type} {M : εNFA α σ} {w : List α} (hw : w ∈ M.accepts) :
    ∃ x, x.reduceOption = w ∧ (star M).IsPath none none x := by
  rw [εNFA.mem_accepts_iff_exists_path] at hw
  obtain ⟨s, t, x, hs, ht, rfl, hp⟩ := hw
  refine ⟨none :: (x ++ [none]), ?_, ?_⟩
  · rw [List.reduceOption_cons_of_none, List.reduceOption_append, List.reduceOption_cons_of_none,
      List.reduceOption_nil, List.append_nil]
  · refine .cons (some s) _ _ _ _ ⟨s, hs, rfl⟩ ?_
    rw [εNFA.isPath_append]
    refine ⟨some t, lift_path hp, ?_⟩
    exact .cons none _ _ _ _ (.inr ⟨ht, rfl⟩) (.nil _)

/- SKELETON · star_sup   (milestone 3: the direction ← of the theorem)
  1. First a fact about every LIST `L` of accepted words, as a `have`:
       hloop : some path of `star M` from the hub to the hub spells `L.flatten`
     Induction on `L`, with "every word in `L` is accepted" in the context:           R15
     a. `[]`: the path without edges; its word is `[]` by computation:                R2, rfl
     b. `y :: L`: split the fact about `y :: L`:                                      R16 → R8
        Take the round trip of `y` (milestone 2) and the walk from `ih` apart:        R8
        Checkpoint: `h₁ : x₁.reduceOption = y, p₁ : (star M).IsPath none none x₁`,
          `h₂ : x₂.reduceOption = L.flatten, p₂ : (star M).IsPath none none x₂`,
          `⊢ ∃ x, x.reduceOption = (y :: L).flatten ∧ (star M).IsPath none none x`.
        One walk after the other. The word:                                           R10, rw, R17
        The path, cut at the hub:                                                     R12
  2. `hw` gives such a list `L` for `w`:                                              R13 → R8
     Checkpoint: `hL : ∀ y ∈ L, y ∈ M.accepts ⊢ L.flatten ∈ (star M).accepts`.
  3. Take the walk that hloop gives for `L` apart; it is an accepting path:           R8, R7
-/
-- MILESTONE (optional: change or delete)
theorem star_sup {α σ : Type} {M : εNFA α σ} {w : List α} (hw : w ∈ M.accepts∗) :
    w ∈ (star M).accepts := by
  have hloop : ∀ L : List (List α), (∀ y ∈ L, y ∈ M.accepts) →
      ∃ x, x.reduceOption = L.flatten ∧ (star M).IsPath none none x := by
    intro L hL
    induction L with
    | nil => exact ⟨[], rfl, .nil _⟩
    | cons y L ih =>
      rw [List.forall_mem_cons] at hL
      obtain ⟨hy, hL⟩ := hL
      obtain ⟨x₁, h₁, p₁⟩ := loop_of_accepts hy
      obtain ⟨x₂, h₂, p₂⟩ := ih hL
      refine ⟨x₁ ++ x₂, ?_, ?_⟩
      · rw [List.reduceOption_append, h₁, h₂, List.flatten_cons]
      · rw [εNFA.isPath_append]
        exact ⟨none, p₁, p₂⟩
  rw [Language.mem_kstar] at hw
  obtain ⟨L, rfl, hL⟩ := hw
  obtain ⟨x, hx, h⟩ := hloop L hL
  rw [εNFA.mem_accepts_iff_exists_path]
  exact ⟨none, none, x, rfl, rfl, hx, h⟩

/- SKELETON · path_inv   (milestone 4: the direction → of the theorem)
  A walk of `star M` that ENDS in the hub. If it starts in the hub, its word is in `M.accepts∗`. If it
  starts in `some s`, it goes on in `M` until some accepting state `t` (labels `y`), takes the ε-move back
  to the hub, and the rest (labels `z`) is a walk from the hub, so its word is in `M.accepts∗`.
  Each half needs the other one for the shorter path, so prove both in one induction.
  1. Induction on the path; keep `hv` in the context:                                 R18
  2. No edge. Two halves:                                                             constructor
       the empty word:                                                                intro, R14
       `u = some s` and `u = none` at once is impossible:                             R19 → R20
  3. One more edge, from `u` to `r`. Get both halves for `r` from `ih`, then split:   R8, constructor
       ih₁ : r = none → …        ih₂ : ∀ s, r = some s → …
  4. First half, `u` is the hub. Which labels can the edge have?                      R19, R4
     a. a letter: no such edge, `hstep` is impossible:                                R20
     b. ε: `r` is a start state of `M`; use the matching half of the hypothesis:      R21, R23 with R8
        Checkpoint: `hs : s ∈ M.start, ht : t ∈ M.accept, hy : M.IsPath s t y`,
          `hz : z.reduceOption ∈ M.accepts∗ ⊢ (none :: (y ++ none :: z)).reduceOption ∈ M.accepts∗`.
        Compute the word:                                                             R9 → R10 → R9
        Checkpoint: `⊢ y.reduceOption ++ z.reduceOption ∈ M.accepts∗`.
        Open both stars, and build the list for the goal from the list in `hz`:       R13, R8
        Its `flatten`:                                                                rw, R17
        All its words are accepted; for the new one, give the path:                   R16, R7
  5. Second half, `u` is `some s`. Split the label again:                             R19, R4
     a. a letter: the edge is an edge of `M`:                                         R21
        Use the matching half; `t` and `z` stay, `y` gets one more label:             R23 with R8, R3, R24
     b. ε: there are two kinds of edges:                                              R22
        inside `M`: as in 5a.
        back to the hub: the part in `M` ends here, so what are `t`, `y` and `z`?      R2, R24
        This time use the other half of the hypothesis:                               R23
-/
-- MILESTONE (optional: change or delete)
theorem path_inv {α σ : Type} {M : εNFA α σ} {u v : Option σ} {x : List (Option α)}
    (h : (star M).IsPath u v x) (hv : v = none) :
    (u = none → x.reduceOption ∈ M.accepts∗) ∧
    (∀ s, u = some s → ∃ t ∈ M.accept, ∃ y z, x = y ++ none :: z ∧ M.IsPath s t y ∧
      z.reduceOption ∈ M.accepts∗) := by
  induction h with
  | nil u =>
    constructor
    · intro hu
      exact Language.nil_mem_kstar _
    · rintro s rfl
      cases hv
  | cons r u v a x hstep hp ih =>
    obtain ⟨ih₁, ih₂⟩ := ih hv
    constructor
    · rintro rfl
      cases a with
      | some c => cases hstep
      | none =>
        obtain ⟨s, hs, rfl⟩ := hstep
        obtain ⟨t, ht, y, z, rfl, hy, hz⟩ := ih₂ s rfl
        rw [List.reduceOption_cons_of_none, List.reduceOption_append, List.reduceOption_cons_of_none]
        rw [Language.mem_kstar] at hz ⊢
        obtain ⟨L, hL, hall⟩ := hz
        refine ⟨y.reduceOption :: L, ?_, ?_⟩
        · rw [hL, List.flatten_cons]
        · rw [List.forall_mem_cons, εNFA.mem_accepts_iff_exists_path]
          exact ⟨⟨s, t, y, hs, ht, rfl, hy⟩, hall⟩
    · rintro s rfl
      cases a with
      | some c =>
        obtain ⟨s', hs', rfl⟩ := hstep
        obtain ⟨t, ht, y, z, rfl, hy, hz⟩ := ih₂ s' rfl
        exact ⟨t, ht, some c :: y, z, rfl, .cons _ _ _ _ _ hs' hy, hz⟩
      | none =>
        rcases hstep with ⟨s', hs', rfl⟩ | ⟨hs, rfl⟩
        · obtain ⟨t, ht, y, z, rfl, hy, hz⟩ := ih₂ s' rfl
          exact ⟨t, ht, none :: y, z, rfl, .cons _ _ _ _ _ hs' hy, hz⟩
        · exact ⟨s, hs, [], x, rfl, .nil _, ih₁ rfl⟩

/- SKELETON · star_accepts
  Prove milestones 1–4 first. The statement ends in `:=`: start the proof with `by`.
  1. Equality of languages → an `↔` for one word `w`; two directions:                 R25, constructor
  2. →. Take an accepting path of `star M` apart:                                     R7 → R8
     Checkpoint: `hp : p ∈ (star M).start, hq : q ∈ (star M).accept`,
       `h : (star M).IsPath p q x ⊢ x.reduceOption ∈ M.accepts∗`.
     `hp` and `hq` say that both ends are the hub:                                    R26
     Milestone 4 applies to `h`. Which of its halves?
  3. ←. Milestone 3.
-/
-- BEGIN SPEC
theorem star_accepts {α σ : Type} (M : εNFA α σ) : (star M).accepts = M.accepts∗ :=
-- END SPEC
  by
    ext w
    constructor
    · intro hw
      rw [εNFA.mem_accepts_iff_exists_path] at hw
      obtain ⟨p, q, x, hp, hq, rfl, h⟩ := hw
      obtain ⟨h₁, h₂⟩ := path_inv h hq
      exact h₁ hp
    · exact star_sup

end H118

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Cut every walk of `star M` at its visits to the hub. Between two visits lies one accepting run of `M`,
    so the walk spells a list of accepted words. ←: build the walk from the list, one round trip per word
    (induction on the list, R15). →: read the list off the walk (induction on the path, R18). In the middle
    of a round trip the word read so far is not in `M.accepts∗`, so you need a second statement for walks
    that start inside `M`. That is the second half of `path_inv`.
H2. Round trip: the labels are `none :: (x ++ [none])`; after `rw [εNFA.isPath_append]` (R12) the middle
    state is `some t`.
      hloop : ∀ L : List (List α), (∀ y ∈ L, y ∈ M.accepts) →
                ∃ x, x.reduceOption = L.flatten ∧ (star M).IsPath none none x
    For `y :: L` the labels are `x₁ ++ x₂`, and the middle state is `none`.
    `path_inv`, step 4b: if `hz` gives the list `L`, the goal needs the list `y.reduceOption :: L`.
    Step 5a: the new labels are `some c :: y`; inside `M` with ε they are `none :: y`. Back to the hub:
    `t` is `s`, `y` is `[]`, and `z` is all of `x`.
H3. `lift_path`: `refine .cons (some t) _ _ _ _ ?_ ih`, `cases a`, then `.inl ⟨t, hstep, rfl⟩` for ε and
    `⟨t, hstep, rfl⟩` for a letter. The edge back to the hub in `loop_of_accepts`:
    `exact .cons none _ _ _ _ (.inr ⟨ht, rfl⟩) (.nil _)`.
    `path_inv`: `obtain ⟨ih₁, ih₂⟩ := ih hv`. Step 4b: `obtain ⟨s, hs, rfl⟩ := hstep`, then
    `obtain ⟨t, ht, y, z, rfl, hy, hz⟩ := ih₂ s rfl`, and at the end
    `exact ⟨⟨s, t, y, hs, ht, rfl, hy⟩, hall⟩`.
    Step 5a: `exact ⟨t, ht, some c :: y, z, rfl, .cons _ _ _ _ _ hs' hy, hz⟩`.
    Step 5b: `rcases hstep with ⟨s', hs', rfl⟩ | ⟨hs, rfl⟩`; the second case is
    `exact ⟨s, hs, [], x, rfl, .nil _, ih₁ rfl⟩`.
    The theorem, →: `obtain ⟨h₁, h₂⟩ := path_inv h hq`, then `exact h₁ hp`.
-/
