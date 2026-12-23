/- Guide for H120 (The grammar S → aSb or ε generates exactly aⁿbⁿ).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`T` is the type of terminals, `N` the type of nonterminals, `G` any grammar, `r` any rule, and `p q u v w`
are strings of symbols. `P` stands for "the rest of your goal": the step changes only the part shown inside
`P (…)`. A hypothesis `h` or `k` in an entry is often only there to finish the example; it shows what the
goal became.
Part W: worked combinations on objects that are NOT the exercise's (lists of `Bool`, and the grammar
S → true S | false over `Bool`).
Assumed: Lean basics.
-/
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Tactic

namespace H120Guide

/-! # Part R · Reference entries -/

/-! ## Blocks of one repeated element -/

/-- `n` times the number 7. -/
abbrev sevens (n : ℕ) : List ℕ := List.replicate n 7

/-! ### R1. `unfold f` · goal: the name `f` → its body, everywhere -/
example (n : ℕ) (P : List ℕ → Prop) (h : P (List.replicate (n + 1) 7)) : P (sevens (n + 1)) := by
  unfold sevens
  exact h

/-! ### R2. `List.replicate_succ'` · goal: `n + 1` copies → `n` copies, then the last one -/
example {α : Type} (x : α) (n : ℕ) (P : List α → Prop) (h : P (List.replicate n x ++ [x])) :
    P (List.replicate (n + 1) x) := by
  rw [List.replicate_succ']
  exact h

/-! ### R3. `List.replicate_succ` · goal: `n + 1` copies → the first one, then `n` copies -/
example {α : Type} (x : α) (n : ℕ) (P : List α → Prop) (h : P (x :: List.replicate n x)) :
    P (List.replicate (n + 1) x) := by
  rw [List.replicate_succ]
  exact h

/-! ### R4. `simp` · closes an equation between two groupings of the same pieces with `++`, `::`, `[…]` -/
example {α : Type} (x y : α) (s t : List α) : s ++ [x, y] ++ t = s ++ [x] ++ y :: t := by
  simp

/-! ## Building a derivation -/

/-! ### R5. `induction n with` · goal → two goals: `0`, and `n + 1` with `ih` for `n`
The entry writes `=> ?_` so that both cases show up as goals; in the exercise you may put the tactics
right after each `=>` instead. -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ n, Q n → Q (n + 1)) (n : ℕ) : Q n := by
  induction n with | zero => ?_ | succ n ih => ?_
  · exact h0
  · exact hs n ih

/-! ### R6. `ContextFreeGrammar.Derives.refl u` · closes the goal: zero steps -/
example {T : Type} (G : ContextFreeGrammar T) (u : List (Symbol T G.NT)) : G.Derives u u := by
  exact ContextFreeGrammar.Derives.refl _

/-! ### R7. `ContextFreeGrammar.Derives.trans_produces h ?_` · goal: a derivation → its last step
`h` derives everything up to the string `v`. -/
example {T : Type} (G : ContextFreeGrammar T) (u v w : List (Symbol T G.NT))
    (h : G.Derives u v) (k : G.Produces v w) : G.Derives u w := by
  refine ContextFreeGrammar.Derives.trans_produces h ?_
  exact k

/-! ### R8. `refine ⟨r, ?_, ?_⟩` · goal: one step → `r` is a rule of `G`, and `r` rewrites `u` to `v`
`G.Produces u v` is defined as `∃ r ∈ G.rules, r.Rewrites u v`. -/
example {T : Type} (G : ContextFreeGrammar T) (r : ContextFreeRule T G.NT)
    (u v : List (Symbol T G.NT)) (hr : r ∈ G.rules) (h : r.Rewrites u v) : G.Produces u v := by
  refine ⟨r, ?_, ?_⟩
  · exact hr
  · exact h

/-! ### R9. `simp` on `r ∈ {r₁, r₂}` · closes the goal when `r` is one of the listed rules -/
example {T N : Type} [DecidableEq T] [DecidableEq N] (r₁ r₂ : ContextFreeRule T N) :
    r₂ ∈ ({r₁, r₂} : Finset (ContextFreeRule T N)) := by
  simp

/-! ### R10. `ContextFreeRule.rewrites_iff` · goal: a rewriting → the strings `p` before and `q` after it -/
example {T N : Type} (r : ContextFreeRule T N) (u v : List (Symbol T N))
    (h : ∃ p q, u = p ++ [.nonterminal r.input] ++ q ∧ v = p ++ r.output ++ q) : r.Rewrites u v := by
  rw [ContextFreeRule.rewrites_iff]
  exact h

/-! ## Where can a symbol be? -/

/-! ### R11. `simp` on `x ∈ …` · looks into `replicate`, `++` and `map`, and sees that the symbols differ
First: it proves that a nonterminal is not in a block of terminals. Second: used on an impossible
hypothesis, it closes the goal, whatever the goal is. -/
example {T N : Type} (t : T) (m : N) (n : ℕ) :
    (Symbol.nonterminal m : Symbol T N) ∉ List.replicate n (Symbol.terminal t) := by
  simp

example {T N : Type} (m : N) (w : List T) (Q : Prop)
    (h : (Symbol.nonterminal m : Symbol T N) ∈ w.map Symbol.terminal) : Q := by
  simp at h

/-! ### R12. `simp only [List.append_assoc, List.singleton_append] at h` · context: `p ++ [x] ++ q` → `p ++ x :: q`
`simp only [l₁, l₂]` uses the listed lemmas and nothing else. -/
example {α : Type} (x : α) (p q s : List α) (Q : Prop) (k : p ++ x :: q = s → Q)
    (h : p ++ [x] ++ q = s) : Q := by
  simp only [List.append_assoc, List.singleton_append] at h
  exact k h

/-! ### R13. `List.append_cons_inj_of_notMem h₁ h₂` · context: one equation → its three parts
`h₁`, `h₂` say that `y` occurs in neither part of the LEFT side. `.mp` uses the `↔` from left to right. -/
example {α : Type} (x y : α) (s₁ s₂ t₁ t₂ : List α) (Q : Prop) (k : s₁ = s₂ → x = y → t₁ = t₂ → Q)
    (h₁ : y ∉ s₁) (h₂ : y ∉ t₁) (h : s₁ ++ x :: t₁ = s₂ ++ y :: t₂) : Q := by
  obtain ⟨hs, hx, ht⟩ := (List.append_cons_inj_of_notMem h₁ h₂).mp h
  exact k hs hx ht

/-! ## Taking a step apart -/

/-! ### R14. `obtain ⟨r, hr, hrw⟩ := h` for `h : G.Produces u v` · context: the rule and its two properties -/
example {T : Type} (G : ContextFreeGrammar T) (u v : List (Symbol T G.NT)) (Q : Prop)
    (k : ∀ r ∈ G.rules, r.Rewrites u v → Q) (h : G.Produces u v) : Q := by
  obtain ⟨r, hr, hrw⟩ := h
  exact k r hr hrw

/-! ### R15. `hrw.exists_parts` for `hrw : r.Rewrites u v` · context: the strings before and after
The lemma is `ContextFreeRule.Rewrites.exists_parts`. The pattern `rfl` in the last place uses the equation
`v = p ++ r.output ++ q` at once: `v` disappears, and `p ++ r.output ++ q` stands in its place. -/
example {T N : Type} (r : ContextFreeRule T N) (u v : List (Symbol T N)) (P : List (Symbol T N) → Prop)
    (k : ∀ p q, u = p ++ [.nonterminal r.input] ++ q → P (p ++ r.output ++ q)) (hrw : r.Rewrites u v) :
    P v := by
  obtain ⟨p, q, hu, rfl⟩ := hrw.exists_parts
  exact k p q hu

/-! ### R16. `obtain ⟨n, rfl | rfl⟩ := h` · one goal per side of the `∨`, with the variable replaced
`|` separates the cases. Use a name, `⟨n, h | h⟩`, when you want to keep the equation. For an `∧` of two
equations the pattern is `⟨rfl, rfl⟩`. -/
example {α : Type} (f f' : ℕ → α) (x : α) (P : α → Prop) (k : ∀ n, P (f n)) (k' : ∀ n, P (f' n))
    (h : ∃ n, x = f n ∨ x = f' n) : P x := by
  obtain ⟨n, rfl | rfl⟩ := h
  · exact k n
  · exact k' n

/-! ### R17. `simp at hr` for `hr : r ∈ {r₁, r₂}`, then `rcases hr with rfl | rfl` · one goal per rule -/
example {T N : Type} [DecidableEq T] [DecidableEq N] (r₁ r₂ r : ContextFreeRule T N)
    (P : ContextFreeRule T N → Prop) (h₁ : P r₁) (h₂ : P r₂)
    (hr : r ∈ ({r₁, r₂} : Finset (ContextFreeRule T N))) : P r := by
  simp at hr
  rcases hr with rfl | rfl
  · exact h₁
  · exact h₂

/-! ## Every string of a derivation -/

/-! ### R18. `induction h with` for `h : G.Derives u v` · goal → no step yet; one more step at the end
`refl`: the string is still `u`. `tail`: `ih` is the claim before the last step `hstep`, the goal is the
claim after it. The `_` is the derivation without its last step, which you do not need. -/
example {T : Type} (G : ContextFreeGrammar T) (u v : List (Symbol T G.NT))
    (P : List (Symbol T G.NT) → Prop) (h0 : P u) (hs : ∀ x y, G.Produces x y → P x → P y)
    (h : G.Derives u v) : P v := by
  induction h with | refl => ?_ | tail _ hstep ih => ?_
  · exact h0
  · exact hs _ _ hstep ih

/-! ### R19. `h.exists_nonterminal_input_mem` for `h : G.Produces u v` · context: a nonterminal is in `u`
The lemma is `ContextFreeGrammar.Produces.exists_nonterminal_input_mem`. -/
example {T : Type} (G : ContextFreeGrammar T) (u v : List (Symbol T G.NT)) (Q : Prop)
    (k : ∀ r ∈ G.rules, .nonterminal r.input ∈ u → Q) (h : G.Produces u v) : Q := by
  obtain ⟨r, hr, hmem⟩ := h.exists_nonterminal_input_mem
  exact k r hr hmem

/-! ## Languages -/

/-! ### R20. `ext w` · goal: two languages are equal → they have the same words -/
example {T : Type} (L M : Language T) (h : ∀ w, w ∈ L ↔ w ∈ M) : L = M := by
  ext w
  exact h w

/-! ### R21. `ContextFreeGrammar.mem_language_iff` · goal (or `at h`): membership → a derivation
`w` is a list of terminals; `List.map Symbol.terminal w` is the same word as a string of symbols. -/
example {T : Type} (G : ContextFreeGrammar T) (w : List T)
    (h : G.Derives [.nonterminal G.initial] (w.map .terminal)) : w ∈ G.language := by
  rw [ContextFreeGrammar.mem_language_iff]
  exact h

/-- The words made of a word written twice. -/
def doubled : Language Bool := {w | ∃ v, w = v ++ v}

/-! ### R22. Membership in a language given by `∃` · `refine ⟨v, ?_⟩` in the goal, `obtain ⟨v, rfl⟩` in the context
No unfolding is needed: Lean computes that `w ∈ doubled` is `∃ v, w = v ++ v`. Right after an `↔` is split,
`rintro ⟨v, rfl⟩` does `intro h` and `obtain ⟨v, rfl⟩ := h` in one step. -/
example (w v : List Bool) (h : w = v ++ v) : w ∈ doubled := by
  refine ⟨v, ?_⟩
  exact h

example (w : List Bool) (P : List Bool → Prop) (k : ∀ v, P (v ++ v)) (h : w ∈ doubled) : P w := by
  obtain ⟨v, rfl⟩ := h
  exact k v

/-! ### R23. `List.map_append`, `List.map_replicate` · goal: push `map` into the pieces -/
example {α β : Type} (f : α → β) (x : α) (n : ℕ) (s : List α) (P : List β → Prop)
    (h : P (List.replicate n (f x) ++ s.map f)) : P ((List.replicate n x ++ s).map f) := by
  rw [List.map_append]
  rw [List.map_replicate]
  exact h

/-! ### R24. `apply List.map_injective_iff.mpr hinj` · goal: two lists are equal → their images are equal
`Function.Injective f` means `∀ x y, f x = f y → x = y`. A constructor of a data type is injective, and Lean
gives you this fact under the name `<constructor>.inj`, for example `Option.some.inj : some x = some y → x = y`. -/
example {α β : Type} (f : α → β) (hinj : Function.Injective f) (s t : List α) (h : s.map f = t.map f) :
    s = t := by
  apply List.map_injective_iff.mpr hinj
  exact h

example {α : Type} : Function.Injective (Option.some : α → Option α) := by
  exact fun _ _ hxy => Option.some.inj hxy

/-! ### R25. `Language.IsContextFree` · goal → the grammar, and a proof that it has this language
`L.IsContextFree` is defined as `∃ G : ContextFreeGrammar T, G.language = L`. -/
example {T : Type} (L : Language T) (G : ContextFreeGrammar T) (h : G.language = L) :
    L.IsContextFree := by
  refine ⟨G, ?_⟩
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- The rule S → true S. -/
abbrev ruleLoop : ContextFreeRule Bool Unit := ⟨(), [.terminal true, .nonterminal ()]⟩
/-- The rule S → false. -/
abbrev ruleStop : ContextFreeRule Bool Unit := ⟨(), [.terminal false]⟩
/-- S → true S | false: the words `true … true false`. -/
abbrev k : ContextFreeGrammar Bool := ⟨Unit, (), {ruleLoop, ruleStop}⟩

/-! ### W1. One step somewhere inside a long string: R8, R9, R10
`p` and `q` are what stands before and after the `S`. You name them; both equations then hold. -/
example (s t : List (Symbol Bool Unit)) :
    k.Produces (s ++ [.nonterminal ()] ++ t) (s ++ .terminal false :: t) := by
  refine ⟨ruleStop, by simp, ?_⟩
  rw [ContextFreeRule.rewrites_iff]
  refine ⟨s, t, rfl, ?_⟩
  simp

/-! ### W2. A fact about every string that `S` derives, by induction on the derivation: it is not empty.
R18, then for the last step R14, R15, R17. The claim is about finished and unfinished strings alike. -/
example (u : List (Symbol Bool Unit)) (h : k.Derives [.nonterminal ()] u) : u ≠ [] := by
  induction h with | refl => ?_ | tail _ hstep ih => ?_
  · simp
  obtain ⟨r, hr, hrw⟩ := hstep
  obtain ⟨p, q, hu, rfl⟩ := hrw.exists_parts
  simp at hr
  rcases hr with rfl | rfl
  · simp
  · simp

/-- The words in which every letter is `true`. -/
def allTrue : Language Bool := {w | ∀ x ∈ w, x = true}
/-- The words `true … true`, by their length. -/
def trues : Language Bool := {w | ∃ n, w = List.replicate n true}

/-! ### W3. Two languages are equal: R20, `constructor`, then one inclusion per goal with R22, R11 -/
example : allTrue = trues := by
  ext w
  constructor
  · intro h
    refine ⟨w.length, ?_⟩
    exact List.eq_replicate_of_mem h
  · rintro ⟨n, rfl⟩
    intro x hx
    simp at hx
    exact hx.2

end H120Guide
