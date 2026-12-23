# Tactic states: what each tactic does to the goal

Shared by every Lean problem's guide. Each row shows the proof state before and after one tactic.
Each problem folder's `cheatsheet.md` covers the moves specific to that problem and links here for
the generic ones.

Notation: `Γ ⊢ G` is context `Γ` and goal `G`. `∅` means no goal is left. `G₁ | G₂` means two
goals, worked on in order. `P a` is any statement that mentions `a`. In a context, a type is left out
when it does not matter. A name printed with `✝`, such as `h✝`, was made up by Lean and cannot be
typed. A case name is the tag that Lean prints above a goal, such as `case pos`.

## Contents

- [Structure: splitting and combining goals](#structure-splitting-and-combining-goals):
  - [Running tactics on several goals](#running-tactics-on-several-goals)
  - [Contradiction as a goal](#contradiction-as-a-goal)
  - [Chains and term-by-term comparison](#chains-and-term-by-term-comparison)
- [Introducing variables and premises](#introducing-variables-and-premises)
- [Applying a lemma](#applying-a-lemma)
- [Adding facts](#adding-facts):
  - [New facts from old ones](#new-facts-from-old-ones)
- [Small proof terms](#small-proof-terms)
- [Taking hypotheses apart](#taking-hypotheses-apart)
- [Case analysis](#case-analysis):
  - [Splitting on a proposition, a value or a derivation](#splitting-on-a-proposition-a-value-or-a-derivation)
  - [Splitting an if or a match](#splitting-an-if-or-a-match)
- [Extensionality and finite case splits](#extensionality-and-finite-case-splits)
- [Induction](#induction):
  - [Other induction principles](#other-induction-principles)
  - [Following a recursive function](#following-a-recursive-function)
  - [Rule induction: induction on a proof](#rule-induction-induction-on-a-proof)
- [Rewriting and simplifying](#rewriting-and-simplifying):
  - [Where rw rewrites](#where-rw-rewrites)
  - [rw with side conditions and branches](#rw-with-side-conditions-and-branches)
  - [Useful equations for rw](#useful-equations-for-rw)
  - [Unfolding definitions](#unfolding-definitions)
  - [simp only](#simp-only)
  - [simp](#simp)
  - [Restating a goal without lemmas](#restating-a-goal-without-lemmas)
  - [Substituting a variable](#substituting-a-variable)
  - [Fractions, casts and numbers](#fractions-casts-and-numbers)
- [Naming a term](#naming-a-term)
- [Closing](#closing):
  - [Closing with a proof term](#closing-with-a-proof-term)
  - [Linear and nonlinear arithmetic](#linear-and-nonlinear-arithmetic)
  - [Algebraic identities](#algebraic-identities)
  - [Logic and search](#logic-and-search)
- [Seeing the state](#seeing-the-state)

## Structure: splitting and combining goals

| Tactic | Before | After | Note |
|---|---|---|---|
| `constructor` | `Γ ⊢ A ∧ B` | `Γ ⊢ A \| Γ ⊢ B` | splits only the outermost `∧` |
| `constructor` on `↔` | `Γ ⊢ A ↔ B` | `Γ ⊢ A → B \| Γ ⊢ B → A` | cases `mp` and `mpr`; start each with `intro h` |
| `constructor` on a structure | `Γ ⊢ Equivalence r` | one goal per field | cases are named after the fields (`refl`, `symm`, `trans`) |
| `refine ⟨?_, ?_⟩` | `Γ ⊢ A ∧ B` | `Γ ⊢ A \| Γ ⊢ B` | `⟨?_, ?_, ?_⟩` splits `A ∧ B ∧ C` in one go (`∧` nests to the right) |
| `refine ⟨?_, ?_⟩` on a defined name | `Γ ⊢ D a b`, where `D a b` is defined as `A ∧ B` | `Γ ⊢ A \| Γ ⊢ B` | no `unfold` needed; `constructor` also looks through the name |
| `refine ⟨h, fun x => ?_⟩` (`h : A`) | `Γ ⊢ A ∧ ∀ x, B x` | `Γ, x ⊢ B x` | a finished proof can fill a part, also as `by tac`; `fun x => ?_` introduces the variable of that part |
| `refine ⟨x, ?_⟩` | `Γ ⊢ ∃ y, P y` | `Γ ⊢ P x` | fill some parts now, prove each `?_` next |
| `refine ⟨a, b, ?_, ?_⟩` | `Γ ⊢ ∃ x y, P x y ∧ Q x y` | `Γ ⊢ P a b \| Γ ⊢ Q a b` | one flat `⟨…⟩` goes through nested `∃` and `∧`. `∃ x ∈ s, P x` means `∃ x, x ∈ s ∧ P x`, so `⟨a, ?_, ?_⟩` leaves `a ∈ s` and `P a` |
| `refine ⟨_, h, ?_⟩` (`h : P a`) | `Γ ⊢ ∃ x, P x ∧ Q x` | `Γ ⊢ Q a` | Lean reads the witness `_` off the type of `h` |
| `refine ⟨a, ?_, ?_⟩` on `∃!` | `Γ ⊢ ∃! x, P x` (exactly one `x`) | `Γ ⊢ P a \| Γ ⊢ ∀ y, P y → y = a` | both goals print `P` as an unreduced `(fun x => P x) …`; `intro y hy` reduces it |
| `left`, `right` | `Γ ⊢ A ∨ B` | `Γ ⊢ A`, or `Γ ⊢ B` | on `A ∨ B ∨ C`, `right` leaves `B ∨ C`. With a proof `h` of one side, `exact Or.inl h` or `exact Or.inr h` closes the goal; inside a pattern: `refine ⟨?_, Or.inr ?_⟩` |

### Running tactics on several goals

| Tactic | Before | After | Note |
|---|---|---|---|
| `t <;> u` | `Γ ⊢ G` | `u` run on every goal `t` produces | |
| `t <;> try u` | `Γ ⊢ G` | the goals of `t` on which `u` fails stay open, unchanged | plain `t <;> u` is an error if `u` fails on one goal; `all_goals try u` does the same on goals you already have |
| `all_goals u` | `G₁ \| … \| Gₙ` | `u` run on each `Gᵢ` | |
| `any_goals u` | `G₁ \| … \| Gₙ` | the goals on which `u` fails stay, unchanged | `all_goals u` reports an error if `u` fails on one of them |
| `t ; u` | `G₁ \| … \| Gₙ` after `t` | `u` run on `G₁` only | the common mistake after `fin_cases` |
| `(t; u)` | `Γ ⊢ G` | `t`, then `u` | use it when `t` leaves one goal: there `t <;> u` gives the linter warning "Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice" (not an error) |
| `try u` | `Γ ⊢ G` | the result of `u`, or `Γ ⊢ G` unchanged | never an error; if a later step of `try (u₁; u₂)` fails, `u₁` is undone too |
| `first \| u₁ \| u₂` | `Γ ⊢ G` | the result of the first `uᵢ` that does not fail | an error if all fail; end with `\| skip` to leave the goal open instead. `t <;> first \| u₁ \| u₂` chooses anew for each goal |
| `· tac` | `G₁ \| G₂` | proves `G₁` with `tac`, or fails | focus one goal; `.` also works |
| `case tag x y => tacs` | `G₁ \| … \| Gₙ` | proves the goal named `tag`, or fails | also names its last unnamed (`✝`) entries `x y`; the other goals stay |
| `next x h => tacs` | `Γ, x✝ : α, h✝ : P x✝ ⊢ G \| G₂` | proves the first goal, with `x : α, h : P x` in the context, or fails | the names go to the last unnamed entries, so `next h => tacs` names only the last one. Too many names is an error |
| `rename_i x h` | `Γ, x✝ : α, h✝ : P x✝ ⊢ G` | `Γ, x : α, h : P x ⊢ G` | names like `next`, but does not focus the goal |

### Contradiction as a goal

| Tactic | Before | After | Note |
|---|---|---|---|
| `exfalso` | `Γ ⊢ G` | `Γ ⊢ False` | use it when the context is contradictory and `G` does not help |
| `by_contra h` | `Γ ⊢ G` | `Γ, h : ¬G ⊢ False` | proof by contradiction; for a goal `¬A` you get `h : A` |
| `by_contra! h` | `Γ ⊢ ∃ i < n, c ≤ f i` | `Γ, h : ∀ i < n, f i < c ⊢ False` | as `by_contra`, with the `¬` pushed inward |

### Chains and term-by-term comparison

| Tactic | Before | After | Note |
|---|---|---|---|
| `calc a = b := ?_`, then `_ ≤ c := ?_` | `Γ ⊢ a ≤ c` | `Γ ⊢ a = b \| Γ ⊢ b ≤ c` | one goal per step; `_` is the right side of the step above; a proof can replace each `?_` |
| `calc` with one `<` step | `Γ ⊢ a < c` | one goal per step | `=`, `≤` and `<` steps together prove `<`; if the goal is `a ≤ c`, run `apply le_of_lt` first, or Lean reports a type error |
| `gcongr` | `Γ, hc : 0 ≤ c ⊢ a + b * c ≤ a + d * c` | `Γ, hc : 0 ≤ c ⊢ b ≤ d` | keeps only the parts where the two sides of `≤` or `<` differ. A part that is a hypothesis is closed. A sign condition it cannot prove, such as `0 ≤ c`, stays as a goal. Parts are matched by position: `a + b ≤ b + c` becomes `a ≤ b \| b ≤ c`, which may be false |
| `gcongr with i hi` | `Γ ⊢ ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i` | `Γ, i, hi : i ∈ s ⊢ f i ≤ g i` | names the variables that it introduces |

## Introducing variables and premises

`rintro` introduces a hypothesis and takes it apart at once: see
[Taking hypotheses apart](#taking-hypotheses-apart).

| Tactic | Before | After | Note |
|---|---|---|---|
| `intro x` | `Γ ⊢ ∀ y, P y` | `Γ, x ⊢ P x` | you choose the name |
| `intro h` | `Γ ⊢ A → B` | `Γ, h : A ⊢ B` | `intro x y h` does several steps at once |
| `intro x hx` | `Γ ⊢ ∀ y ∈ s, P y` | `Γ, x, hx : x ∈ s ⊢ P x` | two names: the element, then its condition; the same for `∀ t ≥ T` and `∀ T ⊆ S` |
| `intro x _` | `Γ ⊢ ∀ y ∈ s, P y` | `Γ, x, a✝ : x ∈ s ⊢ P x` | `_` keeps the fact but gives it no usable name |
| `intro ⟨h₁, h₂⟩` | `Γ ⊢ A ∧ B → C` | `Γ, h₁ : A, h₂ : B ⊢ C` | also takes `∃ x, P x` apart: `intro ⟨x, hx⟩`; fails on `∨`, which has two constructors |
| `intro h` on a negation | `Γ ⊢ ¬A` | `Γ, h : A ⊢ False` | `¬A` means `A → False`. On `a ≠ b` you get `h : a = b`, on `a ∉ s` you get `h : a ∈ s` |
| `intro x hx` on `⊆` | `Γ ⊢ s ⊆ t` | `Γ, x, hx : x ∈ s ⊢ x ∈ t` | for `Set` and `Finset` |
| `intro i` on `≤` of functions | `Γ ⊢ f ≤ g` | `Γ, i ⊢ f i ≤ g i` | the order on functions is entry by entry |
| `intro x hx` on a defined name | `Γ ⊢ D a`, where `D a` is defined as `∀ x, A x → B x` | `Γ, x, hx : A x ⊢ B x` | `intro` opens the definition by itself, no `unfold` needed; `intros` without names does not. If no `∀` or `→` is behind the name: "There are no additional binders" |
| `intro a b h` on `Injective` | `Γ ⊢ Function.Injective f` | `Γ, a b, h : f a = f b ⊢ a = b` | if `f` is a `fun`, `h` prints as `(fun …) a = (fun …) b`; `simp only at h` or `beta_reduce at h` cleans it |
| `intro a b h` on `Monotone` | `Γ ⊢ Monotone f` | `Γ, a b, h : a ≤ b ⊢ f a ≤ f b` | on `Antitone f` the goal is `f b ≤ f a` |
| `intro a ha b hb h` on `Set.InjOn` | `Γ ⊢ Set.InjOn f s` | `Γ, a, ha : a ∈ s, b, hb : b ∈ s, h : f a = f b ⊢ a = b` | same order of names for `StrictMonoOn f s`, with `h : a < b ⊢ f a < f b` |
| `intro x hx` on `Set.MapsTo` | `Γ ⊢ Set.MapsTo f s t` | `Γ, x, hx : x ∈ s ⊢ f x ∈ t` | on `Set.SurjOn f s t`: `hx : x ∈ t ⊢ x ∈ f '' s` |
| `revert x` | `Γ, x, h : P x ⊢ G x` | `Γ ⊢ ∀ x, P x → G x` | inverse of `intro`; hypotheses about `x` move too. Use it before `decide`, which rejects free variables |

## Applying a lemma

`f` is a lemma, a hypothesis or a constructor. `apply f` makes a goal of every premise that is still
missing. `refine f ?_` makes a goal of every `?_` that you write.

| Tactic | Before | After | Note |
|---|---|---|---|
| `apply f` (`f : A → B → C`) | `Γ ⊢ C` | `Γ ⊢ A \| Γ ⊢ B` | it sees through definitions; if the conclusion of `f` does not fit the goal: "could not unify the conclusion" |
| `apply f ha` (`ha : A`) | `Γ ⊢ C` | `Γ ⊢ B` | give the premises you have; `apply f _ hb` leaves the `_` as the goal |
| `refine f ?_ hb` (`hb : B`) | `Γ ⊢ C` | `Γ ⊢ A` | here an argument written `_` must follow from the goal or from another argument, otherwise "don't know how to synthesize placeholder" |
| `apply f (b := t)`, `refine f (b := t) ?_ ?_` | `Γ ⊢ C` | the premises with `b` replaced by `t` | needed when `b` occurs only in the premises of `f`; without it, the goals of `apply` contain `?b`, and an extra goal `case b` asks for its value |
| `refine f fun x hx => ?_` | `Γ ⊢ B`, where `f` needs `∀ x, P x → Q x` | `Γ, x, hx : P x ⊢ Q x` | one step for `refine f ?_` and `intro x hx` |
| `refine .ctor ?_` | `Γ ⊢ R a b`, `R` an inductive relation | the premises of the constructor `ctor` | the leading dot means "look up the name in the namespace of `R`" |
| `refine .head h ?_` (`h : r a b`) | `Γ ⊢ Relation.ReflTransGen r a c` | `Γ ⊢ Relation.ReflTransGen r b c` | `ReflTransGen r` means zero or more `r`-steps; `.head` takes the first step |
| `apply h` (`h : ¬A`) | `Γ ⊢ False` | `Γ ⊢ A` | with `h : a ≠ b` the new goal is `a = b`; with `h : ∀ x, ¬P x`, `apply h v` leaves `P v`; the goal must be `False` |
| `refine h ⟨?_, ?_⟩` (`h : ¬(A ∧ B)`) | `Γ ⊢ False` | `Γ ⊢ A \| Γ ⊢ B` | `¬X` means `X → False`, so `h` is applied like a lemma |
| `apply h` (`h : A ⊆ B`) | `Γ ⊢ x ∈ B` | `Γ ⊢ x ∈ A` | a subset proof is a function: `h hx` proves `x ∈ B` from `hx : x ∈ A` |
| `apply h.mpr`, `refine h.2 ?_` (`h : A ↔ B`) | `Γ ⊢ A` | `Γ ⊢ B` | `h.mp` and `h.1` turn the goal `B` into `A` |
| `apply and_congr` | `Γ ⊢ A ∧ B ↔ C ∧ D` | `Γ ⊢ A ↔ C \| Γ ⊢ B ↔ D` | `or_congr` for `∨` |
| `refine h.resolve_right fun hb => ?_` (`h : A ∨ B`) | `Γ ⊢ A` | `Γ, hb : B ⊢ False` | `resolve_left` is for the goal `B` |
| `apply le_antisymm` | `Γ ⊢ a = b` | `Γ ⊢ a ≤ b \| Γ ⊢ b ≤ a` | both goals are named `case a` |
| `apply le_trans h`, `refine h.trans ?_` (`h : a ≤ b`) | `Γ ⊢ a ≤ c` | `Γ ⊢ b ≤ c` | `.trans` also for `=`, `<`, `⊆`, `↔`. To replace the right end, use `refine le_trans ?_ h` with `h : b ≤ c`: the goal becomes `a ≤ b`. Plain `apply le_trans` leaves goals with `?b` |
| `apply max_le` | `Γ ⊢ max a b ≤ c` | `Γ ⊢ a ≤ c \| Γ ⊢ b ≤ c` | `apply le_min` does the same for `a ≤ min b c` |
| `refine mul_le_mul_of_nonneg_left ?_ hc` (`hc : 0 ≤ c`) | `Γ ⊢ c * a ≤ c * b` | `Γ ⊢ a ≤ b` | `…_right` is for `a * c ≤ b * c` |
| `apply mul_left_cancel₀ ha` (`ha : a ≠ 0`) | `Γ ⊢ b = c` | `Γ ⊢ a * b = a * c` | multiplies both sides by `a`, for example to clear a denominator |
| `refine Finset.sum_congr rfl fun i hi => ?_` | `Γ ⊢ ∑ i ∈ s, f i = ∑ i ∈ s, g i` | `Γ, i, hi : i ∈ s ⊢ f i = g i` | `rfl` says that both sums run over the same set. With `apply Finset.sum_congr rfl` the goal is `∀ x ∈ s, f x = g x`. For `≤` between two sums: `Finset.sum_le_sum`, without the `rfl` |
| `refine h.congr_deriv ?_` (`h : HasDerivAt f a t`) | `Γ ⊢ HasDerivAt f b t` | `Γ ⊢ a = b` | proves that the derivative a rule gave equals the one you want |

## Adding facts

| Tactic | Before | After | Note |
|---|---|---|---|
| `have h : T := e` | `Γ ⊢ G` | `Γ, h : T ⊢ G` | `e` proves `T` |
| `have h : T := by tacs` | `Γ ⊢ G` | `Γ, h : T ⊢ G` | indent `tacs` further than `have` |
| `have h : T` | `Γ ⊢ G` | `Γ ⊢ T \| Γ, h : T ⊢ G` | Mathlib: prove `T` next |
| `have h := e` | `Γ ⊢ G` | `Γ, h : (type of e) ⊢ G` | Lean infers the type. `have := e` calls the fact `this` |
| `have h : T := e` (`e : T'`, and `T`, `T'` agree after unfolding) | `Γ ⊢ G` | `Γ, h : T ⊢ G` | `h` has the form you wrote, so `rw`, `simp` and `omega` can match it. With `e := rfl` it states a definition as an equation: `have h : f x = body := rfl` |
| `have h' : T := by simpa using h` | `Γ, h : S ⊢ G` | `Γ, h : S, h' : T ⊢ G` | `simp` simplifies both `S` and `T`; the results must agree |
| `have ⟨a, b⟩ := h` | `Γ, h : A ∧ B ⊢ G` | `Γ, h : A ∧ B, a : A, b : B ⊢ G` | keeps `h`; `obtain ⟨a, b⟩ := h` removes it |
| `have : Nonempty ι := ⟨i⟩` | `Γ, i : ι ⊢ G` | `Γ, i : ι, this : Nonempty ι ⊢ G` | adds a type class instance (a fact that Lean looks up by itself); later lemmas find it. Works for other classes too |
| `choose f hf using h` | `Γ, h : ∀ i, ∃ t, D i t ⊢ G` | `Γ, f : ι → τ, hf : ∀ i, D i (f i) ⊢ G` | turns `∀ ∃` into a function (`ι`, `τ` are the types of `i`, `t`); for `∀ a ∈ s, ∃ …`, `choose!` keeps `f` a function of `a` alone (`τ` must then be `Nonempty`) |
| `classical` | `Γ ⊢ G` | looks unchanged | every proposition becomes decidable (Lean can branch on it); needed for `if p then … else …` or `Nat.find` when Lean reports "failed to synthesize … Decidable" |
| `clear h` | `Γ, h : A ⊢ G` | `Γ ⊢ G` | before `induction` it keeps `h` out of the induction hypothesis; fails if another hypothesis depends on `h` |

**Trap.** `have h := div_pos (by linarith) hb` with no type written gives `h : 0 < b / b`: the first argument of `/` is
unknown when `linarith` runs, so it picks one. Write the type: `have h : 0 < a / b := div_pos (by linarith) hb`.

### New facts from old ones

| Tactic | Before | After | Note |
|---|---|---|---|
| `have h1 := h a ha` | `Γ, h : ∀ x, P x → Q x, ha : P a ⊢ G` | the same, plus `h1 : Q a` | also works when a definition hides the `∀` |
| `h _ ha` | `_` arguments | filled in from `ha` and the goal | "don't know how to synthesize placeholder" means that nothing fixes that `_`: write the value. It does not become a goal |
| `have h1 := h a ?_` | `Γ, h : ∀ x, P x → Q x ⊢ G` | `Γ, …, h1 : Q a ⊢ G \| Γ, … ⊢ P a` | the goal for `?_` comes second |
| `(by tac)` as an argument | a lemma needs a side condition | `tac` proves it in place | for example `f 3 (by decide)`; write `(by tac : T)` when Lean cannot infer `T` |
| `have h := f (x := v) …` | `Γ ⊢ G` | `Γ, h : (type of f at x = v) ⊢ G` | sets an implicit argument by name; needed when Lean says "don't know how to synthesize implicit argument". `@f v …` gives all arguments in order |
| `have h' := (h x).mp hx` | `Γ, h : ∀ x, A x ↔ B x, hx : A x ⊢ G` | adds `h' : B x` | `.mp` (or `.1`) goes left to right, `.mpr` (or `.2`) right to left |
| `have h' := congrArg f h` | `Γ, h : a = b ⊢ G` | adds `h' : f a = f b` | applies `f` to both sides; for example `congrArg Prod.fst h` compares first components |
| `have h' := congrFun h i` | `Γ, h : f = g ⊢ G` | adds `h' : f i = g i` | twice for a matrix: `congrFun (congrFun h i) j`. The other way: `have k : f = g := funext h` from `h : ∀ i, f i = g i` |
| `have k := mul_le_mul_of_nonneg_left h hc` | `Γ, h : a ≤ b, hc : 0 ≤ c ⊢ G` | adds `k : c * a ≤ c * b` | `…_right` gives `a * c ≤ b * c`; often used to help `linarith`. For `<` use `mul_lt_mul_of_pos_left` or `_right` with `0 < c` |
| `have h' := H ⟨k, by omega⟩` (`H : ∀ i : Fin n, P i`) | `Γ, h : k < n ⊢ G` | adds `h' : P ⟨k, _⟩` | `⟨k, proof of k < n⟩` builds an element of `Fin n`; the proof often prints as `⋯`; two such elements with the same `k` are equal by `rfl` |
| `‹T›` (a term) | `Γ, a✝ : T ⊢ G` | stands for the hypothesis `a✝` | found by `assumption`; use it when the name prints with `✝`, for example `exact ‹T›` or `rw [‹a = b›]`; `T` may contain `_` |
| `‹_›` (a term) | an argument of type `T` is expected | filled by a hypothesis of type `T` | for example `exact f ‹_› ‹_›`; "Tactic `assumption` failed" if there is none. Do not use `exact ‹_›` alone: it takes the newest hypothesis, whatever its type, so write `assumption` or `exact ‹T›` |

## Small proof terms

These are terms, not tactics. Use them in `exact`, in `have` and as arguments.

| Term | From | Proves | Note |
|---|---|---|---|
| `h.1`, `h.2` | `h : A ∧ B` | `A`, `B` | for `A ∧ B ∧ C`: `h.1`, `h.2.1`, `h.2.2` |
| `h.mp a`, `h.mpr b` | `h : A ↔ B` | `B` from `a : A`, `A` from `b : B` | `h.1` and `h.2` are the same two directions |
| `h.symm` | `h : a = b` | `b = a` | also for `≠`, `↔` and `∨`. On `h : ∀ i, u i = v i` it fails ("Invalid field `symm`"); write `(h i).symm` |
| `h.trans h'` | `h : a = b`, `h' : b = c` | `a = c` | also for `≤`, `<`, `⊆`, `↔` when both facts use the same relation. For `≤` also `le_trans h h'`; in the wrong order: "Application type mismatch" |
| `h.trans_lt h'`, `h.trans_le h'` | `a ≤ b`, `b < c`; or `a < b`, `b ≤ c` | `a < c` | `.trans_lt` starts from `≤`, `.trans_le` starts from `<`; both also start from `=` |
| `h.le`, `h.ne`, `h.ne'` | `h : a < b` | `a ≤ b`, `a ≠ b`, `b ≠ a` | for `h : 0 < c`, `h.ne'` is `c ≠ 0` |
| `le_rfl`, `le_refl a` | | `a ≤ a` | `le_rfl` finds `a` by itself, for example `h 5 le_rfl` for `h : ∀ k ≤ 5, P k` |
| `le_antisymm h₁ h₂` | `h₁ : a ≤ b`, `h₂ : b ≤ a` | `a = b` | |
| `le_max_left a b`, `le_max_right a b` | | `a ≤ max a b`, `b ≤ max a b` | |
| `.inl h`, `.inr h` | `h : A`, or `h : B` | `A ∨ B` | the full names are `Or.inl h` and `Or.inr h` |
| `h.resolve_left hn` | `h : A ∨ B`, `hn : ¬A` | `B` | `h.resolve_right hn` takes `hn : ¬B` and proves `A` |
| `absurd h hn` | `h : A`, `hn : ¬A` | any goal | the positive fact comes first |
| `h hx` | `h : S ⊆ T`, `hx : x ∈ S` | `x ∈ T` | the element is not written |
| `h.field a` | `h : S …`, `S` a structure with a field `field` | that field's fact, used at `a` | |
| `e ▸ h` | `e : a = b`, `h : P a` | `P b` | in `exact` it also turns `P b` into `P a`; in `have` with no type it rewrites `a` to `b`, or `b` to `a` if `h` mentions only `b` |

## Taking hypotheses apart

`obtain pattern := h` and `rcases h with pattern` do the same thing to a hypothesis or to any proof term.
`rintro pattern` is `intro` plus `rcases` on the new hypothesis. In a pattern:

- `⟨a, b⟩` opens `∧`, `∃`, a pair or another structure;
- `a | b` splits `∨` and gives two goals;
- `-` drops a part, and `_` keeps it without a usable name;
- `rfl` uses up an equation: see [Substituting a variable](#substituting-a-variable).

| Tactic | Before | After | Note |
|---|---|---|---|
| `obtain ⟨h1, h2⟩ := h` | `Γ, h : A ∧ B ⊢ G` | `Γ, h1 : A, h2 : B ⊢ G` | `h` is gone. Also works if `h : D` and the definition `D` unfolds to an `∧`. On `A ∧ B ∧ C` the last name takes the rest: `h2 : B ∧ C`; `⟨h1, h2, h3⟩` gives three facts |
| `obtain ⟨⟨a, b⟩, c⟩ := h` | `Γ, h : (A ∧ B) ∧ C ⊢ G` | `Γ, a : A, b : B, c : C ⊢ G` | the pattern must follow the brackets: `⟨a, b, c⟩` fails here |
| `obtain ⟨h1, -⟩ := h` | `Γ, h : A ∧ B ⊢ G` | `Γ, h1 : A ⊢ G` | with `_` for `-` the part stays, as `right✝` |
| `obtain ⟨x, hx⟩ := h` | `Γ, h : ∃ x, P x ⊢ G` | `Γ, x : α, hx : P x ⊢ G` | also `h : s.Nonempty`: then `hx : x ∈ s` |
| `obtain ⟨x, hx, h1, h2⟩ := h` | `Γ, h : ∃ x ∈ s, A x ∧ B x ⊢ G` | `Γ, x : α, hx : x ∈ s, h1 : A x, h2 : B x ⊢ G` | one flat pattern for nested `∃` and `∧`; `∃ k ≤ n, …` gives `hk : k ≤ n` in the same way |
| `obtain ⟨x, hx, hu⟩ := h` | `Γ, h : ∃! x, P x ⊢ G` | `Γ, x : α, hx : P x, hu : ∀ y, (fun x => P x) y → y = x ⊢ G` | `hu` says that `x` is the only one |
| `obtain ⟨h1, h2⟩ := h a` | `Γ, h : ∀ x, A x ∧ B x ⊢ G` | `Γ, h : ∀ x, A x ∧ B x, h1 : A a, h2 : B a ⊢ G` | `h` stays. Any proof term can stand after `:=`, such as `thm a ha`, but not a `?_`: it is not turned into a goal ("don't know how to synthesize placeholder") |
| `obtain ⟨x, hx⟩ : T := e` | `Γ ⊢ G` | `Γ, x : α, hx : P x ⊢ G` (`T` is `∃ x, P x`) | you state `T`. It may differ from the type of `e` by unfolding definitions |
| `obtain ⟨x, hx⟩ : T` | `Γ ⊢ G` | `Γ ⊢ T \| Γ, x : α, hx : P x ⊢ G` | without `:=`: prove `T` next, then go on with its parts |
| `obtain ha \| hb := h`, `rcases h with ha \| hb` | `Γ, h : A ∨ B ⊢ G` | `Γ, ha : A ⊢ G \| Γ, hb : B ⊢ G` | also for `h : x ∈ S ∪ T` on `Set`; write `h \| h \| h` for `A ∨ B ∨ C` |
| `rcases h with (h \| h) \| h` | `Γ, h : (A ∨ B) ∨ C ⊢ G` | one goal each for `A`, `B`, `C` | the pattern must copy the brackets; `h \| h \| h` fails here with "is not an inductive datatype" |
| `rcases h with ha \| ⟨x, hx, -⟩` | `Γ, h : A ∨ ∃ x, P x ∧ Q x ⊢ G` | `Γ, ha : A ⊢ G \| Γ, x, hx : P x ⊢ G` | patterns nest: `⟨h \| h, hc⟩` splits `(A ∨ B) ∧ C` into two goals, each with `hc : C` |
| `rcases le_total a b with h \| h` | `Γ ⊢ G` | `Γ, h : a ≤ b ⊢ G \| Γ, h : b ≤ a ⊢ G` | other splits: `le_or_gt a b` (`a ≤ b`, `b < a`); `lt_trichotomy a b` (`a < b`, `a = b`, `b < a`); `h.eq_or_lt` for `h : a ≤ b` (`a = b`, `a < b`) |
| `obtain ⟨a, b⟩ := p` | `Γ, p : α × β ⊢ G p` | `Γ, a : α, b : β ⊢ G (a, b)` | `p` is replaced everywhere. This also works on a variable whose type is any other `structure` |
| `rcases h : e with ⟨a, b⟩` | `Γ ⊢ G e` (`e : α × β`, a compound term) | `Γ, a : α, b : β, h : e = (a, b) ⊢ G (a, b)` | keeps the equation. `obtain ⟨a, b⟩ := e` forgets it |
| `obtain ⟨k, hk⟩ := i` (`i : Fin n`) | `Γ, i : Fin n ⊢ P i` | `Γ, k : ℕ, hk : k < n ⊢ P ⟨k, hk⟩` | the number and its bound become separate |
| `obtain ⟨a⟩ := ‹Nonempty α›` | `Γ, inst✝ : Nonempty α ⊢ G` | `Γ, inst✝ : Nonempty α, a : α ⊢ G` | `‹T›` is an entry of the context with type `T`, found without its name |
| `rintro ⟨x, ha, hb⟩` | `Γ ⊢ (∃ x, A x ∧ B x) → G` | `Γ, x, ha : A x, hb : B x ⊢ G` | on `¬∃ x, A x ∧ B x` the goal becomes `False`. Looks through a defined name for the `∃` or `∧` |
| `rintro (h \| h)` | `Γ ⊢ A ∨ B → G` | `Γ, h : A ⊢ G \| Γ, h : B ⊢ G` | the outer parentheses are required |
| `rintro x ⟨h₁, h₂⟩` on `⊆` | `Γ ⊢ {x \| A x ∧ B x} ⊆ T` | `Γ, x, h₁ : A x, h₂ : B x ⊢ x ∈ T` | on `∀ y ∈ Set.range f, Q y`, `rintro _ ⟨x, rfl⟩` leaves `Q (f x)` |
| `rintro ⟨x, y⟩ h` | `Γ ⊢ ∀ p : α × β, P p → G p` | `Γ, x, y, h : P (x, y) ⊢ G (x, y)` | projections such as `(x, y).1` stay unreduced until `simp` or `rfl` |

## Case analysis

A case split never gives an induction hypothesis; use `induction` for that.

### Splitting on a proposition, a value or a derivation

| Tactic | Before | After | Note |
|---|---|---|---|
| `by_cases h : p` | `Γ ⊢ G` | `Γ, h : p ⊢ G \| Γ, h : ¬p ⊢ G` | `p` is any proposition you choose; cases `pos` and `neg` |
| `by_cases h₁ : p <;> by_cases h₂ : q` | `Γ ⊢ G` | four goals | one per combination of `p`/`¬p` and `q`/`¬q` |
| `cases h with \| inl h => … \| inr h => …` | `Γ, h : A ∨ B ⊢ G` | `Γ, h : A ⊢ G \| Γ, h : B ⊢ G` | one goal per side |
| `cases b` (`b : Bool`) | `Γ, b : Bool ⊢ P b` | `Γ ⊢ P false \| Γ ⊢ P true` | `false` comes first; an enumeration type gives one goal per constructor; `cases x <;> cases y` gives all combinations |
| `cases n with \| zero => … \| succ k => …` | `Γ, h : n < 7 ⊢ P n` | `Γ, h : 0 < 7 ⊢ P 0 \| Γ, k : ℕ, h : k + 1 < 7 ⊢ P (k + 1)` | hypotheses about `n` change too |
| `rcases n with _ \| n` (`n : ℕ`) | `Γ, n ⊢ P n` | `Γ ⊢ P 0 \| Γ, n ⊢ P (n + 1)` | the same split, shorter; `_ \| _ \| n` gives `0`, `0 + 1`, `n + 1 + 1` |
| `cases l with \| nil => … \| cons x l => …` | `Γ ⊢ P l` (a list) | `Γ ⊢ P [] \| Γ, x : α, l : List α ⊢ P (x :: l)` | `α` is the element type |
| `rcases l with _ \| ⟨a, l⟩` (`l` a list) | `Γ, l ⊢ P l` | `Γ ⊢ P [] \| Γ, a, l ⊢ P (a :: l)` | `_ \| ⟨a, _ \| ⟨b, l⟩⟩` gives `[]`, `[a]`, `a :: b :: l` |
| `obtain _ \| a := o` | `Γ, o : Option α ⊢ G o` | `Γ ⊢ G none \| Γ, a : α ⊢ G (some a)` | one goal per constructor |
| `match o with \| none => t \| some a => u` | `Γ, h : P o ⊢ G o` (`o : Option α`) | `Γ, h : P none ⊢ G none \| Γ, a : α, h : P (some a) ⊢ G (some a)` | one goal per pattern. If `o` is a compound term such as `f n`, the goal changes but the hypotheses do not |
| `cases x with \| c₁ a => … \| _ => tac` | `Γ ⊢ P x` | one goal per constructor | `\| _` covers every constructor not listed; plain `cases x` prints the arguments as `a✝` |
| `\| c₁ x \| c₂ x => tac` in `cases … with` or `induction … with` | the goals of `c₁` and `c₂` | `tac` runs once in each | every pattern must bind the names that `tac` uses; with `=> ?_` you get two separate goals |
| `cases e` (a term such as `f i`) | `Γ ⊢ P (f i)` | `Γ ⊢ P none \| Γ, val✝ : α ⊢ P (some val✝)` | replaces `e` in the goal only; hypotheses keep `e`, and the split is not recorded |
| `cases h : e with \| none => … \| some v => …` | `Γ ⊢ P e` | `Γ, h : e = none ⊢ P none \| Γ, v : α, h : e = some v ⊢ P (some v)` | `h` records the value; use `rw [h] at hc` for a hypothesis `hc` about `e`; if `e` is hidden in a definition `d`, the goal looks unchanged: use `simp [d, h]`. `rcases h : e with _ \| v` and `match h : e with …` give the same goals |
| `cases h` (equal constructors) | `Γ, h : some a = some b ⊢ P b` | `Γ ⊢ P a` | one variable replaces the other everywhere; also for pairs, where `subst h` fails with "invalid equality proof" |
| `cases h` (impossible `h`) | `Γ, h : none = some a ⊢ G` | `∅` | also `false = true` and `a ∈ []`; as a term: `nomatch h` |
| `cases h with \| c x hx => …` (`h` in an inductive relation) | `Γ, h : Step s t ⊢ P t` | one goal per constructor that can produce `h` | `t` is replaced by the state that constructor builds, its conditions enter the context, and `h` is removed (copy it first with `have h' := h`). An argument that `s` or `t` already fixes gets no name: with one name too many, "Too many variable names provided" |
| `cases h` (index not a variable) | `Γ, h : R (f n) ⊢ G` | may fail: "Dependent elimination failed" | an index is an argument of the relation; first run `generalize hk : f n = k at h`, then `cases h`, and `hk` keeps the equation |
| `cases i using Fin.cases with \| zero => … \| succ j => …` | `Γ, i : Fin (n + 1) ⊢ P i` | `Γ ⊢ P 0 \| Γ, j : Fin n ⊢ P j.succ` | first element or the rest |
| `cases i using Fin.lastCases with \| last => … \| cast j => …` | `Γ, i : Fin (n + 1) ⊢ P i` | `Γ ⊢ P (Fin.last n) \| Γ, j : Fin n ⊢ P j.castSucc` | last element or the rest |
| `induction i using Fin.addCases with \| left j => ?_ \| right j => ?_` | `Γ, i : Fin (m + n) ⊢ P i` | `Γ, j : Fin m ⊢ P (Fin.castAdd n j) \| Γ, j : Fin n ⊢ P (Fin.natAdd m j)` | first `m` elements or last `n`; a plain case split, no induction hypothesis |

### Splitting an if or a match

`split` and `split_ifs` work on an `if` that is visible in the goal; `split` also works on a `match`. If the `if` is
hidden in a definition `d`, run `unfold d` first. If its condition uses a variable bound by `∀`, run `intro` first.
When you know which branch is taken, no split is needed: `rw [if_pos h]`, see
[rw with side conditions and branches](#rw-with-side-conditions-and-branches).

| Tactic | Before | After | Note |
|---|---|---|---|
| `split_ifs with h` | `Γ ⊢ P (if c then a else b)` | `Γ, h : c ⊢ P a \| Γ, h : ¬c ⊢ P b` | Mathlib; cases `pos` and `neg`; every `if` on the same `c` (or on `¬c`) is decided in the same step |
| `split_ifs` | `Γ ⊢ P (if c then a else b)` | `Γ, h✝ : c ⊢ P a \| Γ, h✝ : ¬c ⊢ P b` | `h✝` cannot be typed, but `omega`, `tauto` and `assumption` can use it; `next h => tacs` names it later |
| `split_ifs with h₁ h₂` | `Γ ⊢ P (if c then a else if d then b else e)` | `Γ, h₁ : c ⊢ P a \| Γ, h₁ : ¬c, h₂ : d ⊢ P b \| Γ, h₁ : ¬c, h₂ : ¬d ⊢ P e` | one name for each new condition |
| `split_ifs with h₁ h₂ h₂` | `Γ ⊢ Q (if c then a else b) (if d then a else b)` | four goals, one per combination of `c` and `d` | `d` is met once under `c` and once under `¬c`, so its name is written twice; with `h₁ h₂` only, the last two goals have `h✝` |
| `split_ifs` when the context decides `c` | `Γ, hc : c ⊢ P (if c then a else b)` | `Γ, hc : c ⊢ P a` | one goal only; with `hc : ¬c` it is `P b`; a condition that follows only by arithmetic is still split, for example `b ≤ a` with `h : a < b`: close the impossible goal with `omega` |
| `split_ifs with h` on `if h : c then …` | `Γ ⊢ P (if h : c then f h else b)` | `Γ, h : c ⊢ P (f h) \| Γ, h : ¬c ⊢ P b` | here the value `f h` uses the proof `h` of `c` |
| `split_ifs at h with hc` | `Γ, h : P (if c then a else b) ⊢ G` | `Γ, hc : c, h : P a ⊢ G \| Γ, hc : ¬c, h : P b ⊢ G` | several places: `at h₁ h₂`, `at h ⊢`, `at *`; one `hc` serves them all |
| `split_ifs at h with hc` (impossible branch) | `Γ, h : (if c then some a else none) = some b ⊢ G` | `Γ, hc : c, h : some a = some b ⊢ G` | the branch with `h : none = some b` is closed for you; the same if `h` becomes `False` or `1 = 0` |
| `split_ifs` (fails) | `Γ ⊢ ∀ n, P (if n = 0 then a else b)`, or a `∑` whose `if` tests the index | error "no if-then-else conditions to split" | the condition uses a bound variable; same error for a `match` (use `split`) and for an `if` hidden in a definition |
| `split` | `Γ ⊢ P (if c then a else b)` | `Γ, h✝ : c ⊢ P a \| Γ, h✝ : ¬c ⊢ P b` | core Lean; cases `isTrue` and `isFalse`; name `h✝` with `next h => tacs` in each goal, or in both with `split <;> rename_i h`. One condition per call, so repeat it or use `repeat' split`; it splits even if the context has `hc : c` |
| `split` on a `match` | `Γ ⊢ P (match e with \| none => a \| some n => f n)` | `Γ, heq✝ : e = none ⊢ P a \| Γ, n✝, heq✝ : e = some n✝ ⊢ P (f n✝)` | one goal per arm, cases `h_1`, `h_2`, …; name with `next heq =>` and `next n heq =>`; an extra unused `x✝` also appears |
| `split` on a `match` on a variable | `Γ, x : ℕ ⊢ P (match x with \| 0 => a \| n + 1 => f n)` | `Γ ⊢ P a \| Γ, n✝ : ℕ ⊢ P (f n✝)` | no equation for `x` is added. To get one, `h : x = 0` or `h : x = n✝ + 1`, use `cases h : x <;> dsimp only` instead of `split` |
| `split` on a `match` with a default arm `_` | `Γ ⊢ P (match e with \| 0 => a \| _ => b)` | `Γ, heq✝ : e = 0 ⊢ P a \| Γ, x✝ : e = 0 → False ⊢ P b` | the default arm records that the earlier patterns did not match |
| `split at h` | `Γ, h : (if c then some a else none) = some b ⊢ G` | `Γ, h✝ : c, h : some a = some b ⊢ G \| Γ, h✝ : ¬c, h : none = some b ⊢ G` | also for a `match`; unlike with `split_ifs at h`, the impossible branch stays: close it with `simp at h` or `cases h` |

## Extensionality and finite case splits

| Tactic | Before | After | Note |
|---|---|---|---|
| `ext i j` | `Γ ⊢ M = N` (matrices) | `Γ, i j : Fin n ⊢ M i j = N i j` | also `funext x` for functions |
| `funext x` | `Γ ⊢ f = g` (functions) | `Γ, x ⊢ f x = g x` | takes exactly the arguments you name; naming too many fails |
| `ext x` | `Γ ⊢ S = T` (`Set`, `Finset`, `Language`) | `Γ, x ⊢ x ∈ S ↔ x ∈ T` | for sets of pairs use `ext ⟨x, y⟩` |
| `ext i` | `Γ ⊢ v = w` (`Fin n → α`, or `PMF`) | `Γ, i ⊢ v i = w i` | `PMF`: a discrete probability distribution. For two arguments: `ext x i`. On `Multiset` the goal is about counts: `S.count i = T.count i` |
| `ext` | `Γ ⊢ k = (u, v)` | `Γ ⊢ k.1 = (u, v).1 \| Γ ⊢ k.2 = (u, v).2` | one goal per field; also for structures marked `@[ext]`, and only for those. `apply Prod.ext` does the same for pairs, with cases `fst` and `snd` |
| `apply Fin.ext` | `Γ ⊢ i = j` (in `Fin n`) | `Γ ⊢ ↑i = ↑j` (in `ℕ`) | then `omega` can work on it |
| `congr 1` | `Γ ⊢ f a b = f c d` | `Γ ⊢ a = c \| Γ ⊢ b = d` | one layer; equal arguments, and goals that match a hypothesis, close at once; it can turn a true goal into false ones (`a + b = b + a` gives `a = b`) |
| `congr n` | `Γ ⊢ 2 * f x = 2 * f y` | `n = 1`: `Γ ⊢ f x = f y`; `n = 2`: `Γ ⊢ x = y` | plain `congr` goes as deep as it can, often too deep |
| `convert e using 1` | `Γ, e : Q y ⊢ Q x` | `Γ ⊢ x = y` | like `exact e`, but each mismatch becomes an equation to prove; a larger number goes deeper, plain `convert e` deepest; ignores different `Decidable` instances of an `if` |
| `fin_cases i` | `Γ, i : Fin 2 ⊢ P i` | `Γ ⊢ P 0 \| Γ ⊢ P 1` | indices print as `(fun i => i) ⟨0, ⋯⟩` |
| `fin_cases h` | `Γ, h : x ∈ [1, 7] ⊢ P x` | `Γ ⊢ P 1 \| Γ ⊢ P 7` | one goal per element; `h` disappears and `x` is replaced everywhere. Also for a written-out `Finset` |
| `interval_cases n` | `Γ, n : ℕ, h : n ≤ 2 ⊢ P n` | `Γ ⊢ P 0 \| Γ ⊢ P 1 \| Γ ⊢ P 2` | takes the bounds from the context; for `ℤ` it needs a lower bound too. Else: "could not find upper bound on n" |
| `interval_cases hk : e` | `Γ, h : e < 2 ⊢ P e` (`e : ℕ` a term) | `Γ, hk : e = 0 ⊢ P 0 \| Γ, hk : e = 1 ⊢ P 1` | `hk` keeps the equation |

## Induction

`ih` is the induction hypothesis. A case written `=> ?_` leaves its goal open, so that you can prove it
below with `·`; a case written `=> tac` must close it.

| Tactic | Before | After | Note |
|---|---|---|---|
| `induction n with \| zero => ?_ \| succ n ih => ?_` | `Γ, n : ℕ ⊢ P n` | `Γ ⊢ P 0 \| Γ, n : ℕ, ih : P n ⊢ P (n + 1)` | leaving out a case fails: "Alternative … has not been provided" |
| `induction' n with n ih` | `Γ, n : ℕ ⊢ P n` | `Γ ⊢ P 0 \| Γ, n : ℕ, ih : P n ⊢ P (n + 1)` | Mathlib: same goals, one list of names, then `·` for each goal |
| `induction l with \| nil => ?_ \| cons a l ih => ?_` | `Γ, l : List α ⊢ P l` | `Γ ⊢ P [] \| Γ, a : α, l : List α, ih : P l ⊢ P (a :: l)` | |
| `induction t with \| leaf => ?_ \| node l x r ihl ihr => ?_` | `Γ, t ⊢ P t` (`t` of your own inductive type) | one goal per constructor; here `Γ ⊢ P leaf \| Γ, l x r, ihl : P l, ihr : P r ⊢ P (l.node x r)` | names: first the fields, then one hypothesis per recursive field |
| `induction l` | `Γ, l : List α ⊢ P l` | the same goals, with names like `head✝`, `tail✝`, `tail_ih✝` | name them with `with`, `case cons a l ih =>` or `rename_i a l ih` |
| `\| c x ih => ?tag` in `induction … with` | the goal of `c` | stays open as `case tag`, after the block | prove it with `case tag => tacs`; `?_` keeps the constructor name `c` |
| `induction n with …`, a hypothesis mentions `n` | `Γ, n : ℕ, h : Q n ⊢ P n` | `Γ, h : Q 0 ⊢ P 0 \| Γ, n : ℕ, ih : Q n → P n, h : Q (n + 1) ⊢ P (n + 1)` | the hypothesis is carried along by itself; to use `ih` you must first prove `Q n` |
| `induction n generalizing a with …` | `Γ, n : ℕ, a ⊢ P n a` | `Γ, a ⊢ P 0 a \| Γ, n : ℕ, ih : ∀ a, P n a, a ⊢ P (n + 1) a` | without `generalizing`, `ih : P n a` holds for the one fixed `a`; use it when the step needs `ih` at another `a`. A hypothesis `h : Q a` becomes a premise: `ih : ∀ a, Q a → P n a`. An implicit `{a}` stays implicit in `ih` |
| `induction n with …`, the goal starts with `∀` | `Γ, n : ℕ ⊢ ∀ a, P n a` | `Γ ⊢ ∀ a, P 0 a \| Γ, n : ℕ, ih : ∀ a, P n a ⊢ ∀ a, P (n + 1) a` | same strength as `generalizing a`: do `intro a` after `induction`, not before |
| `induction e with …` (`e` a term, not a variable) | `Γ, h : R e ⊢ P e` | `Γ, h : R e ⊢ P 0 \| Γ, h : R e, n : ℕ, ih : P n ⊢ P (n + 1)` | hypotheses keep `e`, so the link to `e` is lost |
| `induction hn : e with …` | `Γ ⊢ P e` | `Γ, hn : e = 0 ⊢ P 0 \| Γ, n : ℕ, ih : e = n → P n, hn : e = n + 1 ⊢ P (n + 1)` | keeps the equation; add `generalizing x` for the variables in `e`, else the premise of `ih` contradicts `hn` |

### Other induction principles

`induction … using p` replaces the usual cases by those of the principle `p`.

| Tactic | Before | After | Note |
|---|---|---|---|
| `induction n using Nat.strong_induction_on with \| _ n ih => ?_` | `Γ, n : ℕ ⊢ P n` | `Γ, n : ℕ, ih : ∀ m < n, P m ⊢ P n` | strong induction: one goal, no separate case for 0. `Nat.strongRecOn` gives the same state (its case is named `ind`) |
| `induction hn : f x using Nat.strong_induction_on generalizing x with \| _ n ih => ?_` | `Γ, x ⊢ P x` | `Γ, n : ℕ, ih : ∀ m < n, ∀ x, f x = m → P x, x, hn : f x = n ⊢ P x` | induction on a measure `f x : ℕ`, such as `l.length`; use it as `ih _ (by …) y rfl`, where the `by` proves `f y < n` |
| `induction k, hk using Nat.le_induction with \| base => ?_ \| succ k hk ih => ?_` | `Γ, k : ℕ, hk : s ≤ k ⊢ P k` | `Γ ⊢ P s \| Γ, k : ℕ, hk : s ≤ k, ih : P k ⊢ P (k + 1)` | induction that starts at `s` |
| `induction l using List.reverseRecOn with \| nil => ?_ \| append_singleton l a ih => ?_` | `Γ, l : List α ⊢ P l` | `Γ ⊢ P [] \| Γ, l, a, ih : P l ⊢ P (l ++ [a])` | induction on the last element |
| `induction s using Finset.induction_on with \| empty => ?_ \| insert a s ha ih => ?_` | `Γ, s : Finset α ⊢ P s` | `Γ ⊢ P ∅ \| Γ, a, s, ha : a ∉ s, ih : P s ⊢ P (insert a s)` | |
| `induction s using Multiset.induction_on with \| empty => ?_ \| cons a s ih => ?_` | `Γ, s : Multiset α ⊢ P s` | `Γ ⊢ P 0 \| Γ, a, s, ih : P s ⊢ P (a ::ₘ s)` | a multiset is a list without order; `a ::ₘ s` adds one copy of `a` |

### Following a recursive function

| Tactic | Before | After | Note |
|---|---|---|---|
| `fun_induction f x y with \| case1 … => … \| case2 … ih => …` | `Γ ⊢ P (f x y)` | one goal per branch of `f`, with `f x y` replaced by the result of the branch | each goal has the branch's tests and one induction hypothesis per recursive call. Names come in this order: pattern variables, tests, induction hypotheses. Hypotheses about `x`, `y` become premises of `ih`; `generalizing k` puts `∀ k` in front of `ih` |
| `fun_induction f x (y + 1)` | `Γ ⊢ P (f x (y + 1))` | runs, but `y + 1` becomes a new variable with no link to `y` | a hypothesis about `y` no longer helps; use variables as arguments |
| `induction n using f.induct with \| case1 … => ?_ \| case2 … ih => ?_` | `Γ, n ⊢ P n` (`f` a recursive `def`) | one goal per branch of `f`, with the condition of the branch and one `ih` per recursive call | Lean generates `f.induct`; the cases follow the code of `f` |
| `theorem t : ∀ n, P n`, then `\| 0 => e₀` and `\| n + 1 => e₁` | `⊢ ∀ n, P n` (`n : ℕ`) | `⊢ P 0 \| n : ℕ ⊢ P (n + 1)` | induction written as recursion: in `e₁` the term `t n` proves `P n`; patterns can go deeper (`0`, `1`, `n + 2`, where both `t n` and `t (n + 1)` are available); a forgotten one gives "Missing cases" |
| `have ih := t (y :: l)` in the arm `\| x :: y :: l => by …` | `Γ ⊢ P (x :: y :: l)` | `Γ, ih : P (y :: l) ⊢ P (x :: y :: l)` | the recursive call must be on a smaller argument, or Lean reports "fail to show termination" |
| `mutual theorem f … theorem g … end` | two statements that need each other | each proof may use both theorems | the uses must be on smaller arguments. `induction h` fails on a mutually inductive type; `cases h` and pattern matching work |

### Rule induction: induction on a proof

An inductive relation is a `Prop` given by rules, its constructors. The indices are the arguments that the rules change.

| Tactic | Before | After | Note |
|---|---|---|---|
| `induction h with \| rule₁ … => ?_ \| rule₂ … ih => ?_` | `Γ, h : R a b ⊢ P b` | one goal per rule, with the premises of the rule and one `ih` for each premise that is itself an `R` | hypotheses about the index `b` become premises of `ih` |
| `\| @rule x y h₁ ih => …` (inside `with`) | | `x`, `y` name the implicit variables of the rule | without `@` you name only the explicit premises and `ih`; implicit variables print as `b✝`. A variable that stays fixed in all rules, such as the start `a` of a run, takes no name. Too many names: "Too many variable names provided" |
| `case rule x y h₁ ih => tac` (after a plain `induction h`) | goal `rule`, all names with `✝` | proves that goal, with the names given | names implicit variables too, without `@` |
| `induction h with \| refl => ?_ \| tail _ hs ih => ?_` | `Γ, h : Relation.ReflTransGen r a b ⊢ P b` | `Γ ⊢ P a \| Γ, hs : r b✝ c✝, ih : P b✝ ⊢ P c✝` | `ReflTransGen r a b`: zero or more `r` steps from `a` to `b`; `tail` splits off the last step |
| `induction h using Relation.ReflTransGen.head_induction_on with \| refl => ?_ \| head hs _ ih => ?_` | `Γ, h : Relation.ReflTransGen r a b ⊢ P a` | `Γ ⊢ P b \| Γ, hs : r a✝ c✝, ih : P c✝ ⊢ P a✝` | splits off the first step; the end `b` stays fixed |
| `induction h with \| single hs => ?_ \| tail _ hs ih => ?_` | `Γ, h : Relation.TransGen r a b ⊢ P b` | `Γ, hs : r a b✝ ⊢ P b✝ \| Γ, hs : r b✝ c✝, ih : P b✝ ⊢ P c✝` | `TransGen r a b`: one or more steps |
| `induction h with \| refl => ?_ \| @step m hm ih => ?_` | `Γ, h : i ≤ j ⊢ P j` (`i j : ℕ`) | `Γ ⊢ P i \| Γ, m, hm : i.le m, ih : P m ⊢ P m.succ` | like `Nat.le_induction`, but the step prints as `m.succ` |
| `generalize hb : e = b at h ⊢`, then `induction h` | `Γ, h : R a e ⊢ P e` (`e` not a variable) | in each case `hb` is an equation for `e`, and `ih` has the premise `e = …` | without it: "Index in target's type is not a variable". If you need no induction hypothesis, use `cases h` |
| `have key : ∀ a b, R a b → a = b → Q`, then `key c c h rfl` | `Γ, h : R c c ⊢ Q` | prove `key` by `intro a b h hab` and `induction h`, with two different variables | `induction h` on `R c c` fails: "Target (or one of its indices) occurs more than once", or "Type mismatch when assigning motive" when the first argument stays fixed in all rules (`TransGen r c c`) |

## Rewriting and simplifying

A binder is a construct that introduces a bound variable: `∀ x, …`, `∃ x, …`, `fun x => …`, `∑ x ∈ s, …`.
A match is a place in the goal that has the shape of the left side of the equation.

| Tactic | Before | After | Note |
|---|---|---|---|
| `rw [h]` (`h : a = b`) | `Γ ⊢ P a` | `Γ ⊢ P b` | `a` must appear literally |
| `rw [← h]` | `Γ ⊢ P b` | `Γ ⊢ P a` | |
| `rw [lemma (by tac)]` | `Γ ⊢ P a` | `Γ ⊢ P b` | `(by tac)` proves the lemma's hypothesis |
| `simp [d₁, l₁]` | `Γ ⊢ G` | simplified `G`, or `∅` | unfolds definitions `dᵢ`, uses lemmas `lᵢ` |
| `simp?` | `Γ ⊢ G` | same as `simp` | also prints a `simp only [...]` you can paste in |
| `ring_nf` | `Γ ⊢ G` | `G` in ring normal form | e.g. `x * x` becomes `x ^ 2`; also inside function arguments: `P (f (a + b - b))` becomes `P (f a)` over `ℤ` or `ℝ`, but not over `ℕ`, where `-` stops at 0 |
| `tac at h` | `Γ, h : A ⊢ G` | `Γ, h : A' ⊢ G` | `rw`, `simp`, `norm_num`, `unfold`, `split_ifs` and others take a place: `at h`, `at h₁ h₂`, `at h ⊢` (`⊢` is the goal), `at *` (everywhere) |

### Where rw rewrites

| Tactic | Before | After | Note |
|---|---|---|---|
| `rw [h₁, h₂, h₃]` | `Γ ⊢ G` | `G` rewritten with `h₁`, then `h₂`, then `h₃` | each one must match what the previous one left |
| the end of every `rw` | `Γ ⊢ b = b` | `∅` | `rw` tries `rfl` last, also for `b ≤ b` and `A ↔ A`. A `rfl` after it fails with "No goals to be solved". This `rfl` does not unfold a `def` or `∘`: after `def two := 2`, the goal `2 = two` stays |
| `rw [h] at k` (`h : a = b`) | `Γ, k : P a ⊢ G` | `Γ, k : P b ⊢ G` | the goal is unchanged; `rwa [h] at k` then closes the goal with `k` |
| `rw [h] at k₁ k₂ ⊢` | `Γ, k₁ : P a, k₂ : Q a ⊢ R a` | `Γ, k₁ : P b, k₂ : Q b ⊢ R b` | fails if one of the named places has no match |
| `rw [h] at *` | `Γ, h : a = b, k : P a ⊢ Q a` | `Γ, h : b = b, k : P b ⊢ Q b` | it rewrites `h` itself too, so the equation is lost; name the places instead |
| `rw [h]` (`h : A ↔ B`) | `Γ ⊢ P A` | `Γ ⊢ P B` | an `↔` is used like an equation: `rw [not_le] at h` turns `h : ¬a ≤ b` into `h : b < a` |
| `rw [h]` (`h : ∀ x, f x = g x`) | `Γ ⊢ P (f a) (f b) (f a)` | `Γ ⊢ P (g a) (f b) (g a)` | the first match fixes `x`; only copies of that instance change. Use `rw [h, h]` for the next instance, or `simp only [h]` for all. In `f (f a)` the outer call is matched first |
| `rw [add_comm c d]` or `rw [add_comm (a := c)]` | `Γ ⊢ P (a + b + (c + d))` | `Γ ⊢ P (a + b + (d + c))` | arguments choose the match; plain `rw [add_comm]` takes the outermost `+` and gives `P (c + d + (a + b))` |
| `nth_rw k [h]` (`h : a = b`) | `Γ ⊢ a + a = c` | `Γ ⊢ b + a = c` for `k = 1`, `Γ ⊢ a + b = c` for `k = 2` | only the `k`-th occurrence, counted from 1; `rw [h]` changes both. `nth_rw 1 2 [h]` takes several. `nth_rewrite` is the same without the final `rfl` |
| `conv_rhs => rw [h]` | `Γ ⊢ L = R` | `Γ ⊢ L = R'` | rewrites only the right side; `conv_lhs` for the left; use it when plain `rw` hits the wrong side |
| `rw [h]` under a binder | `Γ ⊢ P (fun x => f x - m)` | `h : m = e` gives `Γ ⊢ P (fun x => f x - e)` | works only if the replaced term does not mention the bound variable. With `h : ∀ x, f x = g x` it fails: "Did not find an occurrence of the pattern"; use `simp only [h]` or `simp_rw [h]` |
| `rw [h]` with "motive is not type correct" | `h : l = l'`, `Γ ⊢ P (l.getLast hne)` | error, goal unchanged | the proof `hne` mentions `l`, so replacing `l` alone makes the goal ill-typed. `simp only [h]` rebuilds the proof and gives `P (l'.getLast ⋯)`. The same happens to the condition of an `if` when `h : p ↔ q`: `simp only [h]` works, `rw [h]` does not |

### rw with side conditions and branches

| Tactic | Before | After | Note |
|---|---|---|---|
| `rw [h]` (`h : p → a = b`) | `Γ ⊢ P a` | `Γ ⊢ P b \| Γ ⊢ p` | a hypothesis you do not supply becomes a new goal after the main one |
| `rw [h hp]` (`hp : p`) | `Γ ⊢ P a` | `Γ ⊢ P b` | supplies the hypothesis, so no extra goal. In `rw [h _ hp]` the `_` is found by matching. A `(by tac)` argument runs after the match, so `tac` sees the values that were found |
| `rw [show a = b by tac]` | `Γ ⊢ P a` | `Γ ⊢ P b` | proves the equation in place, for example with `by omega` or `by ring` |
| `rw [if_pos h]` (`h : c`) | `Γ ⊢ P (if c then a else b)` | `Γ ⊢ P a` | `if_pos rfl` for a condition `x = x`. The `if` must not be inside an unapplied `fun`; run `dsimp only` first |
| `rw [if_neg h]` (`h : ¬c`) | `Γ ⊢ P (if c then a else b)` | `Γ ⊢ P b` | `h` selects the `if` with exactly that condition; `if_neg (by omega)` is tried on the first `if` only |
| `rw [if_neg]` | `Γ ⊢ P (if c then a else b)` | `Γ ⊢ P b \| Γ ⊢ ¬c` | the condition becomes a new goal; `rw [if_pos]` adds `Γ ⊢ c` |
| `rw [dif_pos h]` (`h : c`) | `Γ ⊢ P (if hs : c then a hs else b)` | `Γ ⊢ P (a h)` | for an `if` that names its condition; `dif_neg h` picks the other branch |

### Useful equations for rw

| Tactic | Before | After | Note |
|---|---|---|---|
| `rw [Finset.sum_congr rfl fun i _ => e i]` (`e : ∀ i, f i = g i`) | `Γ ⊢ P (∑ i ∈ s, f i)` | `Γ ⊢ P (∑ i ∈ s, g i)` | plain `rw [e]` fails, because `i` is bound by the `∑`; `simp only [e]` also works |
| `rw [Finset.sum_range_succ]` | `Γ ⊢ P (∑ i ∈ range (n + 1), f i)` | `Γ ⊢ P (∑ i ∈ range n, f i + f n)` | splits off the last term; the result means `(∑ …) + f n` |
| `rw [Finset.sum_comm]` | `Γ ⊢ P (∑ i ∈ s, ∑ j ∈ t, f i j)` | `Γ ⊢ P (∑ j ∈ t, ∑ i ∈ s, f i j)` | a second `rw` swaps the same sum back |
| `simp only [← Finset.mul_sum]` | `Γ ⊢ P (∑ i ∈ s, c * f i)` | `Γ ⊢ P (c * ∑ i ∈ s, f i)` | without `←`, moves `c` into the sum. Use it instead of `rw` when `c` mentions the variable of an outer sum; `Finset.sum_mul` for a factor on the right |
| `rw [Function.update_self]` | `Γ ⊢ Function.update f a b a = t` | `Γ ⊢ b = t` | `Function.update f a b` is `f` with the value at `a` changed to `b`. At another point `c`, with `h : c ≠ a`, `rw [Function.update_of_ne h]` gives `f c` |
| `simp only [Function.update_apply]` | `Γ ⊢ P (Function.update f i v j)` | `Γ ⊢ P (if j = i then v else f j)` | for a point `j` that may or may not be `i`; plain `simp` turns `Function.update f i v i` into `v` |
| `rw [Function.iterate_succ_apply']` | `Γ ⊢ P (f^[n + 1] x)` | `Γ ⊢ P (f (f^[n] x))` | `f^[n]` is `f` applied `n` times; without the `'` it becomes `f^[n] (f x)` |
| `rw [List.mem_filter] at h` | `Γ, h : a ∈ l.filter q ⊢ G` | `Γ, h : a ∈ l ∧ q a = true ⊢ G` | if `q` is `fun x => decide (p x)`, use `simp only [List.mem_filter, decide_eq_true_eq] at h`: it gives `a ∈ l ∧ p a` |
| `simp only [List.forall_mem_cons]` | `Γ ⊢ ∀ x ∈ a :: l, p x` | `Γ ⊢ p a ∧ ∀ x ∈ l, p x` | splits off the head of the list; also `at h` |
| `rw [List.pairwise_cons]` | `Γ ⊢ (a :: l).Pairwise R` | `Γ ⊢ (∀ a' ∈ l, R a a') ∧ l.Pairwise R` | `Pairwise R` says that `R x y` holds whenever `x` stands before `y` in the list |

### Unfolding definitions

| Tactic | Before | After | Note |
|---|---|---|---|
| `unfold d` | `Γ ⊢ P (d a)` | `Γ ⊢ P (body of d at a)` | every occurrence, also under `∑`, `∀` and `fun`; use it before `omega`, `ring` or `decide`, which do not look inside your definitions; it does not try `rfl`. A `let` (printed as `have`) and a `(u, v).1` stay |
| `unfold d₁ d₂` | `Γ ⊢ P (d₁ a)`, where the body of `d₁` uses `d₂` | both replaced by their bodies | from left to right: write the outer name first; in the other order it fails, because `d₂` is not visible yet |
| `unfold d at h` | `Γ, h : P (d a) ⊢ G` | `Γ, h : P (body of d at a) ⊢ G` | with several places (`at h₁ h₂`, `at h ⊢`) `d` must occur in each, or: "Tactic `unfold` failed to unfold `d`"; `at *` skips the places without `d` |
| `unfold S.d` | `Γ ⊢ P x.d` (`x : S`) | `Γ ⊢ P (body of d at x)` | `x.d` is short for `S.d x`; write the full name, otherwise "Unknown identifier `d`" |
| `unfold d` with a `fun` argument | `Γ ⊢ P (d (fun x => x * 2) a)` | the body contains `(fun x => x * 2) a` | clean up with `beta_reduce`; `rw [d]` and `simp only [d]` give `a * 2` at once |
| `unfold d` (recursive `d`) | `Γ ⊢ P (d (n + 1))` | the body of `d` at `n + 1` | one step only: the call `d n` in the body stays |
| `unfold d` (`d` defined by patterns, argument a variable) | `Γ ⊢ P (d n)` | `Γ ⊢ P (match n with …)` | then `split`. Here `rw [d]` fails, because no pattern of `d` fits a plain `n`; `rw [d.eq_def]` works. `simp only [d]` gives the same `match` if `d` is not recursive, and makes no progress if it is |
| `unfold d at h`, then `split at h` | `Γ, h : P (d n) ⊢ G` | one goal per arm of `d`; `h` is about the result of that arm | for a hypothesis about a function defined with `if`, `match` or patterns |
| `rw [d]` | `Γ ⊢ P (d a + d b)` | `Γ ⊢ P (body at a + d b)` | unfolds only the first instance (and its copies), then tries `rfl`; if the argument is bound by `∑` or `∀`, or is missing: "Failed to rewrite using equation theorems for `d`" |
| `rw [← d]` | `Γ ⊢ P (body at a)` | `Γ ⊢ P (d a)` | folds the body back into the name, so that a lemma about `d` matches |
| `rw [f]` (`f` recursive by cases) | `Γ ⊢ P (f (n + 1))` | `Γ ⊢ P (right side of that case)` | one step only. The argument must show a constructor, such as `0`, `n + 1`, `x :: l` or a numeral; on a variable it fails. `rw [← f]` folds one step and prints `f n.succ`, where `n.succ` is `n + 1` |
| `rw [f]` (`f` recursive on a smaller value such as `n / 2`) | `Γ ⊢ P (f n)` | `Γ ⊢ P (if h : n = 0 then … else …)` | follow with `dif_pos` or `dif_neg`. `simp only [f]` loops on a variable `n`; `rfl` and `decide` do not compute `f 5`, but `simp [f]` does |
| `simp only [d]` | `Γ ⊢ P (d a + d b)` | `Γ ⊢ P (body at a + body at b)` | every `d` that has all its arguments, also under binders; substitutes a `let` and computes `(u, v).1`. "`simp` made no progress" if an argument of `d` is missing |
| `simp only [f]` (`f` recursive) | `Γ ⊢ P (f (x :: l))` | the right side of the clause for `x :: l` | repeats while the argument shows a constructor, so it unfolds `f 3` completely |
| `simp only [d, if_pos h]` (`h : c`) | `Γ ⊢ P (d a)`, where the body of `d a` is `if c then u else v` | `Γ ⊢ P u` | unfolds and picks the branch; `if_neg h` for `h : ¬c`. Listing plain `h` gives `if True …` or `if False …`; add `↓reduceIte` to finish |
| `simp only [d] at h ⊢` | `Γ, h : P (d a) ⊢ Q (d b)` | `Γ, h : P (body at a) ⊢ Q (body at b)` | keeps both in the same form for `linarith` and `omega`. Fails only if no place changes; `rw … at h ⊢` and `unfold d at h ⊢` fail if one place does not change |
| `dsimp only [d]` | `Γ ⊢ P (d s).v` | `Γ ⊢ P (body of d for field v)` | unfolds `d` and reduces the projection, see `dsimp only` below |

### simp only

| Tactic | Before | After | Note |
|---|---|---|---|
| `simp only [l₁, l₂]` | `Γ ⊢ G` | `G` rewritten with only the listed names, or `∅` | rewrites every instance, repeatedly, until nothing applies; closes the goal if it becomes `a = a`. Fails with "`simp` made no progress" if nothing applies |
| `simp only [h]` (`h : ∀ x, f x = g x`) | `Γ ⊢ P (∑ x ∈ s, f x)` | `Γ ⊢ P (∑ x ∈ s, g x)` | works under every binder, where `rw` fails; `h` may also be an `↔` |
| `simp_rw [h₁, h₂]` | `Γ ⊢ P (∑ x ∈ s, f x)` | `Γ ⊢ P (∑ x ∈ s, g x)` | like `rw`: uses the equations in the given order; like `simp only`: works under binders |
| `simp only [e]` (`e : m = v`) | `Γ ⊢ P (match m with …)` | the arm for `v` | `rw [e]` leaves `match v with …` in the goal |
| `simp only [h, hp]` (`h : p → a = b`, `hp : p`) | `Γ ⊢ P a` | `Γ ⊢ P b` | `simp only [h]` alone makes no progress, even if `hp` is in `Γ`; `simp only [h hp]` works too |
| `simp only [h]` (`h : ∀ x y, f x y = f y x`) | `Γ ⊢ P (f b a)` | `Γ ⊢ P (f a b)` | an equation that only swaps arguments is used in one direction of a fixed term order, so it cannot loop; on `P (f a b)` it makes no progress |
| `simp only [S.mk.injEq] at h` (`S` a structure) | `Γ, h : S.mk a b = S.mk c d ⊢ G` | `Γ, h : a = c ∧ b = d ⊢ G` | for pairs `Prod.mk.injEq`, for `some a = some b` `Option.some.injEq` |

### simp

| Tactic | Before | After | Note |
|---|---|---|---|
| `simp [d₁, l₁] at h` | `Γ, h : A ⊢ G` | `Γ, h : A' ⊢ G`, with `A'` simplified | closes the goal if `A'` is `False`. An equation that is always true, such as `2 + 2 = 4`, stays as the useless `h : True` |
| `simp at h` (equation between constructors) | `Γ, h : a :: l = b :: m ⊢ G` | `Γ, h : a = b ∧ l = m ⊢ G` | different constructors, such as `some a = none`, close the goal |
| `simp [h]` (`h : c` or `h : ¬c`) | `Γ ⊢ P (if c then a else b)` | `Γ ⊢ P a` or `Γ ⊢ P b` | decides every `if` whose condition is settled by `h` |
| `simp` on a list with known elements | `Γ ⊢ ∀ x ∈ [a, b], P x` | `Γ ⊢ P a ∧ P b` | `∃ x ∈ [a, b], P x` becomes `P a ∨ P b` |
| `simp` on a negated `∀` | `Γ ⊢ ¬∀ x, P x` | `Γ ⊢ ∃ x, ¬P x` | then give the witness with `refine ⟨w, ?_⟩` |
| `push Not at h` | `Γ, h : ¬∃ x, A x ∧ x < 3 ⊢ G` | `Γ, h : ∀ x, A x → 3 ≤ x ⊢ G` | moves `¬` inward: `¬∀` becomes `∃ ¬`, `¬(a ≤ b)` becomes `b < a`. The old name `push_neg` is deprecated |
| `simp +decide` | `Γ ⊢ P (if c then a else b)`, `c` without variables | `Γ ⊢ P a` or `Γ ⊢ P b` | evaluates `c` with `decide`, also through your own definitions; plain `simp` can stop with "made no progress" |
| `simp_all` | `Γ ⊢ G` | hypotheses and goal simplified with one another, or `∅` | closes the goal if the hypotheses contradict each other; `simp_all [d]` also unfolds `d` |

### Restating a goal without lemmas

| Tactic | Before | After | Note |
|---|---|---|---|
| `change T`, `show T` | `Γ ⊢ G` | `Γ ⊢ T` | `T` and `G` must be equal by unfolding and computation (`x + 0` and `x` are, `0 + x` and `x` are not); a hypothesis `a = b` is not used. A `_` in `T` is filled in from `G`. `change T at h` for a hypothesis |
| `dsimp only`, `simp only` (empty list) | `Γ ⊢ P ((fun x => x + 1) a)` | `Γ ⊢ P (a + 1)` | computes only: applies a `fun`, reads `(a, b).1` or `{ p := a, … }.p`, picks the branch of a `match` on a known constructor. Both take `at h` and fail with "made no progress" if nothing changes. Plain `dsimp` uses lemmas too: it turns `[a] ++ [b]` into `[a, b]`, `dsimp only` does not |
| `beta_reduce` | `Γ ⊢ (fun x => P x) a` | `Γ ⊢ P a` | applies a `fun` and does nothing else; needed before `rw`, which cannot rewrite under the `fun` |
| `symm` | `Γ ⊢ a = b` | `Γ ⊢ b = a` | also for `≠`, `↔`, `Disjoint` and `≡ … [MOD n]`, not for `<` or `≤`; `symm at h` for a hypothesis; as a term: `h.symm` |

### Substituting a variable

| Tactic | Before | After | Note |
|---|---|---|---|
| `subst h` (`h : x = e` or `h : e = x`) | `Γ, x, h : x = e ⊢ P x` | `Γ ⊢ P e` | `x` must be a local variable; it is replaced by `e` everywhere, then `x` and `h` disappear. `obtain rfl := h` does the same |
| `subst h` (`h : a = b`, both variables) | `Γ, a, b, h : a = b ⊢ Q a b` | `Γ, a ⊢ Q a a` | the left name stays; the pattern `rfl` does the same |
| `subst h` (fails) | `h : x + 1 = n * 2`, or `h : x = x + n` | error "invalid equality proof", or "'x' occurs at" | one side must be a plain variable that does not occur in the other side: name the equation and use `rw`. Also fails for `h : a ↔ b` and for a name made by `set` |
| `subst h` instead of `rw [h]` | `Γ, i : Fin n, h : n = 3 ⊢ Q n i` | `Γ, i : Fin 3 ⊢ Q 3 i` | `rw [h]` fails here with "motive is not type correct", because the type of `i` mentions `n`; `subst` changes that type too |
| `subst_vars` | `Γ, h₁ : x = y + 1, h₂ : y = 0 ⊢ P x` | `Γ ⊢ P (0 + 1)` | does `subst` with every hypothesis that allows it; `subst h₁ h₂` for a list of your choice |
| `rintro rfl` | `Γ ⊢ x = e → P x` | `Γ ⊢ P e` | on `a ≠ b` (`a`, `b` variables) the goal becomes `False` and `b` becomes `a` |
| `obtain rfl : x = e := by tac` | `Γ ⊢ P x` | `Γ ⊢ P e` | proves the equation first, often with `by omega` |
| `obtain ⟨x, hx, rfl⟩ := h` | `Γ, h : ∃ x ∈ s, f x = y ⊢ P y` | `Γ, x : α, hx : x ∈ s ⊢ P (f x)` | `rfl` in the place of an equation uses it at once. Also for `h : y ∈ f '' s` (`f '' s` is the image of the set `s`) |
| `obtain ⟨c, rfl⟩ := h` | `Γ, h : b ∣ n ⊢ P n` (`n` a variable) | `Γ, c : ℕ ⊢ P (b * c)` | `b ∣ n` unfolds to `∃ c, n = b * c` |
| `obtain rfl \| rfl := h` | `Γ, h : x = a ∨ x = b ⊢ P x` | `Γ ⊢ P a \| Γ ⊢ P b` | one goal per value. If `a` is a variable too, the first goal is `P x`, with `a` replaced by `x`. `rfl \| h` substitutes in the first case only |
| `obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩` | `Γ, h : ¬n < 4 ⊢ P n` | `Γ, m : ℕ, h : ¬m + 4 < 4 ⊢ P (m + 4)` | writes a large enough `n` as a sum, so that no `ℕ` subtraction is left |

### Fractions, casts and numbers

| Tactic | Before | After | Note |
|---|---|---|---|
| `field_simp` | `Γ, hb : b ≠ 0 ⊢ a / b + c = 1` | `Γ, hb : b ≠ 0 ⊢ a + b * c = b` | multiplies out denominators and cancels common factors; may close the goal, otherwise finish with `ring`. `field_simp at h` does it in `h` |
| `rw [div_le_iff₀ hc]` (`hc : 0 < c`) | `Γ ⊢ a / c ≤ b` | `Γ ⊢ a ≤ b * c` | clears a denominator; `div_lt_iff₀` for `<` |
| `rw [le_div_iff₀ hc]` (`hc : 0 < c`) | `Γ ⊢ a ≤ b / c` | `Γ ⊢ a * c ≤ b` | `lt_div_iff₀` for `<` |
| `rw [eq_div_iff hc]` (`hc : c ≠ 0`) | `Γ ⊢ a = b / c` | `Γ ⊢ a * c = b` | `div_eq_iff hc` is for `b / c = a`; from `h : 0 < c` use `h.ne'` |
| `push_cast` | `Γ ⊢ P ↑(n * m + 1)` | `Γ ⊢ P (↑n * ↑m + 1)` | `↑` is a cast, such as `ℕ` to `ℝ`; it moves in to the variables, so `ring` and `linarith` can use the terms. Also `at h` |
| `push_cast [Nat.cast_sub h]` (`h : m ≤ n`) | `Γ ⊢ P ↑(n - m)` | `Γ ⊢ P (↑n - ↑m)` | plain `push_cast` leaves `↑(n - m)`, because `-` on `ℕ` stops at 0 |
| `norm_num` that does not close | `Γ ⊢ max (120 - 100) 0 * r + r * 0 ≤ 20 * 20` | `Γ ⊢ 20 * r ≤ 400` | plain `simp` leaves this `max` and `20 * 20` as they are |
| `norm_num at h` | `Γ, h : r ≤ max (1 / 2 + 1) 1 ⊢ G` | `Γ, h : r ≤ 3 / 2 ⊢ G` | computes with the numbers in `h`, `max` and `min` included. `norm_num at h₁ h₂` and `norm_num at *` take several places |
| `match_scalars` | `Γ ⊢ r • (v + w) - s • v = (r - s) • v + r • w` (`v`, `w` vectors) | `Γ ⊢ r * 1 - s * 1 = (r - s) * 1 \| Γ ⊢ r * 1 = r * 1` | one equation of coefficients per vector. Then `all_goals ring`, or use a hypothesis about the coefficients |

**What `field_simp` must know.** Each denominator `d` needs `d ≠ 0` or `0 < d` in the context.

- It finds by itself: `a + b ≠ 0` from `0 < a` and `0 < b`; `a - b ≠ 0` from `a ≠ b`; `↑n + 1 ≠ 0`; and `↑n ≠ 0` from
  `0 < n` in `ℕ`.
- It does not find: `a - b ≠ 0` from `b < a` (add `have h : a - b ≠ 0 := sub_ne_zero.2 hb.ne'` with `hb : b < a`), or a
  fact under a `∀` (add the instance with `have`).
- For `≤` and `<` it needs the sign: `hb : 0 < b` turns `a / b ≤ c` into `a ≤ b * c`; with only `hb : b ≠ 0` the division
  stays.
- If the fact is missing, the division stays and there may be no error.

## Naming a term

| Tactic | Before | After | Note |
|---|---|---|---|
| `generalize e = x` | `Γ, h : P e ⊢ Q e` | `Γ, h : P e, x ⊢ Q x` | every `e` in the goal becomes a new variable, and nothing is known about `x`. If `e` does not occur, there is no error |
| `generalize hx : e = x` | `Γ ⊢ Q e` | `Γ, x, hx : e = x ⊢ Q x` | keeps the equation |
| `generalize e = x at h` | `Γ, h : P e, k : R e ⊢ Q e` | `Γ, k : R e, x, h : P x ⊢ Q x` | also changes the goal; hypotheses that are not listed keep `e`. `at *` changes all of them |
| `set x := e with hx` | `Γ ⊢ P e` | `Γ, x : T := e, hx : x = e ⊢ P x` | also writes `x` for `e` in every hypothesis; `x` keeps its value, unlike after `generalize hx : e = x` |
| `let y : T := e` | `Γ ⊢ G` | `Γ, y : T := e ⊢ G` | the value stays visible: `rfl` and `omega` use it, `rw` and plain `simp` do not; `simp only [y]` replaces `y` by `e`. After `have y : T := e` the value is lost |
| `obtain ⟨k, hk⟩ : ∃ k, P k := ⟨e, pf⟩` | `Γ ⊢ G` | `Γ, k : α, hk : P k ⊢ G` | a short name for the term `e`. Lean forgets that `k` is `e`, so put `k = e` into `P` if you need it |

## Closing

| Tactic | Closes | Note |
|---|---|---|
| `rfl` | `a = a` up to unfolding definitions | fails on a definition that unfolds to `∀ …`: use `intro` first. The message is "Expected the goal to be a binary relation", or "No `[refl]` lemma registered" if the definition has two arguments |
| `decide` | a decidable statement with concrete values | not for `ℝ` or `ℂ` |
| `norm_num` | numeric equalities and inequalities | handles `⁻¹`, `/` and casts of numerals |
| `ring` | commutative-ring identities | treats `√x` and `x⁻¹` as unknowns: it proves neither `√a * √a = a` nor `a * a⁻¹ = 1` |

### Closing with a proof term

The terms themselves are in [Small proof terms](#small-proof-terms).

| Tactic | Closes | Note |
|---|---|---|
| `exact e` | a goal that `e` proves | compares up to unfolding definitions, so `h : P xs` closes `P ([] ++ xs)`. It does no arithmetic: `h : n + 1 = 3` does not close `1 + n = 3` |
| `exact h a ha` | `Q a`, from `h : ∀ x, P x → Q x` and `ha : P a` | a `∀` or `→` hypothesis is used like a function; also for an induction hypothesis |
| `exacts [e₁, e₂]` | the goals `G₁ \| G₂`, in order | Mathlib only; in a file without imports it is an "unknown tactic" |
| `exact ⟨h₁, h₂⟩` | `A ∧ B` | parts can be `by` blocks: `⟨by omega, h⟩`. Also closes `x ∈ {y \| A y ∧ B y}` |
| `exact ⟨w, h₁, h₂⟩` | `∃ x, A x ∧ B x`, also `∃ x ∈ l, B x` | first the witness `w`, then one proof per part. In `⟨_, h₁, h₂⟩` Lean reads the witness off `h₁` |
| `exact .inl h`, `exact .inr h` | `A ∨ B`, from a proof of `A`, or of `B` | also `x ∈ A ∪ B` for `Set`, not for `Finset`. `refine .inr ?_` leaves the goal `B` |
| `exact absurd h hn` | any goal, from `h : A` and `hn : ¬A` | with `False` as goal, `exact hn h` is enough; `a ≠ b` means `a = b → False`. If `h` is a false concrete statement such as `(0 : Fin 32) = 16`, use `exact absurd h (by decide)` |
| `exact h.elim` | any goal, from `h : False` | also when `h` computes to `False`, such as `x ∈ (∅ : Set α)` |
| `exact .refl` | `Relation.ReflTransGen r a a` (a run with zero steps) | the two states must be equal by computation; otherwise "Type mismatch" |
| `exact le_rfl` | `a ≤ a` | also when the sides are equal by computation, such as `a + 0 ≤ a` |
| `exact_mod_cast h` | a goal that is `h` up to casts between `ℕ`, `ℤ`, `ℚ`, `ℝ` | moves casts through `+`, `*`, `∑`, `≤`, `<` and numerals. Also in `have h' : (0 : ℝ) < n := by exact_mod_cast hn`. Not from `n / m` or `n - m` in `ℕ` to `ℝ`: there the operations differ |
| `simpa [l₁] using h` | a goal that agrees with `h` after `simp [l₁]` on both | on failure it reports both simplified forms: "Type mismatch: After simplification, term h has type …". `simpa only [l₁] using h` uses only the listed lemmas |
| `rwa [h]` | a goal that is a hypothesis after `rw [h]` | `rw [h]`, then `assumption` |
| `rwa [h] at k` | a goal that is `k` after `rw [h] at k` | |

### Linear and nonlinear arithmetic

| Tactic | Closes | Note |
|---|---|---|
| `omega` | linear `=`, `≠`, `<`, `≤` over `ℕ`, `ℤ` and `Fin n`, joined by `∧`, `∨`, `¬`, `→`, `↔` | uses the hypotheses, also an `∃`. Closes any goal, even one over `ℝ`, if the `ℕ`/`ℤ` hypotheses contradict each other. Does not read facts about `ℝ` |
| `omega` with other operations | `-` on `ℕ` (stops at 0), `min`, `max`, `/` and `%` by a numeral, `4 ∣ a`, casts `ℕ → ℤ`, `Int.toNat` | knows `↑i < n` for `i : Fin n`. Over a concrete `Fin 5` it also proves equations with `+`, which wraps around |
| `omega` with unknown terms | goals in which a term such as `f a`, `s.card`, `l.length`, `a * b` or `x / n` (`n` a variable) counts as one unknown number | it knows nothing else about that term, so `x % n < n` fails: add `Nat.mod_lt` with `have`. `a * b` and `b * a` are different unknowns. `k * (a + 1)` and `k * a` are unrelated: add `have := Nat.mul_succ k a`. `(a :: l).length` needs `simp` first |
| `omega` and `∀` | `⊢ ∀ j, j < a → j ≤ a` | a `∀` in the goal is fine. A hypothesis `h : ∀ j, …` is ignored: add `have := h a` first |
| `omega` and definitions | nothing hidden behind a `def` or `abbrev` | `unfold D` or `simp only [D]` first. It also does not read `a ∈ Finset.range b` or `a ∈ Set.Icc 1 3`: `simp at h` first |
| `split_ifs <;> omega` | `a + (if p then 2 else 3) ≤ a + 3` over `ℕ` | `omega` alone treats an `if` with values in `ℕ` as one unknown and fails. `split_ifs <;> linarith` does the same over `ℝ` |
| `linarith` | `<`, `≤`, `=`, `≠` or `False` over an ordered field (`ℝ`, `ℚ`), if it follows by adding hypotheses, each times a number | also any goal if the hypotheses contradict each other. Reads `¬a ≤ b` and both halves of `h : A ∧ B`. Does not prove a goal `A ∧ B` |
| `linarith [h x, t]` | the same, with the extra facts `h x` and `t` | needed for what `linarith` does not do itself: pick a value for a `∀`, apply an implication (`H h₀`), or multiply two hypotheses (`mul_le_mul_of_nonneg_left h hx`). It does not unfold definitions either: for `h : D` with `D` a definition for `A ∧ B`, or `h : x ∈ Set.Icc a b`, pass `h.1`, `h.2` |
| `linarith` with products | `h : 0 ≤ a * (x - y) ⊢ a * y ≤ a * x` | it multiplies out first, then counts each product as one unknown, in any factor order. It never multiplies a hypothesis by a variable. `a * (b / c)` and `a * b / c` are different unknowns, and `(a + b) / c` is split only if `c` is a number |
| `push_cast; linarith` | `h : (k : ℝ) ≤ a ⊢ ((k + 1 : ℕ) : ℝ) ≤ a + 1` | `linarith` alone fails: `((k + 1 : ℕ) : ℝ)` is an unknown that has nothing to do with `(k : ℝ)` |
| `nlinarith` | what `linarith` closes after pairs of facts have been multiplied | example: `h : a ≤ b, hc : 0 ≤ c ⊢ c * a ≤ c * b`. The pairs come from the hypotheses, the listed facts and the negated goal. Does not prove an `∨` |
| `nlinarith [sq_nonneg (a - b)]` | `2 * a * b ≤ a ^ 2 + b ^ 2` | fails without the hint. For a product of three factors, pass one product: `nlinarith [mul_pos ha hb]` closes `0 < a * b * c` |
| `positivity` | `0 < e`, `0 ≤ e`, `e ≠ 0` | reads the sign off the parts of `e`: `+ * /`, even powers, `exp`, norms, casts from `ℕ`, sums, `if`; for variables it uses hypotheses such as `0 < x`, `2 ≤ x`, `x ≠ 0` |
| limits of `positivity` | | `b - a` needs exactly `a < b` or `a ≤ b` in the context. It fails on `0 ≤ x * x` for a real `x` of unknown sign (`x ^ 2` works), on a `def`, and on facts inside `∧` or `∀`. If the left side is not `0`: "not a positivity goal" |

### Algebraic identities

| Tactic | Closes | Note |
|---|---|---|
| `ring` with `/` | `(a + b) / c = a / c + b / c` | `/ c` is `* c⁻¹`, so no hypothesis is needed. Cancelling `c * c⁻¹` needs `c ≠ 0`: use `field_simp` |
| `ring` with the message "Try this: ring_nf" | sometimes the goal, e.g. `f (a + b) = f (b + a)` | the first method failed and `ring_nf` ran instead. If there is no error, the goal is closed; write `ring_nf` to avoid the message |
| `linear_combination c * h₁ + d * h₂` | an equation `u = v` (`h₁ : p = q`, `h₂ : r = s`) | `ring` must prove `u - v = c * (p - q) + d * (r - s)`. `c` and `d` may contain variables, which `linarith` cannot find. On failure it says "ring failed" and shows what is left; a doubled remainder often means a wrong sign |
| `linear_combination c * h` | also `u ≤ v` from `h : p ≤ q` or `h : p < q` | `c` must be visibly `≥ 0`, else "could not establish the nonnegativity of …". A variable `c` needs `0 ≤ c` in the context |
| `abel` | equations that only reorder and cancel `+` and `-` | works in every commutative additive group, also for functions, and for vectors, where `ring` fails; ignores hypotheses; a product is one unknown, so `a * b` and `b * a` differ |
| `module` | an equation of vectors whose coefficients agree by `ring` | example: `r • (v + w) - s • v = (r - s) • v + r • w`. `ring` fails here. `module` does not use hypotheses: for those take `match_scalars` |
| `ac_rfl` | equations that only reorder and regroup one operation | also under `∑`, and for `∪` or `∧`; cannot distribute |

### Logic and search

| Tactic | Closes | Note |
|---|---|---|
| `trivial` | `True`, `x ∈ Set.univ`, a goal that is a hypothesis, `a = a`, `a ≤ a`, `2 < 5` in `ℕ` or `ℤ` | also an `∧` of such goals; not `0 + a = a`, not `2 < 5` in `ℝ`, not `A ∨ B` |
| `contradiction` | any goal, from an impossible hypothesis | `none = some v`, `v ∈ []`, `3 < 2`, or both `h : A` and `h' : ¬A`; not `v < 2` with `2 ≤ v` (use `omega`) |
| `simp at h`, `norm_num at h` | any goal, if `h` simplifies to `False` | for example `h : x ∈ []` or `h : some a = none`; with `norm_num` also a false statement about numbers, such as `h : (0 : ℝ) = 1 + 1` |
| `norm_num [d, h]` | what `simp [d, h]` closes, and comparisons of numbers | with `d : ℝ := 100` it closes `d ≤ 101`; `simp [d]` stops at `100 ≤ 101` |
| `decide` on `∀` or `∃` | `∀ n < 4, P n`, and `∀` or `∃` over a finite type, such as `∀ v : Fin 3 → ZMod 2, …` | tries every case; also `∧`, `∨`, `¬`, `→`; a large search fails with "maximum recursion depth has been reached" |
| `decide +revert` | a goal with finite variables in the context | moves the variables (and hypotheses about them) into the goal first; plain `decide` fails there |
| `tauto` | goals that follow from the context by the logic of `∧ ∨ ¬ → ↔` | for example `(A ∨ B) ∧ ¬C ⊢ A ∨ B ∧ ¬C`; other statements, such as `x ∈ s` or `a < b`, are unknowns to it, so `¬a < b ⊢ b ≤ a` fails |
| `simp only [Finset.mem_inter]`, then `tauto` | set identities, element by element | alone, `tauto` does not look inside `x ∈ s ∩ t`, `x ∈ {y \| …}`, your definitions, or a `Bool` `&&`: open these first, with `Finset.mem_inter`, `Set.mem_union`, `Bool.and_eq_true`, `unfold d` and similar |
| `tauto` with `=`, `∃`, `∀` | `a = b ⊢ b = a`, and simple `∃` goals such as `∃ x, P x ∧ Q x ⊢ ∃ x, Q x ∧ P x` | it does not chain `a = b` and `b = c`, does not rewrite with an equation, and fails on `∀ x, P x ∧ Q x ⊢ ∀ x, Q x ∧ P x`: there do `intro x` and `have := h x` first |
| `aesop` | goals made of `∧`, `∨`, `∃`, `→`, `∈` | searches with the context; does not unfold your definitions: run `unfold d` first |
| `grind` | goals that follow from the context by case splits, equations, `∀` facts and linear arithmetic | knows `max`, `if`, `some`/`none`, list and `Finset` membership, `Function.update`. Closes the goal or fails; does no induction and does not unfold your definitions |
| `grind [d, l]` | the same, with the definition `d` unfolded and the lemma `l` used | a definition you leave out is an unknown function to `grind`. It does not split a `Bool` variable by itself: `grind [d, cases Bool]` |
| `fun_prop` | `Continuous f`, `Measurable f`, `Differentiable ℝ f`, … for `f` built from known functions | reads facts such as `hg : Continuous g` from the context. Does not look inside your definitions: `unfold` them first. For `1 / g x` it needs a fact such as `∀ x, g x ≠ 0` in the context |
| `finiteness` | `x ≠ ⊤` and `x < ⊤` in `ℝ≥0∞` (the reals `≥ 0` with infinity `⊤`) | needs `≠ ⊤` or `< ⊤` facts for the variables |
| `infer_instance` | a type-class goal such as `Finite T` or `IsProbabilityMeasure μ` | uses registered instances and the context; does not look inside a `def`, so `unfold` it first |

**When `decide` fails.**

- "proved that the proposition … is false": the statement is wrong.
- "Expected type must not contain free variables": the goal still has a variable from the context. Use `decide +revert`,
  or `revert` it first.
- "failed to synthesize Decidable …": Lean has no test for the statement, such as `∃ x : ℕ, …` (give the witness first)
  or your own `Prop` definition (`unfold` it first).

## Seeing the state

| Command | Shows |
|---|---|
| infoview (cursor after a tactic) | goals at that point |
| `trace_state` | all current goals, as a message at that line, also when you run `lake env lean` on the file; it changes nothing |
| `#eval e` | the value of `e`, a command outside proofs; fails if `e` uses `sorry` or is `noncomputable` |
