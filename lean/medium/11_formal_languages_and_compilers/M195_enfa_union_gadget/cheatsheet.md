# M195 · Union of two ε-NFAs: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `intro`, `have`, `exact`, `constructor`, and patterns such as
`⟨x, hx⟩`. E128 (running a DFA on a word) introduces words and languages; the parts you need are repeated here.
**New here:** ε-NFAs, paths and induction on a path, and states that are tagged with `.inl` or `.inr`.

- **A word** is a list of letters, `w : List α`, where `α` is the alphabet. **A language** is a set of words.
- **An ε-NFA** `M : εNFA α σ` is a structure with three fields. `M.step s a : Set σ` is the set of states that one
  edge labelled `a` can lead to from `s`; the label `a : Option α` is a letter `some c`, or `none` for an ε-move,
  which reads nothing. `M.start` and `M.accept` are sets of states.
- **A path** `M.IsPath s t x` leads from `s` to `t`, and `x : List (Option α)` lists the labels of its edges.
  Dropping every `none` from `x` leaves the word that the path spells: `[none, some c, none]` spells `[c]`.
- `M` accepts `w` if **some** path from a state in `M.start` to a state in `M.accept` spells `w`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Prop → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `G` is a goal that the step does not touch.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{α σ τ : Type}` are any types: `α` is the alphabet, `σ` and `τ` are
  types of states. A function `f : τ → σ` stands for `.inl` or `.inr`, which turn a state of one automaton into a
  state of the union.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's own automata: in `climb : εNFA Bool ℕ` an ε-move stays in `n` and a letter leads to `n + 1`; it starts
in 0 and accepts in 1. In `sink : εNFA Bool (Option ℕ)` the state `none` is dead: every edge out of it leads back
to it. `none` is also the only start state, and `some 0` the only accepting one.

## Reading the goals

| You see | It means |
|---|---|
| `M.accepts` | the language of `M`: a set of **words** |
| `M.accept` | the accepting states of `M`: a set of **states** |
| `L + K` | for languages: the union, all words in `L` or in `K` |
| `M.IsPath s t x` | a path from `s` to `t` whose edges are labelled `x` |
| `a :: x` | the list with first element `a`, followed by the list `x` |
| `x.reduceOption` | the word spelled by `x`: every `none` dropped, every `some c` replaced by `c` |
| `∃ s₁ s₂ x', … ∧ …` | there are `s₁`, `s₂` and `x'` such that all the parts joined by `∧` hold |
| `σ₁ ⊕ σ₂` | the type `Sum σ₁ σ₂`: a value is `.inl s` with `s : σ₁`, or `.inr s` with `s : σ₂` |
| `Sum.inl s` | how Lean prints `.inl s` |
| `f '' A` | the set of all `f a` with `a ∈ A` (the *image* of `A`) |
| `A ∪ B` | the union of two sets: `p ∈ A ∪ B` means `p ∈ A ∨ p ∈ B` |
| `s✝` | a name that Lean made up; you cannot type it |

---

## Part 1 · `union_accepts`

Statement: `(union M₁ M₂).accepts = M₁.accepts + M₂.accepts`. The two automata side by side accept a word exactly
when one of them does.

Acceptance is about a path, so the work is to compare paths of the union with paths of `M₁` and `M₂`. Prove that
first, for all states and labels. An accepted word is then one special case.

### From languages to paths

**R1 · `ext w`** changes the **goal and the context**: two languages are equal when they contain the same words.
Placeholders: `{α : Type} (L K : Language α)`.

| Before | After |
|---|---|
| `⊢ L = K` | `w : List α ⊢ w ∈ L ↔ w ∈ K` |

**R2 · `rw [Language.mem_add]`** changes the **goal**. The lemma is `w ∈ L + K ↔ w ∈ L ∨ w ∈ K`. Placeholders:
`{α : Type} (L K : Language α) (w : List α)`.

| Before | After |
|---|---|
| `⊢ P (w ∈ L + K)` | `⊢ P (w ∈ L ∨ w ∈ K)` |

**R3 · `simp only [εNFA.mem_accepts_iff_exists_path]`** changes the **goal**. The lemma says that `w ∈ M.accepts`
holds exactly when there are a state `s₁` in `M.start`, a state `s₂` in `M.accept` and labels `x'` that spell `w`,
with a path from `s₁` to `s₂`. `simp only` rewrites every place that matches; `rw` with the same lemma would
rewrite for one automaton only. Placeholders: `(M : εNFA α σ) (N : εNFA α τ) (w : List α)`.

| Before | After |
|---|---|
| `⊢ w ∈ M.accepts → w ∈ N.accepts` | `⊢ (∃ s₁ s₂ x', s₁ ∈ M.start ∧ s₂ ∈ M.accept ∧ x'.reduceOption = w ∧ M.IsPath s₁ s₂ x') → ∃ s₁ s₂ x', s₁ ∈ N.start ∧ s₂ ∈ N.accept ∧ x'.reduceOption = w ∧ N.IsPath s₁ s₂ x'` |

### Taking `∃`, `∧`, `∨` and `∪` apart

**R4 · `rintro ⟨s, x, hs, hx⟩`** changes the **goal and the context**. It is `intro` with a pattern: the objects
and the proofs inside an `∃ … ∧ …` get names. With `rintro (h | h)` on `A ∨ B → G` it changes the **goal list**: one
goal for each side. Placeholders: `(A : σ → Prop) (B : σ → β → Prop)`, and in the second row `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ (∃ s x, A s ∧ B s x) → G` | `s : σ, x : β, hs : A s, hx : B s x ⊢ G` |
| `⊢ A ∨ B → G` | `h : A ⊢ G`, `h : B ⊢ G` |

**R5 · `rcases h with h | h`** changes the **goal list**: `h` says that `p` is in one of two sets, and there is
one goal for each. The sides can carry a pattern, as in `rcases h with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩` (R10; if `p` is
already tagged, write `e` for `rfl` and go on with R12).
Placeholders: `(A B : Set σ) (p : σ)`.

| Before | After |
|---|---|
| `h : p ∈ A ∪ B ⊢ G` | `h : p ∈ A ⊢ G`, `h : p ∈ B ⊢ G` |

### Paths

`IsPath` is an inductive proposition with two constructors: `nil` (a path without edges) and `cons` (an edge,
followed by a path).

**R6 · `exact .nil s`** **closes** the goal that there is a path without edges from `s` to `s`. The full name is
`εNFA.IsPath.nil`. Placeholders: `(M : εNFA α σ) (s : σ)`.

| Before | After |
|---|---|
| `⊢ M.IsPath s s []` | no goals |

**R7 · `refine .cons t _ _ _ _ ?_ ?_`** changes the **goal list**: a path whose first label is `a` becomes its
first edge, from `s` to `t`, and the remaining path from `t`. The full name is `εNFA.IsPath.cons`. Its five
explicit arguments are `t s u a x`, and Lean finds the last four from the goal. If you have both proofs, write
`exact .cons _ _ _ _ _ h1 h2`. Placeholders: `(s t u : σ) (a : Option α) (x : List (Option α))`.

| Before | After |
|---|---|
| `⊢ M.IsPath s u (a :: x)` | `⊢ t ∈ M.step s a`, `⊢ M.IsPath t u x` |

**R8 · `induction h with | nil s => … | cons t s u a x hstep hp ih => …`** changes the **goal list**: one goal for
a path without edges, and one for a path with an edge `hstep` in front of a path `hp`. The induction hypothesis
`ih` is the statement for the path `hp`, so it starts in `t`, not in `s`. In the pattern the middle state `t` comes
first. Placeholders: `(Q : σ → σ → List (Option α) → Prop)` and `h : M.IsPath s u x`.

| Before | After |
|---|---|
| `h : M.IsPath s u x ⊢ Q s u x` | `s : σ ⊢ Q s s []`, `hstep : t ∈ M.step s a, hp : M.IsPath t u x, ih : Q t u x ⊢ Q s u (a :: x)` |

The two states and the labels in `h` must be variables. If the start state is not one, see W2.

### States of a given form

**R9 · `rintro a rfl`** changes the **goal and the context**: it names `a`, and uses the equation `p = f a` at once,
by writing `f a` for `p` everywhere. Placeholders: `(f : τ → σ) (Q R : σ → Prop) (p : σ)`.

| Before | After |
|---|---|
| `hR : R p ⊢ ∀ (a : τ), p = f a → Q p` | `a : τ, hR : R (f a) ⊢ Q (f a)` |

**R10 · `obtain ⟨a, ha, rfl⟩ := h`** changes the **goal and the context**. `h : y ∈ f '' A` holds an `a`, a proof
`ha : a ∈ A` and a proof of `f a = y`; `rfl` writes `f a` for `y` everywhere. The other way round, `⟨a, ha, rfl⟩` is
a proof of `f a ∈ f '' A` (second row, with `exact`). `rfl` in the pattern needs a variable `y`; if `y` is already of
the form `f c`, name the equation instead (R12). Placeholders: `(f : τ → σ) (A : Set τ) (y : σ)`.

| Before | After |
|---|---|
| `h : y ∈ f '' A ⊢ Q y` | `a : τ, ha : a ∈ A ⊢ Q (f a)` |
| `ha : a ∈ A ⊢ f a ∈ f '' A` | no goals |

**R11 · `obtain ⟨b, rfl, hb⟩ := H c rfl`** changes the **goal and the context**. `H` is a fact for every `a` with
`f c = f a`. You choose `a := c`; the equation is then `f c = f c`, and `rfl` proves it. The result says that `q` is
`f b` for some `b`, and the `rfl` in the pattern writes `f b` for `q`. Placeholders:
`(f : τ → σ) (B : τ → τ → Prop) (c : τ) (q : σ)`.

| Before | After |
|---|---|
| `H : ∀ (a : τ), f c = f a → ∃ b, q = f b ∧ B a b ⊢ Q q` | `b : τ, hb : B c b ⊢ Q (f b)` |

**R12 · `cases e`** uses an equation `e` between two tagged values. If the tags agree, it changes the **goal and the
context**: the values under the tags are equal, so two names become one. The name introduced **later** disappears,
whichever side of `e` it is on: `b` in the first row, `a` in the third. If the tags differ, the equation is
impossible, and `cases e` **closes** the goal. Placeholders: `(a b : σ)`, then `(a : σ) (b : τ)`, then
`(A : Set σ) (c : σ)`.

| Before | After |
|---|---|
| `k : Q a, e : Sum.inl a = Sum.inl b ⊢ Q b` | `k : Q a ⊢ Q a` |
| `e : Sum.inl a = Sum.inr b ⊢ G` | no goals |
| `ha : a ∈ A, e : Sum.inl a = Sum.inl c ⊢ Q c` | `ha : c ∈ A ⊢ Q c` |

The third row starts from `h : Sum.inl c ∈ Sum.inl '' A`, a state that is already tagged. `obtain ⟨a, ha, e⟩ := h`
gives `ha` and `e`; with `rfl` in place of `e` it would fail.

### Building the result

**R13 · `exact .inl h`** **closes** `A ∨ B` from `h : A`, and `.inr h` closes it from `h : B`. The same terms prove
membership in `A ∪ B`. An `∃` with several `∧` is closed by one bracket `⟨…⟩`: first the objects, then the proofs,
in the order of the goal. These terms nest: `.inl ⟨a, ha, rfl⟩` proves `f a ∈ f '' A ∪ B`. Placeholders:
`(A B : Prop)`, then `(A B : Set σ) (p : σ)`, then `(A B : σ → Prop)`.

| Before | After |
|---|---|
| `h : A ⊢ A ∨ B` | no goals |
| `h : p ∈ B ⊢ p ∈ A ∪ B` | no goals |
| `hs : A s, ht : B s ⊢ ∃ p, A p ∧ B p` | no goals |

### Worked combinations (W1–W4, on automata that are not the exercise's)

**W1: a fact about every path, by induction on the path** (R8). No path of `climb` leads down: `s ≤ u`. In the
second case `cases a` splits the label into ε and a letter, and `change` shows what `hstep` says. `omega` closes
both goals, using `ih`:

| ε-move | letter |
|---|---|
| `hstep : t ∈ climb.step s none, ih : t ≤ u ⊢ s ≤ u` | `hstep : t ∈ climb.step s (some b), ih : t ≤ u ⊢ s ≤ u` |

**W2: paths whose first state has a given form.** "Every path of `sink` that starts in `none` ends in `none`."
`induction` refuses `h : sink.IsPath none q x`, because `none` is not a variable. So the path starts in a variable
`p`, and `p = none` is an equation in the goal:

| Before `induction h` | The case with one more edge |
|---|---|
| `h : sink.IsPath p q x ⊢ p = none → q = none` | `hstep : r ∈ sink.step p a, ih : r = none → q = none ⊢ p = none → q = none` |

`ih` now asks for the same equation about the next state `r`. `rintro rfl` writes `none` for `p` in `hstep`, and
`hstep` then gives that equation:

| After `rintro rfl` | After `change r = none at hstep` |
|---|---|
| `hstep : r ∈ sink.step none a ⊢ q = none` | `hstep : r = none ⊢ q = none` |

**W3: from paths to the language.** `sink` accepts nothing. R3, then R4 takes the accepting path apart, then W2:

```lean-goal
⊢ w ∈ sink.accepts → False
⊢ (∃ s₁ s₂ x', s₁ ∈ sink.start ∧ s₂ ∈ sink.accept ∧ x'.reduceOption = w ∧ sink.IsPath s₁ s₂ x') → False
```

At the end `hq : none = some 0`, and `cases hq` closes the goal (R12).

**W4: a word is accepted.** For `[true] ∈ climb.accepts` you choose the states and the labels:
`refine ⟨0, 1, [none, some true], rfl, rfl, rfl, ?_⟩`. The path remains, and R7 takes off one edge at a time:

```lean-goal
⊢ ∃ s₁ s₂ x', s₁ ∈ climb.start ∧ s₂ ∈ climb.accept ∧ x'.reduceOption = [true] ∧ climb.IsPath s₁ s₂ x'
⊢ climb.IsPath 0 1 [none, some true]
⊢ climb.IsPath 0 1 [some true]
⊢ climb.IsPath 1 1 []
```

---

## Traps

- `induction h` for a path that starts in `.inl s` fails with "Invalid target: Index in target's type is not a
  variable". Use a variable for the start and an equation after the path (W2).
- Do not `intro` the state and the equation before `induction h`. It runs, but `ih` then speaks only about the state
  `s` you fixed (`ih : r = Sum.inl s → …`), and the next state `r` is usually another one. Keep `∀ s, p = .inl s → …`
  in the goal.
- "A path from `.inl s` to `.inl t` is a path of `M₁`" is true but too weak. In step 4 you know only that the last
  state is accepting, so you also have to exclude a path from `.inl s` to some `.inr t'`.
- `rw [Set.mem_image] at hstep` fails with "Did not find an occurrence of the pattern", because the image is hidden
  inside `(union M₁ M₂).step (Sum.inl s) a`. `obtain`, `rcases` and `⟨…⟩` unfold `union` by themselves.
  `simp only [union] at hstep` shows the image, if you want to see it.
- `hstep : … ∈ (union M₁ M₂).step …` has a plain image, but `start` and `accept` are unions of two images. A proof
  that `.inl s` is in one of them needs a side first: `.inl ⟨s, hs, rfl⟩`. Without it Lean says "Invalid `⟨...⟩`
  notation … has more than one constructor".
- In step 4, after `inv₁` has replaced the last state by `.inl t`, the pattern `⟨t', ht', rfl⟩` on
  `hq : Sum.inl t ∈ (union M₁ M₂).accept` fails: "Tactic `subst` failed: invalid equality proof, it is not of the
  form (x = t) or (t = x)", for `Sum.inl t' = Sum.inl t`. `rfl` in a pattern works only if one side is a variable.
  Write `⟨t', ht', e⟩`, then `cases e` (R12).
- After that `cases e`, using `t'` gives "Unknown identifier `t'`": the later name is gone, and `ht'` is now about `t`.
- `rw [εNFA.mem_accepts_iff_exists_path]` rewrites for `union M₁ M₂` only. Use `simp only` (R3), and use it after R2:
  before that, `M₁.accepts` is hidden inside the `+`.
- `simp [εNFA.mem_accepts_iff_exists_path]`, without `only`, also splits every `∃` over `σ₁ ⊕ σ₂` into two, and the
  patterns of steps 4 and 5 no longer fit.
- `rintro h | h` without the outer parentheses is a syntax error: "unexpected token '|'".
- Leave `x.reduceOption = w` alone. The labels are the same list on both sides, so its proof is passed on unchanged.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add a fact | `have h : T := by …` | TACTIC_STATES |
| language equation → one word | `ext w` | R1 |
| `w ∈ L + K` → `∨` | `rw [Language.mem_add]` | R2 |
| `w ∈ M.accepts` → an accepting path | `simp only [εNFA.mem_accepts_iff_exists_path]` | R3 |
| name the parts of an `∃` in front of `→` | `rintro ⟨s, t, x, hs, ht, hx, h⟩` | R4 |
| two cases from `∨` in front of `→` | `rintro (h \| h)` | R4 |
| two cases from `p ∈ A ∪ B` | `rcases h with h \| h` | R5 |
| a path without edges | `exact .nil _` | R6 |
| a path with one more edge | `exact .cons _ _ _ _ _ h1 h2` | R7 |
| induction on a path | `induction h with \| nil s => … \| cons t s u a x hstep hp ih => …` | R8 |
| induction when the start is not a variable | state it for `p`, with `p = … →` after the path | W2 |
| use the equation `p = f a` at once | `rintro a rfl` | R9 |
| `y ∈ f '' A` → `y` is `f a` | `obtain ⟨a, ha, rfl⟩ := h` | R10 |
| prove `f a ∈ f '' A` | `⟨a, ha, rfl⟩` | R10 |
| use a fact that asks for `f c = f a` | `obtain ⟨b, rfl, hb⟩ := H c rfl` | R11 |
| `.inl c ∈ .inl '' A`, already tagged | `obtain ⟨a, ha, e⟩ := h`, then `cases e` | R12 |
| equation between tagged states | `cases e` (the later name disappears) | R12 |
| prove `A ∨ B` or `p ∈ A ∪ B` | `.inl h`, `.inr h` | R13 |
| prove an `∃` with `∧` | `⟨s, t, x, hs, ht, hx, h⟩` | R13 |
