# H118 · The Kleene-star gadget for ε-NFAs: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `induction` and patterns such as `⟨x, hx⟩`. M195
(union of two ε-NFAs) is the best preparation: it introduces ε-NFAs and induction on a path. Nothing is imported
from it, and the entries you need are repeated here. **New here:** the Kleene star of a language, gluing and
cutting paths, and an induction that proves two facts at once.

- **A word** is a list of letters, `w : List α`, where `α` is the alphabet. **A language** is a set of words.
- **An ε-NFA** `M : εNFA α σ` has three fields. `M.step s a : Set σ` is the set of states that one edge labelled `a`
  can lead to from `s`; the label `a : Option α` is a letter `some c`, or `none` for an ε-move, which reads nothing.
  `M.start` and `M.accept` are sets of states.
- **A path** `M.IsPath s t x` leads from `s` to `t`, and `x : List (Option α)` lists the labels of its edges.
  `x.reduceOption` is the word it spells: every `none` dropped, every `some c` replaced by `c`.
- `M` **accepts** `w` if some path from a state in `M.start` to a state in `M.accept` spells `w`.
- **The Kleene star** `L∗` of a language `L` holds the words `K.flatten`, where `K` is a list of words of `L` and
  `flatten` joins them. The list may be empty, so `[] ∈ L∗`.

**The gadget.** `star M : εNFA α (Option σ)` has the states `some s`, one for each state `s` of `M`, and the hub
`none`. Note that `none` now has two uses: as a state it is the hub, as a label it is an ε-move.
Thompson's translation of regular expressions into automata uses a gadget like this one for the star.

| Edge of `star M` | Where it leads |
|---|---|
| from the hub, ε | to `some s` for every start state `s` of `M` |
| from the hub, a letter | nowhere |
| from `some s`, a letter | where `M` leads with this letter |
| from `some s`, ε | where `M` leads with ε, and also to the hub if `s` is accepting in `M` |

**The plan of the proof.**

| Milestone | It says | Used by |
|---|---|---|
| `lift_path` | a path of `M` is a path of `star M` | `loop_of_accepts` |
| `loop_of_accepts` | a word of `M` is spelled by a round trip from the hub to the hub | `star_sup` |
| `star_sup` | a word of `M.accepts∗` is accepted by `star M` | the theorem, ← |
| `path_inv` | what the walks that end in the hub spell, from the hub and from inside `M` | the theorem, → |

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
  `G : Prop` is a goal that the step does not touch.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{α σ τ β γ : Type}` are any types: `α` is an alphabet, `σ` and `τ` are
  types of states. A function `f : τ → σ` stands for `some`, which turns a state of `M` into a state of `star M`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's own automata: in `climb` an ε-move stays in `n` and a letter leads to `n + 1`. In `lamp` every edge
switches between off (`false`) and on (`true`). In `stop` a letter leads from `some n` to `some (n + 1)`; an ε-move
stays, and in state 3 it may also lead to `none`, which has no edges. `evenL` is the language of all words of even
length.

## Reading the goals

| You see | It means |
|---|---|
| `M.accepts` | the language of `M`: a set of **words** |
| `M.accept` | the accepting states of `M`: a set of **states** |
| `L∗` | the Kleene star of the language `L`; type it as `\ast` |
| `(star M).IsPath none none x` | a walk of `star M` from the hub back to the hub, with labels `x` |
| `[none]`, `none :: x` | lists of **labels**: one ε-move; an ε-move, then `x` |
| `x ++ y` | the list `x` followed by the list `y` |
| `K.flatten` | all words of the list `K`, joined into one word |
| `∀ y ∈ K, y ∈ L` | every word in the list `K` belongs to `L` |
| `∃ t ∈ M.accept, …` | there is an accepting state `t` such that … ; it holds `t`, then a proof of `t ∈ M.accept`, then the rest |
| `f '' A` | the set of all `f a` with `a ∈ A` (the *image* of `A`) |
| `{t \| p ∧ t = c}` | the set `{c}` if `p` is true, and the empty set otherwise |
| `x_1`, `y_1` | bound names that Lean chose because `x`, `y` are taken |
| `v✝` | a name that Lean made up; you cannot type it |

---

## Part 1 · `lift_path` (milestone 1)

Statement: a path of `M` from `s` to `t` with labels `x` gives a path of `star M` from `some s` to `some t` with the
same labels.

### Paths

`IsPath` is an inductive proposition with two constructors: `nil` (a path without edges) and `cons` (an edge,
followed by a path).

**R1 · `induction h with | nil s => … | cons t s u a x hstep hp ih => …`** changes the **goal list**: one goal for
a path without edges, and one for a path with an edge `hstep` in front of a path `hp`. `ih` is the statement for
the path `hp`, so it starts in `t`. In the pattern the middle state `t` comes first. Placeholders:
`(Q : σ → σ → List (Option α) → Prop)` and `h : M.IsPath s u x`.

| Before | After |
|---|---|
| `h : M.IsPath s u x ⊢ Q s u x` | `s : σ ⊢ Q s s []`, `hstep : t ∈ M.step s a, hp : M.IsPath t u x, ih : Q t u x ⊢ Q s u (a :: x)` |

**R2 · `exact .nil s`** **closes** the goal that there is a path without edges from `s` to `s`. The full name is
`εNFA.IsPath.nil`; `.nil _` works too. Placeholders: `(M : εNFA α σ) (s : σ)`.

| Before | After |
|---|---|
| `⊢ M.IsPath s s []` | no goals |

**R3 · `refine .cons t _ _ _ _ ?_ ?_`** changes the **goal list**: a path whose first label is `a` becomes its first
edge, from `s` to `t`, and the remaining path from `t`. The full name is `εNFA.IsPath.cons`. You choose `t`; Lean
finds the other four from the goal. A proof you already have can stand in place of a `?_`. Placeholders:
`(s t u : σ) (a : Option α) (x : List (Option α))`.

| Before | After |
|---|---|
| `⊢ M.IsPath s u (a :: x)` | `⊢ t ∈ M.step s a`, `⊢ M.IsPath t u x` |

### One edge: labels and sets of states

**R4 · `cases a with | none => … | some c => …`** changes the **goal list**: one goal for an ε-move, one for a letter
`c`. `star M` has separate lines for these, so its `step` computes only after the split. Placeholders:
`(P : Option α → Prop) (a : Option α)`.

| Before | After |
|---|---|
| `a : Option α ⊢ P a` | `⊢ P none`, `c : α ⊢ P (some c)` |

**R5 · `exact ⟨a, ha, rfl⟩`** **closes** a goal that `f a` is in the image of `A`. The three parts: which `a`, the proof
of `a ∈ A`, and `f a = f a`. Placeholders: `(f : τ → σ) (A : Set τ) (a : τ)`.

| Before | After |
|---|---|
| `ha : a ∈ A ⊢ f a ∈ f '' A` | no goals |

**R6 · `exact .inl h`, `exact .inr ⟨hp, rfl⟩`** **close** membership in a union: `.inl` proves the left part, `.inr` the
right part. The terms nest: `.inl ⟨a, ha, rfl⟩` proves `f a ∈ f '' A ∪ B`. Placeholders: `(A B : Set σ) (y : σ)`, then
`(c : σ) (p : Prop)`.

| Before | After |
|---|---|
| `h : y ∈ A ⊢ y ∈ A ∪ B` | no goals |
| `hp : p ⊢ c ∈ A ∪ {t \| p ∧ t = c}` | no goals |

**W1: which edges are there?** `stop` has a `step` with several lines, like the exercise. You need not unfold it: R5
and R6 work directly, because Lean evaluates `stop.step (some 3) none` when it checks the term.

| `exact ⟨5, rfl, rfl⟩` | `exact .inr ⟨rfl, rfl⟩` |
|---|---|
| `⊢ some 5 ∈ stop.step (some 4) (some true)` | `⊢ none ∈ stop.step (some 3) none` |

---

## Part 2 · `loop_of_accepts` (milestone 2)

Statement: if `M` accepts `w`, some path of `star M` from the hub to the hub spells `w`.

**R7 · `rw [εNFA.mem_accepts_iff_exists_path] at h`** changes the **context** (without `at h`: the goal). `w ∈ M.accepts`
holds exactly when there are a state `s₁` in `M.start`, a state `s₂` in `M.accept` and labels `x'` that spell `w`, with
a path from `s₁` to `s₂`. Placeholders: `(M : εNFA α σ) (w : List α) (G : Prop)`.

| Before | After |
|---|---|
| `h : w ∈ M.accepts ⊢ G` | `h : ∃ s₁ s₂ x', s₁ ∈ M.start ∧ s₂ ∈ M.accept ∧ x'.reduceOption = w ∧ M.IsPath s₁ s₂ x' ⊢ G` |

**R8 · `obtain ⟨x, hx, rfl⟩ := h`** changes the **context**: the objects and proofs in an `∃ … ∧ …` get names, in the
order in which they appear. Write `rfl` in place of a name for an equation that you want to use at once: here `f x = w`,
so `f x` replaces `w` everywhere. The right side can also be a milestone or `ih` applied to a proof:
`obtain ⟨x, hx, p⟩ := ih h`. Placeholders: `(f : β → γ) (B : β → Prop) (Q : γ → Prop) (w : γ)`.

| Before | After |
|---|---|
| `h : ∃ x, B x ∧ f x = w ⊢ Q w` | `x : β, hx : B x ⊢ Q (f x)` |

### The word of a list of labels

**R9 · `rw [List.reduceOption_cons_of_none]`** changes the **goal**: a leading ε label is dropped. Placeholders:
`(x : List (Option α)) (P : List α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (none :: x).reduceOption` | `⊢ P x.reduceOption` |

**R10 · `rw [List.reduceOption_append]`** changes the **goal**: the word of two label lists in a row is the first word
followed by the second. Placeholders: `(x y : List (Option α)) (P : List α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (x ++ y).reduceOption` | `⊢ P (x.reduceOption ++ y.reduceOption)` |

**R11 · `rw [List.reduceOption_nil]`, then `rw [List.append_nil]`** changes the **goal**: no labels spell the empty word,
and an empty list at the end disappears. Placeholders: `(v : List α) (P : List α → Prop)`.

| Before | After `rw [List.reduceOption_nil]` | After `rw [List.append_nil]` |
|---|---|---|
| `⊢ P (v ++ [].reduceOption)` | `⊢ P (v ++ [])` | `⊢ P v` |

**W5: all of them in a row.** `(none :: (x ++ [none, none])).reduceOption = x.reduceOption`:

```lean-goal
⊢ (none :: (x ++ [none, none])).reduceOption = x.reduceOption
⊢ (x ++ [none, none]).reduceOption = x.reduceOption
⊢ x.reduceOption ++ [none, none].reduceOption = x.reduceOption
⊢ x.reduceOption ++ [none].reduceOption = x.reduceOption
⊢ x.reduceOption ++ [].reduceOption = x.reduceOption
⊢ x.reduceOption ++ [] = x.reduceOption
```

### Gluing two paths

**R12 · `rw [εNFA.isPath_append]`** changes the **goal**: a path labelled `x ++ y` exists exactly when there is a state `t`
in the middle, a path labelled `x` up to `t`, and a path labelled `y` from `t` on. You then give `t` and the two paths:
`exact ⟨t, h1, h2⟩`, or `refine ⟨t, h1, ?_⟩`. Placeholders: `(s u : σ) (x y : List (Option α))`.

| Before | After |
|---|---|
| `⊢ M.IsPath s u (x ++ y)` | `⊢ ∃ t, M.IsPath s t x ∧ M.IsPath t u y` |

**W4: an edge at the end of a path.** `.cons` adds an edge only at the front. At the end you glue. From
`h : climb.IsPath 0 5 x`, a path to 6 with one more letter:

```lean-goal
⊢ climb.IsPath 0 6 (x ++ [some true])
⊢ ∃ t, climb.IsPath 0 t x ∧ climb.IsPath t 6 [some true]
⊢ climb.IsPath 5 6 [some true]
⊢ 6 ∈ climb.step 5 (some true)
⊢ climb.IsPath 6 6 []
```

---

## Part 3 · `star_sup` (milestone 3)

Statement: a word of `M.accepts∗` is accepted by `star M`. The word comes as a list of words of `M`, and the walk is built
from one round trip per word.

**R13 · `rw [Language.mem_kstar] at h ⊢`** changes the **context and the goal**: `w ∈ L∗` means that `w` is `K.flatten` for
some list `K` of words of `L`. With `at h` it changes only `h`, without `at …` only the goal. Lean names the list `L` when
that name is free. Placeholders: `(L : Language α) (v w : List α)`.

| Before | After |
|---|---|
| `h : v ∈ L∗ ⊢ w ∈ L∗` | `h : ∃ L_1, v = L_1.flatten ∧ ∀ y ∈ L_1, y ∈ L ⊢ ∃ L_1, w = L_1.flatten ∧ ∀ y ∈ L_1, y ∈ L` |

**R15 · `induction K with | nil => … | cons y K ih => …`**, with `hK` about `K` in the context, changes the **goal list**.
`hK` becomes a fact about `y :: K`, and `ih` first asks for the same fact about the shorter `K`. Placeholders:
`(A : List α → Prop) (Q : List (List α) → Prop) (K : List (List α))`.

| Before | After |
|---|---|
| `hK : ∀ v ∈ K, A v ⊢ Q K` | `⊢ Q []`, `ih : (∀ v ∈ K, A v) → Q K, hK : ∀ v ∈ y :: K, A v ⊢ Q (y :: K)` |

**R16 · `rw [List.forall_mem_cons] at h`** changes the **context** (without `at h`: the goal): a fact about every element
of `y :: K` is the fact about `y`, and the fact about every element of `K`. Placeholders:
`(A : β → Prop) (y : β) (K : List β) (G : Prop)`.

| Before | After |
|---|---|
| `h : ∀ v ∈ y :: K, A v ⊢ G` | `h : A y ∧ ∀ x ∈ K, A x ⊢ G` |

**R17 · `rw [List.flatten_cons]`** changes the **goal**: joining `y :: K` gives `y`, followed by the joined words of `K`.
Placeholders: `(y : List α) (K : List (List α)) (P : List α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (y :: K).flatten` | `⊢ P (y ++ K.flatten)` |

**W6: a fact about every word of `L∗`.** Every word of `evenL∗` has even length. State it for a **list** of words first,
and use induction on the list (`even_flatten` in the guide):

| Before `induction K` | The case `y :: K`, after R16, R8 and `have hrest := ih hK` |
|---|---|
| `hK : ∀ y ∈ K, y ∈ evenL ⊢ K.flatten.length % 2 = 0` | `hy : y ∈ evenL, hK : ∀ x ∈ K, x ∈ evenL, hrest : K.flatten.length % 2 = 0 ⊢ (y :: K).flatten.length % 2 = 0` |

A word `w ∈ evenL∗` is then one application: R13 and R8 (with `rfl` for `w = K.flatten`) turn the goal into the statement
for lists:

```lean-goal
⊢ K.flatten.length % 2 = 0
```

---

## Part 4 · `path_inv` (milestone 4)

Statement: take a walk of `star M` that ends in the hub, with labels `x`.
(1) If it starts in the hub, the word of `x` is in `M.accepts∗`.
(2) If it starts in `some s`, then `x = y ++ none :: z`, where `y` labels a path of `M` from `s` to some accepting state,
and the word of `z` is in `M.accepts∗`.

(1) is what you want. (2) is there because the first edge of a walk from the hub leads into `M`, and (1) says nothing
about the walk that remains. The proof of each half uses the other half for that shorter walk.

**R18 · `induction h with …`, with `hv : v = c` in the context,** changes the **goal list**. The path ends in a variable
`v`, and an equation says which state it is. `hv` survives in both cases, and `ih` asks for it: `ih hv` is the statement
for the shorter path. The variables of the case `cons` are `r u v a x`; `r` is the state after the first edge.
Placeholders: `(c : σ) (Q : σ → List (Option α) → Prop) (u v : σ)`.

| Before | After |
|---|---|
| `h : M.IsPath u v x, hv : v = c ⊢ Q u x` | `hv : u = c ⊢ Q u []`, `hstep : r ∈ M.step u a, ih : v = c → Q r x, hv : v = c ⊢ Q u (a :: x)` |

**R14 · `exact Language.nil_mem_kstar L`** **closes** the goal that the empty word is in `L∗`. A word that computes to `[]`,
such as `[].reduceOption`, is fine too. Placeholders: `(L : Language α)`.

| Before | After |
|---|---|
| `⊢ [] ∈ L∗` | no goals |

**R19 · `rintro s rfl`** changes the **goal and the context**: it names `s`, and uses the equation `u = f s` at once, by
writing `f s` for `u` everywhere. For `u = none → …` there is nothing to name: `rintro rfl`. Placeholders:
`(f : τ → σ) (Q R : σ → Prop) (u : σ)`.

| Before | After |
|---|---|
| `hR : R u ⊢ ∀ (s : τ), u = f s → Q u` | `s : τ, hR : R (f s) ⊢ Q (f s)` |

**R20 · `cases h`** **closes** any goal when `h` cannot hold: an equation `some s = none`, or a member of the empty set. It
sees through a `step` that computes to `∅`. Placeholders: `(G : Prop) (s : σ)`, `(y : σ)`.

| Before | After |
|---|---|
| `h : some s = none ⊢ G` | no goals |
| `h : y ∈ ∅ ⊢ G` | no goals |

**R21 · `obtain ⟨a, ha, rfl⟩ := h`** changes the **goal and the context**: a member `y` of an image is `f a` for some
`a ∈ A`, and `f a` replaces `y` everywhere. Placeholders: `(f : τ → σ) (A : Set τ) (Q : σ → Prop) (y : σ)`.

| Before | After |
|---|---|
| `h : y ∈ f '' A ⊢ Q y` | `a : τ, ha : a ∈ A ⊢ Q (f a)` |

**R22 · `rcases h with ⟨a, ha, rfl⟩ | ⟨hp, rfl⟩`** changes the **goal list**: one goal for each side of the union, with the
parts named as in R21. Placeholders: `(A : Set τ) (p : Prop) (Q : Option τ → Prop) (y : Option τ)`.

| Before | After |
|---|---|
| `h : y ∈ some '' A ∪ {t \| p ∧ t = none} ⊢ Q y` | `a : τ, ha : a ∈ A ⊢ Q (some a)`, `hp : p ⊢ Q none` |

**R23 · `obtain ⟨b, hb⟩ := H c rfl`** changes the **context**. `H` is a fact for every `s` with `f c = f s`. You choose
`s := c`; the equation is then `f c = f c`, and `rfl` proves it. If there is nothing to choose, as in `none = none → …`,
write `H rfl`. Placeholders: `(f : τ → σ) (B : τ → τ → Prop) (G : Prop) (c : τ)`.

| Before | After |
|---|---|
| `H : ∀ (s : τ), f c = f s → ∃ b, B s b ⊢ G` | `b : τ, hb : B c b ⊢ G` |

**R24 · `rfl`** **closes** an equation between lists that holds by computing `++`: `(a :: y) ++ z` is `a :: (y ++ z)`, and
`[] ++ z` is `z`. Inside a bracket `⟨…⟩`, write `rfl` at that place. Placeholders: `(a b : β) (y z : List β)`.

| Before | After |
|---|---|
| `⊢ a :: (y ++ b :: z) = a :: y ++ b :: z` | no goals |
| `⊢ b :: z = [] ++ b :: z` | no goals |

**W2: where can an edge lead?** The ε-move of `stop` in state 7 stays there. R22 gives one goal for each part of the
set. In the second, `hn : 7 = 3` is impossible (R20):

| Before | First part | Second part |
|---|---|---|
| `h : y ∈ stop.step (some 7) none ⊢ y = some 7` | `ha : a ∈ {7} ⊢ some a = some 7` | `hn : 7 = 3 ⊢ none = some 7` |

**W3: two facts that need each other.** A path of `lamp` that ends in "off" has an even number of edges if it starts in
"off", and an odd number if it starts in "on". One edge switches the lamp, so the even case needs the odd case for the
rest of the path, and the other way round. Both are proved in one induction (R18). `obtain ⟨ih₁, ih₂⟩ := ih hv` gives
both facts for the rest:

| Before `induction h` | The case with one more edge, after `obtain` |
|---|---|
| `h : lamp.IsPath u v x, hv : v = false ⊢ (u = false → x.length % 2 = 0) ∧ (u = true → x.length % 2 = 1)` | `hstep : r ∈ lamp.step u a, ih₁ : r = false → x.length % 2 = 0, ih₂ : r = true → x.length % 2 = 1 ⊢ (u = false → (a :: x).length % 2 = 0) ∧ (u = true → (a :: x).length % 2 = 1)` |

The first half then uses `ih₂`, the second `ih₁`.

**W7: prove `… ∈ L∗` by giving the list of words.** From `w ∈ L∗`, prove `w ++ w ∈ L∗`. Open both stars (R13), take the list `K`
out of `h` (R8), and give a list for the goal. No tactic finds it for you; here it is `K ++ K`:

| After R13 and R8 | After `refine ⟨K ++ K, ?_, ?_⟩` |
|---|---|
| `hw : w = K.flatten, hK : ∀ y ∈ K, y ∈ L ⊢ ∃ L_1, w ++ w = L_1.flatten ∧ ∀ y ∈ L_1, y ∈ L` | `⊢ w ++ w = (K ++ K).flatten`, `⊢ ∀ y ∈ K ++ K, y ∈ L` |

---

## Part 5 · `star_accepts`

Statement: `(star M).accepts = M.accepts∗`. The milestones do the work. Only the step from languages to words and paths is
new.

**R25 · `ext w`** changes the **goal and the context**: two languages are equal when they contain the same words.
Placeholders: `{α : Type} (L K : Language α)`.

| Before | After |
|---|---|
| `⊢ L = K` | `w : List α ⊢ w ∈ L ↔ w ∈ K` |

**R26 · `change q = c at h`** changes the **context**: `q ∈ {c}` says that `q` is `c`. To Lean both are the same statement, so
you can also use `h` directly where a proof of `q = c` is asked for. This holds for `(star M).start` and
`(star M).accept` too: both are `{none}`. Placeholders: `(c q : σ) (G : Prop)`.

| Before | After |
|---|---|
| `h : q ∈ {c} ⊢ G` | `h : q = c ⊢ G` |

---

## Traps

- **Split the label before you look at an edge.** While `a` is a variable, `(star M).step (some s) a` is stuck, and
  `⟨t, hstep, rfl⟩` or `obtain ⟨s, hs, rfl⟩ := hstep` fails with "is not an inductive type" or "is not an inductive
  datatype", together with a printed `match`. Use `cases a` first (R4).
- An ε-move from `some s` has two kinds of targets, so its proof needs a side: `.inl ⟨t, hstep, rfl⟩`. Without it Lean says
  "Invalid `⟨...⟩` notation … has more than one constructor".
- `rw [List.reduceOption_append]` and `rw [εNFA.isPath_append]` need a `++` at the outside. On `none :: (x ++ [none])` both
  fail with "Did not find an occurrence of the pattern". Take off the first label before: R9 for the word, R3 for the
  path.
- `simp` alone stops at `(x ++ [none]).reduceOption = x.reduceOption`. `simp [List.reduceOption_append]` does the whole
  computation, and you may use it in place of R9–R11.
- `induction h` for a path that ends in the hub, `h : (star M).IsPath u none x`, fails with "Invalid target: Index in
  target's type is not a variable". That is why milestone 4 has a variable `v` and `hv : v = none` (R18).
- `obtain ⟨ih₁, ih₂⟩ := ih` fails with "is not an inductive datatype", because `ih` still asks for `hv`. Write `ih hv`.
- "A walk from the hub to the hub spells a word of `M.accepts∗`" is true, but you cannot prove it by induction alone: after
  the first edge `ih` starts with `some s = none → …`, which is useless. Keep both halves.
- In `ih₂ s rfl` the `rfl` is accepted only when `r` has already been replaced by `some s`. Before that Lean says
  "Application type mismatch". Take `hstep` apart first (R21).
- `rw [Set.mem_image] at hstep` fails with "Did not find an occurrence of the pattern", because the image is hidden in
  `(star M).step`. `obtain`, `rcases`, `cases` and `⟨…⟩` look inside by themselves. `simp only [star] at hstep` shows the
  set, if you want to see it.
- `rw [εNFA.mem_accepts_iff_exists_path]` before `ext w` finds nothing to rewrite: the lemma is about one word.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a path | `induction h with \| nil s => … \| cons t s u a x hstep hp ih => …` | R1 |
| … when the end state is given by `hv : v = c` | the same, then `ih hv` | R18 |
| a path without edges | `exact .nil _` | R2 |
| a path with one more edge in front | `refine .cons t _ _ _ _ ?_ ?_` | R3 |
| glue two paths, or add an edge at the end | `rw [εNFA.isPath_append]`, then `⟨t, h1, h2⟩` | R12, W4 |
| ε or a letter | `cases a with \| none => … \| some c => …` | R4 |
| prove `f a ∈ f '' A` | `⟨a, ha, rfl⟩` | R5 |
| prove membership in a union | `.inl h`, `.inr ⟨hp, rfl⟩` | R6 |
| use `y ∈ f '' A` | `obtain ⟨a, ha, rfl⟩ := h` | R21 |
| use `y ∈ some '' A ∪ {t \| p ∧ t = none}` | `rcases h with ⟨a, ha, rfl⟩ \| ⟨hp, rfl⟩` | R22 |
| `h` is impossible | `cases h` | R20 |
| `w ∈ M.accepts` ↔ an accepting path | `rw [εNFA.mem_accepts_iff_exists_path] at h` | R7 |
| name the parts of an `∃` | `obtain ⟨s, t, x, hs, ht, rfl, hp⟩ := h` | R8 |
| compute the word of labels | `rw [List.reduceOption_cons_of_none, List.reduceOption_append]` | R9–R11 |
| `w ∈ L∗` ↔ a list of words | `rw [Language.mem_kstar]`, or with `at h` | R13 |
| `[] ∈ L∗` | `exact Language.nil_mem_kstar _` | R14 |
| induction on a list of words | `induction K with \| nil => … \| cons y K ih => …` | R15 |
| "every word in `y :: K`" | `rw [List.forall_mem_cons] at h` | R16 |
| `(y :: K).flatten` | `rw [List.flatten_cons]` | R17 |
| use the equation in `∀ s, u = some s → …` | `rintro s rfl` | R19 |
| use a fact that asks for `some c = some s` | `obtain ⟨b, hb⟩ := H c rfl` | R23 |
| equation of label lists | `rfl` | R24 |
| language equation → one word | `ext w` | R25 |
| `q ∈ {c}` → `q = c` | `change q = c at h` | R26 |
