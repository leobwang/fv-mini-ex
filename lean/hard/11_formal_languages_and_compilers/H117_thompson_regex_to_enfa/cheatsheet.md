# H117 · Thompson's construction: regex to ε-NFA: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `intro`, `have`, `exact`, `rw`, `constructor`, and patterns such as
`⟨x, hx⟩`. [M195](../../../medium/11_formal_languages_and_compilers/M195_enfa_union_gadget/problem.lean) (the union
of two ε-NFAs) is a good warm-up: its theorem is milestone 3, and its proof fits here unchanged. You do not need it;
every entry is repeated here.
**New here:** a type computed by recursion on a regular expression, cutting and joining paths of an ε-NFA, and an
induction that puts five separate theorems together.

- **A word** is a list of letters, `w : List α`, where `α` is the alphabet. **A language** is a set of words.
- **A regular expression** `r : RegularExpression α` is a tree with six constructors: `zero`, `epsilon`, `char c`,
  `plus P Q`, `comp P Q` and `star P`. `r.matches'` is the language it describes.
- **An ε-NFA** `M : εNFA α σ` has the alphabet `α` and the type of states `σ`. `M.step s a : Set σ` is the set of
  states that one edge labelled `a` can lead to from `s`. The label `a : Option α` is a letter `some c`, or `none` for
  an ε-move, which reads nothing. `M.start` and `M.accept` are sets of states.
- **A path** `M.IsPath s t x` leads from `s` to `t`, and `x : List (Option α)` lists the labels of its edges.
  Dropping every `none` from `x` leaves the word that the path spells: `[none, some c, none]` spells `[c]`.
- `M` accepts `w` if **some** path from a state in `M.start` to a state in `M.accept` spells `w`.

**Plan.** Milestones 1 to 5 are about single gadgets; no regular expression occurs in them. Milestones 1 and 2 are about
the fixed automata `0`, `1` and `charA c`, and milestones 3 to 5 about arbitrary automata `M₁` and `M₂`. The final
induction only combines them:

| Milestone | It says | Used for |
|---|---|---|
| 1 `zero_one_accepts` | `0` accepts no word, `1` only the empty word | `zero`, `epsilon` |
| 2 `charA_accepts` | `charA c` accepts only `[c]` | `char` |
| 3 `union_accepts` | `union M₁ M₂` accepts the union | `plus` |
| 4 `concat_split` | a path of `concat M₁ M₂` can be cut at the ε-move between the parts | milestone 5 |
| 5 `concat_accepts` | `concat M₁ M₂` accepts the words `u ++ v` | `comp` |
| hypothesis `hstar` | `star M` accepts `M.accepts∗` | `star` |

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Prop → Prop` or `P : List α → Prop`). The step changes only the part inside
  `P (…)`, wherever it sits in a larger goal. `G` is a goal that the step does not touch.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{α σ τ : Type}` are any types: `α` is the alphabet, `σ` and `τ` are
  types of states. A function `f : τ → σ` stands for `.inl` or `.inr`, which turn a state of one automaton into a
  state of a larger one.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's own objects:

- `sink : εNFA Bool (Option ℕ)`: the state `none` is dead; every edge out of it leads back to it.
- `lamp : εNFA Bool Bool`: the letter `b` leads to the state `b`, from everywhere. It has no ε-moves.
- `climb : εNFA Bool ℕ`: an ε-move stays in `n`, a letter leads from `n` to `n + 1`.
- `Tower : ℕ → Type`: `Tower 0` is `Bool`, and `Tower (n + 1)` is `Fin 3 × Tower n`.
- `swap r`: the regular expression `r` with the two sides of every `plus` exchanged.

## Reading the goals

| You see | It means |
|---|---|
| `M.accepts` | the language of `M`: a set of **words** |
| `M.accept` | the accepting states of `M`: a set of **states** |
| `εNFA.accepts 0`, `εNFA.accepts 1` | the languages of the automata `0` and `1` |
| `0`, `1` as languages | no word at all; only the empty word |
| `{[c]}` | the language with the single word `[c]` |
| `L + K`, `L * K`, `L∗` | union; the words `u ++ v` with `u ∈ L`, `v ∈ K`; any number of words of `L`, joined |
| `P.plus Q`, `P.comp Q`, `P.star` | how Lean prints `.plus P Q`, `.comp P Q`, `.star P` |
| `M.IsPath s t x` | a path from `s` to `t` whose edges are labelled `x` |
| `a :: x`, `x ++ y` | the list `x` with `a` in front; the list `x` followed by `y` |
| `x.reduceOption` | the word spelled by `x`: every `none` dropped, every `some c` replaced by `c` |
| `∃ m ∈ A, …` | there is an `m` with `m ∈ A` and … |
| `σ₁ ⊕ σ₂` | the type `Sum σ₁ σ₂`: a value is `.inl s` with `s : σ₁`, or `.inr s` with `s : σ₂` |
| `Sum.inl s` | how Lean prints `.inl s` |
| `Set.univ` | the set of all elements of a type |
| `f '' A` | the set of all `f a` with `a ∈ A` (the *image* of `A`) |
| `{t \| C ∧ t ∈ B}` | the set of all `t` that satisfy the condition; a proof of membership is a pair |
| `s✝` | a name that Lean made up; you cannot type it |

---

## Part 1 · `St_finite`

Statement: the type of states `St r` is finite, for every regular expression `r`. `St` is defined by recursion on `r`,
so the proof is an induction on `r`.

**R21 · `induction r with | zero => … | epsilon => … | char c => … | plus P Q ihP ihQ => … | comp P Q ihP ihQ => … | star P ih => …`**
changes the **goal list**: one goal for each constructor. In `plus` and `comp` there is an induction hypothesis for each
of the two parts. Placeholders: `(Q : RegularExpression α → Prop) (r : RegularExpression α)`; the guide calls the second
part `R`, because `Q` is taken.

| Before | After: `zero`, `epsilon`, `char` | After: `plus`, `comp` | After: `star` |
|---|---|---|---|
| `⊢ Q r` | `⊢ Q RegularExpression.zero`, `⊢ Q RegularExpression.epsilon`, `c : α ⊢ Q (RegularExpression.char c)` | `ihP : Q P, ihR : Q R ⊢ Q (P.plus R)`, `ihP : Q P, ihR : Q R ⊢ Q (P.comp R)` | `ih : Q P ⊢ Q P.star` |

**R22 · `change T`** changes the **goal** to `T`. Lean checks that both are the same after unfolding definitions. Use it
to compute one step of a function that is defined by recursion: you write the result. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ Nonempty (Tower (n + 1))` | `⊢ Nonempty (Fin 3 × Tower n)` |

**R23 · `infer_instance`** **closes** a goal such as `Finite T`, when Lean can build the proof from the shape of `T`.
`Finite` is a *type class*: a property that Lean looks up by itself. It knows that types such as `Unit` and `Bool` are
finite, and that `σ ⊕ τ`, `σ × τ` and `Option σ` are finite if `σ` and `τ` are. Hypotheses in the context count too.
Placeholders: `{σ : Type} (h : Finite σ)`.

| Before | After |
|---|---|
| `h : Finite σ ⊢ Finite (σ × Bool)` | no goals |

**W5: a type computed by recursion.** `Finite (Tower n)`, by induction on `n`. `infer_instance` fails on
`Finite (Tower (n + 1))`, because Lean does not unfold `Tower` when it looks for a type class. After R22 it uses `ih`:

| Before `change` | After `change` |
|---|---|
| `ih : Finite (Tower n) ⊢ Finite (Tower (n + 1))` | `ih : Finite (Tower n) ⊢ Finite (Fin 3 × Tower n)` |

---

## Part 2 · `zero_one_accepts` (milestone 1)

Statement: `(0 : εNFA α Unit).accepts = 0` and `(1 : εNFA α Unit).accepts = 1`. On the left `0` and `1` are automata, on
the right they are languages. No library lemma says this. The steps from a language to a path (R1, R2, R3) are the same
for every gadget.

### From languages to paths

**R1 · `ext w`** changes the **goal and the context**: two languages are equal when they contain the same words.
Placeholders: `{α : Type} (L K : Language α)`.

| Before | After |
|---|---|
| `⊢ L = K` | `w : List α ⊢ w ∈ L ↔ w ∈ K` |

**R2 · `simp only [εNFA.mem_accepts_iff_exists_path]`** changes the **goal**. The lemma says that `w ∈ M.accepts`
holds exactly when there are a state `s₁` in `M.start`, a state `s₂` in `M.accept` and labels `x'` that spell `w`,
with a path from `s₁` to `s₂`. `simp only` rewrites every place that matches. Placeholders:
`(M : εNFA α σ) (N : εNFA α τ) (w : List α)`.

| Before | After |
|---|---|
| `⊢ w ∈ M.accepts → w ∈ N.accepts` | `⊢ (∃ s₁ s₂ x', s₁ ∈ M.start ∧ s₂ ∈ M.accept ∧ x'.reduceOption = w ∧ M.IsPath s₁ s₂ x') → ∃ s₁ s₂ x', s₁ ∈ N.start ∧ s₂ ∈ N.accept ∧ x'.reduceOption = w ∧ N.IsPath s₁ s₂ x'` |

### Taking `∃`, `∧`, `∨` apart, and building them

**R3 · `rintro ⟨s, x, hs, hx⟩`** changes the **goal and the context**. It is `intro` with a pattern: the objects and the
proofs inside an `∃ … ∧ …` get names. With `rintro (h | h)` on `A ∨ B → G` it changes the **goal list**. With `rfl` in the
place of an equation `v = e`, it writes `e` for `v` everywhere (third row). Patterns nest, and `obtain ⟨…⟩ := h` takes a
hypothesis apart in the same way. Placeholders: `(A : σ → Prop) (B : σ → β → Prop)`; `(A B : Prop)`;
`(f : β → σ) (B : β → Prop) (v : σ)`.

| Before | After |
|---|---|
| `⊢ (∃ s x, A s ∧ B s x) → G` | `s : σ, x : β, hs : A s, hx : B s x ⊢ G` |
| `⊢ A ∨ B → G` | `h : A ⊢ G`, `h : B ⊢ G` |
| `⊢ (∃ x, v = f x ∧ B x) → Q v` | `x : β, hx : B x ⊢ Q (f x)` |

**R4 · `exact ⟨s, hs, ht⟩`** **closes** an `∃` with several `∧`: first the objects, then the proofs, in the order of the
goal. `∃ m ∈ A, …` wants the proof of `m ∈ A` right after `m`. `refine` does the same, but each `?_` stays as a goal
(second row). `.inl h` proves `A ∨ B` from `h : A`, and `.inr h` from `h : B`; the same terms prove `p ∈ A ∪ B`.
Membership in a set that is given by a condition with `∧` is a pair of proofs (last row).
Placeholders: `(A : Set σ) (B : σ → Prop)`; `(A : σ → Prop) (B : σ → β → Prop) (x : β)`; `(A B : Set σ) (p : σ)`; `(B : Set σ) (C : Prop) (p : σ)`.

| Before | After |
|---|---|
| `hs : s ∈ A, ht : B s ⊢ ∃ m ∈ A, B m` | no goals |
| `⊢ ∃ p y, A p ∧ B p y` | `⊢ B s x`   (after `refine ⟨s, x, hs, ?_⟩`) |
| `h : p ∈ B ⊢ p ∈ A ∪ B` | no goals |
| `hC : C, hB : p ∈ B ⊢ p ∈ {t \| C ∧ t ∈ B}` | no goals |

**R5 · `exact h.elim`** **closes** any goal, if `h` says that something is in the empty set. Lean unfolds definitions to
see the empty set, so `h : t ∈ M.step s a` works too, when that set is `∅` by definition (W3). Placeholders: `(s : σ)`.

| Before | After |
|---|---|
| `h : s ∈ ∅ ⊢ G` | no goals |

**R24 · `trivial`** **closes** the goal that something is in `Set.univ`, the set of all elements. Inside `⟨…⟩` you can
write `trivial` as a term. Lean unfolds definitions to see `Set.univ`, so it also proves `s ∈ M.start` when that set is
`Set.univ` by definition. In the automaton `1`, both `start` and `accept` are. Placeholders: `(s : σ)`.

| Before | After |
|---|---|
| `⊢ s ∈ Set.univ` | no goals |

### Two small languages

**R6 · `rw [Language.mem_one]`** changes the **goal**: the only word in the language `1` is `[]`. For a language with one
word `v`, membership is the equation `w = v` by definition: `change` shows it, and `rfl` (also in a pattern) sees it
without `change`. Placeholders: `(w v : List α)`.

| Before | After |
|---|---|
| `⊢ P (w ∈ 1)` | `⊢ P (w = [])` |
| `⊢ P (w ∈ {v})` | `⊢ P (w = v)`   (after `change P (w = v)`) |

### Paths

`IsPath` is an inductive proposition with two constructors: `nil` (a path without edges) and `cons` (an edge, followed by
a path).

**R9 · `exact .nil s`** **closes** the goal that there is a path without edges from `s` to `s`. The full name is
`εNFA.IsPath.nil`. Placeholders: `(M : εNFA α σ) (s : σ)`.

| Before | After |
|---|---|
| `⊢ M.IsPath s s []` | no goals |

**R11 · `cases h with | nil s => … | cons t s u a x hstep hp => …`** changes the **goal list**: the path `h` has no edge,
or it has a first edge `hstep` to a state `t`, and a remaining path `hp`. There is no induction hypothesis. The states and
labels in `h` can be anything, and a case that they exclude is not there: a path from `none` to `some s` has an edge, so
only `cons` is left (second row). Placeholders: `(M : εNFA α σ) (Q : List (Option α) → Prop)`.

| Before | After |
|---|---|
| `h : M.IsPath s u x ⊢ Q x` | `⊢ Q []`, `hstep : t ∈ M.step s a, hp : M.IsPath t u x ⊢ Q (a :: x)` |
| `h : M.IsPath none (some s) x ⊢ Q x` | `hstep : t ∈ M.step none a, hp : M.IsPath t (some s) x ⊢ Q (a :: x)` |

**W3: a path with known labels, taken apart edge by edge.** `lamp` has no ε-moves, so no path of `lamp` starts with the
label `none`. After R11, `hstep` is in an empty set, and R5 closes the goal:

| Before `cases h` | After |
|---|---|
| `h : lamp.IsPath s u (none :: x) ⊢ False` | `hstep : t ∈ lamp.step s none, hp : lamp.IsPath t u x ⊢ False` |

A path with the labels `[some b]` ends in `b`: use R11 twice. The second time only `nil` is left, and `u` takes the place
of `t`:

| After the first `cases` | After `change t = b at hstep` | After the second `cases` |
|---|---|---|
| `hstep : t ∈ lamp.step s (some b), hp : lamp.IsPath t u [] ⊢ u = b` | `hp : lamp.IsPath t u [], hstep : t = b ⊢ u = b` | `hstep : u = b ⊢ u = b` |

---

## Part 3 · `charA_accepts` (milestone 2)

Statement: `(charA c).accepts = {[c]}`. The gadget has two states and one edge. Go to paths (R1, R2, R3), and take the
path apart as in W3. `w ∈ {[c]}` is the equation `w = [c]` by definition (R6): `rfl` proves it when both words are the
same, and `rintro rfl` uses it. The edge of `charA c` is given by a condition with `∧`: to prove that it is there, give a
pair of equations (R4).

**R19 · `cases a with | none => … | some c => …`** changes the **goal list**: the label `a : Option α` is an ε-move, or a
letter `c`. The definition of `step` treats the two differently, and Lean can use its rule only after this split.
Placeholders: `(Q : Option α → Prop) (a : Option α)`.

| Before | After |
|---|---|
| `⊢ Q a` | `⊢ Q none`, `c : α ⊢ Q (some c)` |

**R10 · `refine .cons t _ _ _ _ ?_ ?_`** changes the **goal list**: a path whose first label is `a` becomes its
first edge, from `s` to `t`, and the remaining path from `t`. The full name is `εNFA.IsPath.cons`. Its five
explicit arguments are `t s u a x`, and Lean finds the last four from the goal. If you have both proofs, write
`exact .cons _ _ _ _ _ h1 h2`. Placeholders: `(s t u : σ) (a : Option α) (x : List (Option α))`.

| Before | After |
|---|---|
| `⊢ M.IsPath s u (a :: x)` | `⊢ t ∈ M.step s a`, `⊢ M.IsPath t u x` |

---

## Part 4 · `union_accepts` (milestone 3)

Statement: `(union M₁ M₂).accepts = M₁.accepts + M₂.accepts`. No edge joins the two parts. So compare paths of the union
with paths of `M₁` and `M₂` first, for all states and labels. An accepted word is then one special case.

### Induction on a path

**R12 · `induction h with | nil s => … | cons t s u a x hstep hp ih => …`** changes the **goal list**: one goal for
a path without edges, and one for a path with an edge `hstep` in front of a path `hp`. The induction hypothesis
`ih` is the statement for the path `hp`, so it starts in `t`, not in `s`. In the pattern the middle state `t` comes
first. Placeholders: `(Q : σ → σ → List (Option α) → Prop)` and `h : M.IsPath s u x`.

| Before | After |
|---|---|
| `h : M.IsPath s u x ⊢ Q s u x` | `s : σ ⊢ Q s s []`, `hstep : t ∈ M.step s a, hp : M.IsPath t u x, ih : Q t u x ⊢ Q s u (a :: x)` |

The two states and the labels in `h` must be variables. If a state is not one, see W1.

**W1: paths whose first state has a given form.** "Every path of `sink` that starts in `none` ends in `none`."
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

### States of a given form

**R15 · `rintro a rfl`** changes the **goal and the context**: it names `a`, and uses the equation `p = f a` at once,
by writing `f a` for `p` everywhere. Placeholders: `(f : τ → σ) (Q R : σ → Prop) (p : σ)`.

| Before | After |
|---|---|
| `hR : R p ⊢ ∀ (a : τ), p = f a → Q p` | `a : τ, hR : R (f a) ⊢ Q (f a)` |

**R16 · `obtain ⟨a, ha, rfl⟩ := h`** changes the **goal and the context**. `h : y ∈ f '' A` holds an `a`, a proof
`ha : a ∈ A` and a proof of `f a = y`; `rfl` writes `f a` for `y` everywhere. The other way round, `⟨a, ha, rfl⟩` is
a proof of `f a ∈ f '' A` (second row, with `exact`). Placeholders: `(f : τ → σ) (A : Set τ) (y : σ)`.

| Before | After |
|---|---|
| `h : y ∈ f '' A ⊢ Q y` | `a : τ, ha : a ∈ A ⊢ Q (f a)` |
| `ha : a ∈ A ⊢ f a ∈ f '' A` | no goals |

**R17 · `obtain ⟨b, rfl, hb⟩ := H c rfl`** changes the **goal and the context**. `H` is a fact for every `a` with
`f c = f a`. You choose `a := c`; the equation is then `f c = f c`, and `rfl` proves it. The result says that `q` is
`f b` for some `b`, and the `rfl` in the pattern writes `f b` for `q`. If `H` asks for two equations, give two `rfl`.
Placeholders: `(f : τ → σ) (B : τ → τ → Prop) (c : τ) (q : σ)`.

| Before | After |
|---|---|
| `H : ∀ (a : τ), f c = f a → ∃ b, q = f b ∧ B a b ⊢ Q q` | `b : τ, hb : B c b ⊢ Q (f b)` |

**R18 · `rcases h with h | h`** changes the **goal list**: `h` says that `p` is in one of two sets, and there is
one goal for each. The sides can carry a pattern: `⟨a, ha, rfl⟩` for an image (R16), and `⟨hC, hB⟩` for a set that is
given by a condition with `∧` (second row). Placeholders: `(A B : Set σ) (C : Prop) (p : σ)`.

| Before | After |
|---|---|
| `h : p ∈ A ∪ B ⊢ G` | `h : p ∈ A ⊢ G`, `h : p ∈ B ⊢ G` |
| `h : p ∈ A ∪ {t \| C ∧ t ∈ B} ⊢ G` | `h : p ∈ A ⊢ G`, `hC : C, hB : p ∈ B ⊢ G` |

**R20 · `cases e`** uses an equation `e` between two tagged values. If the tags agree, it changes the **goal and the
context**: the values under the tags are equal, and one name replaces the other. If the tags differ, the equation
is impossible, and `cases e` **closes** the goal. Placeholders: `(a b : σ)`, and in the second row `(a : σ) (b : τ)`.

| Before | After |
|---|---|
| `k : Q a, e : Sum.inl a = Sum.inl b ⊢ Q b` | `k : Q a ⊢ Q a` |
| `e : Sum.inl a = Sum.inr b ⊢ G` | no goals |

### The language

**R7 · `rw [Language.mem_add]`** changes the **goal**. The lemma is `w ∈ L + K ↔ w ∈ L ∨ w ∈ K`. Use it before R2.
Placeholders: `{α : Type} (L K : Language α) (w : List α)`.

| Before | After |
|---|---|
| `⊢ P (w ∈ L + K)` | `⊢ P (w ∈ L ∨ w ∈ K)` |

---

## Part 5 · `concat_split` (milestone 4)

Statement: a path of `concat M₁ M₂` from `.inl s` to `.inr t` has labels `y ++ none :: z`, where `y` labels a path of `M₁`
from `s` to an accepting state `m`, and `z` labels a path of `M₂` from a start state `n` to `t`.

The gadget has one kind of edge between the parts: an ε-move from an accepting state of `M₁` to a start state of `M₂`.
No edge leads back. The proof is an induction on the path (R12). Neither end of `h` is a variable, so it needs the trick
of W1 at both ends. In the case with one more edge, `ih` gives `y` and `z` for the remaining path, and you say what they
are for the longer one.

**W2: the same bookkeeping on a plain list.** If `c ∈ l`, then `l` is `y ++ c :: z` for some `y` and `z`. The induction
is on the list. If `c` is the head, nothing is in front of it, so `y` is `[]`:

| Case with one more element | `c` is the head | `c` is in the tail |
|---|---|---|
| `ih : c ∈ l → ∃ y z, l = y ++ c :: z, h : c ∈ d :: l ⊢ ∃ y z, d :: l = y ++ c :: z` | `⊢ ∃ y z, c :: l = y ++ c :: z` | `h : c ∈ l ⊢ ∃ y z, d :: l = y ++ c :: z` |

In the last case `obtain ⟨y, z, rfl⟩ := ih h` splits the tail and writes `y ++ c :: z` for `l`. The new head `d` goes in
front of `y`, and `exact ⟨d :: y, z, rfl⟩` closes the goal:

```lean-goal
⊢ ∃ y_1 z_1, d :: (y ++ c :: z) = y_1 ++ c :: z_1
```

---

## Part 6 · `concat_accepts` (milestone 5)

Statement: `(concat M₁ M₂).accepts = M₁.accepts * M₂.accepts`. From left to right, `concat_split` cuts the accepting path.
From right to left, you join a path of `M₁`, an ε-move and a path of `M₂`.

**R8 · `rw [Language.mem_mul]`** changes the **goal**. The lemma says that `w ∈ L * K` holds exactly when `w` is a word of
`L` followed by a word of `K`. Use it before R2. Placeholders: `{α : Type} (L K : Language α) (w : List α)`.

| Before | After |
|---|---|
| `⊢ P (w ∈ L * K)` | `⊢ P (∃ a ∈ L, ∃ b ∈ K, a ++ b = w)` |

**R13 · `rw [εNFA.isPath_append]`** changes the **goal**: a path labelled `x ++ y` is a path labelled `x` to some state
`t`, and a path labelled `y` from there. You choose `t`. Placeholders: `(M : εNFA α σ) (s u : σ) (x y : List (Option α))`.

| Before | After |
|---|---|
| `⊢ P (M.IsPath s u (x ++ y))` | `⊢ P (∃ t, M.IsPath s t x ∧ M.IsPath t u y)` |

**R14 · `rw [List.reduceOption_append]`, `rw [List.reduceOption_cons_of_none]`, `rw [List.reduceOption_cons_of_some]`**
change the **goal**: they compute the word that a list of labels spells. An ε-move adds nothing, a letter adds itself.
Placeholders: `(x y : List (Option α)) (c : α)`.

| Before | After |
|---|---|
| `⊢ P (x ++ y).reduceOption` | `⊢ P (x.reduceOption ++ y.reduceOption)` |
| `⊢ P (none :: x).reduceOption` | `⊢ P x.reduceOption` |
| `⊢ P (some c :: x).reduceOption` | `⊢ P (c :: x.reduceOption)` |

**W4: a longer path, and its word.** A path of `climb` from `s` to `t` gets one more letter at the end. R13 cuts the new
path, `refine ⟨t, h, ?_⟩` gives the state and the first part, and R10 and R9 build the rest:

```lean-goal
⊢ climb.IsPath s (t + 1) (x ++ [some true])
⊢ ∃ t_1, climb.IsPath s t_1 x ∧ climb.IsPath t_1 (t + 1) [some true]
⊢ climb.IsPath t (t + 1) [some true]
⊢ climb.IsPath (t + 1) (t + 1) []
```

The word gets one letter longer (R14 twice, then `rfl`):

```lean-goal
⊢ (x ++ [some true]).reduceOption = x.reduceOption ++ [true]
⊢ x.reduceOption ++ [some true].reduceOption = x.reduceOption ++ [true]
⊢ x.reduceOption ++ true :: [].reduceOption = x.reduceOption ++ [true]
```

---

## Part 7 · `thompson_correct`

Statement: if `star M` accepts `M.accepts∗` for every ε-NFA `M`, then `(thompson r).accepts = r.matches'` for every `r`.
This is an induction on `r` (R21). In each case one gadget is in front of you, and its theorem is a milestone or `hstar`.

**W6: a theorem about a function on regular expressions.** `(swap r).matches' = r.matches'`, by R21. In each case R22
computes one layer of `swap` and of `matches'`, and `rw` puts the induction hypotheses in. The case `comp`:

| Before `change` | After `change` |
|---|---|
| `ihP : (swap P).matches' = P.matches', ihQ : (swap Q).matches' = Q.matches' ⊢ (swap (P.comp Q)).matches' = (P.comp Q).matches'` | `ihP : (swap P).matches' = P.matches', ihQ : (swap Q).matches' = Q.matches' ⊢ (swap P).matches' * (swap Q).matches' = P.matches' * Q.matches'` |

---

## Traps

- **`grind` and `try?` are banned**, because `try?` finds a proof of `St_finite` by itself, written with `grind`.
- `infer_instance` without `change` fails with "failed to synthesize instance of type class `Finite (St (P.plus Q))`". The
  induction hypotheses are fine; Lean only does not see that this type is `St P ⊕ St Q`. `simp only [St]` works in place
  of `change`.
- In `thompson_correct`, `rw [concat_accepts]` before `change` fails with "Did not find an occurrence of the pattern
  `(concat ?M₁ ?M₂).accepts`". After `simp only [thompson, RegularExpression.matches']` or `rw [thompson]` it fails with
  the same first line, although the goal now shows `(concat (thompson P) (thompson Q)).accepts`. Read on, to the note
  below the goal: "The target expression is not type-correct under the `instances` transparency level". Under "Full error"
  it says that `concat (thompson P) (thompson Q)` "has type `εNFA α (St P ⊕ St Q)`" but "is expected to have type
  `εNFA α (St (P.comp Q))`". You know that these two types are equal, but `rw` does not unfold `St` to see it. `change`
  with the goal written out repairs it. (`union_accepts` in the case `plus` fails in the same way.)
- In the case `star`, rewrite with `hstar` first. `(thompson P).accepts` is not in the goal before that, so `rw [ih]` finds
  nothing.
- `induction h` in `concat_split` itself fails with "Invalid target: Index in target's type is not a variable". Use
  variables for both states, and two equations after the path (W1).
- Do not `intro` the states `s`, `t` and the equations before `induction h`. It runs, but `ih` then speaks only about the
  state `s` you fixed (`ih : r = Sum.inl s → …`), and the next state is usually another one.
- With two equations and no edge, `rintro s t rfl rfl` fails: "invalid equality proof, it is not of the form (x = t) or
  (t = x)", for `Sum.inr s = Sum.inr t`. The first `rfl` has already used up the variable. Name the second equation and
  use `cases e` (R20).
- `obtain ⟨s', hs', rfl⟩ := hstep` for an edge of `concat` that starts in `.inl s` fails while the label is a variable:
  "`hstep : (match Sum.inl s, a with …) r` is not an inductive datatype". The gadget has one rule for letters and one for
  ε, so split the label first (R19). The same holds when you prove that an edge is there: "Invalid `⟨...⟩` notation".
- For a letter, the edges of `concat` are a plain image, `⟨t, h, rfl⟩`. For ε they are a union, so a side comes first:
  `.inl ⟨t, h, rfl⟩`. With `.inl` for a letter Lean says "Unknown constant `Membership.mem.inl`". `simp only [concat] at h`
  shows which of the two you have.
- Keep the remaining path `hp` in `induction h with | … | cons r p q a x hstep hp ih`. With `_` in its place you cannot
  use it when the edge changes parts.
- `y ++ z` spells the right word too, so the goal about the word closes. But the path from the `M₁` part to the `M₂` part
  needs its ε-move, so it has other labels, and the goal about the path cannot be proved.
- Rewrite with `Language.mem_mul` or `Language.mem_add` before `simp only [εNFA.mem_accepts_iff_exists_path]`. In the other
  order `M₁.accepts` and `M₂.accepts` are still hidden inside `*` or `+`, and they stay as they are.
- `rfl` does not prove `() ∈ εNFA.start 1` ("Type mismatch"): this membership is not an equation. In `charA c` the start
  set is `{false}`, so there it is one. Use `trivial` (R24).
- `simp` and `rw [Set.mem_singleton_iff]` make no progress on `w ∈ {[c]}` for languages. Use `rfl` or `change` (R6).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a regular expression | `induction r with \| zero => … \| epsilon => … \| char c => … \| plus P Q ihP ihQ => … \| …` | R21 |
| compute one step of a recursive function | `change T` | R22 |
| `Finite T` from the shape of `T` | `infer_instance` | R23 |
| language equation → one word | `ext w` | R1 |
| `w ∈ L + K`, `w ∈ L * K`, `w ∈ 1` | `rw [Language.mem_add]`, `rw [Language.mem_mul]`, `rw [Language.mem_one]` | R7, R8, R6 |
| `w ∈ M.accepts` → an accepting path | `simp only [εNFA.mem_accepts_iff_exists_path]` | R2 |
| name the parts of an `∃` in front of `→` | `rintro ⟨s, x, hs, hx⟩` | R3 |
| two cases from `∨` in front of `→` | `rintro (h \| h)` | R3 |
| prove an `∃` with `∧`, or leave a part open | `exact ⟨s, hs, ht⟩`, `refine ⟨s, hs, ?_⟩` | R4 |
| something is in `∅` | `exact h.elim` | R5 |
| prove `s ∈ Set.univ` | `trivial` | R24 |
| prove `p ∈ {t \| C ∧ t ∈ B}` | `exact ⟨hC, hB⟩` | R4 |
| a path without edges, with one more edge | `exact .nil _`, `exact .cons _ _ _ _ _ h1 h2` | R9, R10 |
| does this one path have an edge? | `cases h with \| nil s => … \| cons t s u a x hstep hp => …` | R11 |
| a fact about all paths | `induction h with \| nil s => … \| cons t s u a x hstep hp ih => …` | R12 |
| induction when an end is not a variable | state it for `p`, with `p = … →` after the path | W1 |
| cut or join a path | `rw [εNFA.isPath_append]` | R13 |
| the word that labels spell | `rw [List.reduceOption_append]`, `rw [List.reduceOption_cons_of_none]` | R14 |
| use the equation `p = f a` at once | `rintro a rfl` | R15 |
| `y ∈ f '' A` → `y` is `f a`, and back | `obtain ⟨a, ha, rfl⟩ := h`, `⟨a, ha, rfl⟩` | R16 |
| use a fact that asks for `f c = f a` | `obtain ⟨b, rfl, hb⟩ := H c rfl` | R17 |
| two cases from `p ∈ A ∪ B` | `rcases h with h \| h` | R18 |
| ε or a letter? | `cases a with \| none => … \| some c => …` | R19 |
| equation between tagged states | `cases e` | R20 |
| see the state | infoview | |
