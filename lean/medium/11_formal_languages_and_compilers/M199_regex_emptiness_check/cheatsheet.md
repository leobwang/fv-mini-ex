# M199 · Deciding whether a regular expression matches nothing: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E129 (a regular expression matches a word) is the warm-up: it
introduces `RegularExpression`, `matches'` and products of languages. The parts you need are repeated here.
**New here:** induction on a regular expression, the empty language `0`, and proving by hand a fact about products
of languages (Mathlib states it only for sets, and those lemmas are banned here).

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `F` is "the rest of your goal". The step changes only the part inside `F (…)`, wherever it sits in a larger
  goal. (Other guides call it `P`; here `P` and `Q` are regular expressions.)
- "no goals" means the step closed the goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type: the alphabet, that is, the type of letters.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's own functions on regular expressions: `letterFree P : Bool` is `true` when no letter occurs in `P`,
`letters P : ℕ` counts the letters in `P`, and `size P : ℕ` counts the constructors.

## Reading the goals

| You see | It means |
|---|---|
| `List α`, `[]`, `u ++ v` | a word over the alphabet `α`; the empty word; `u` followed by `v` |
| `L : Language α` | a set of words. `w ∈ L`: the word `w` is in `L` |
| `w ∉ L` | `w` is not in `L`. By definition this is `w ∈ L → False` |
| `0` (a language) | the language with no words |
| `1` (a language) | the language whose only word is `[]`. It is not empty |
| `{w}` (a language) | the language whose only word is `w`; `{[a]}` contains the one-letter word `[a]` |
| `L + K` | the words in `L` or in `K` (union) |
| `L * K` | all words `u ++ v` with `u ∈ L` and `v ∈ K` |
| `KStar.kstar L` | the Kleene star, L* on paper: all words made by appending zero or more words of `L` |
| `L ⊓ K` | the words that are in both `L` and `K` (guide only) |
| `P.matches'` | the language that the regular expression `P` describes. The `'` is part of the name |
| `RegularExpression.zero`, `.epsilon`, `.char a` | the expressions that match nothing, only `[]`, only `[a]` |
| `P.plus Q`, `P.comp Q`, `P.star` | the expressions for "`P` or `Q`", "`P`, then `Q`", "`P`, any number of times" |
| `isEmpty P = true` | the function answered `true`. `isEmpty P` is a `Bool`, and `= true` turns it into a statement |
| `b && c`, `b \|\| c` | "and", "or" computed on `Bool`; `∧`, `∨` are the statements |

---

## Part 1 · `isEmpty_iff`

Statement: `isEmpty P = true ↔ P.matches' = 0`, for every regular expression `P`. The left side is a computation
on the syntax of `P`; the right side says that no word matches `P`. This is a decision procedure for "matches
nothing" together with the proof that its answer is right.

`P` can be arbitrarily large, so the proof goes by induction on it. The expressions that match nothing are built
from `0`: for `P + Q` both parts must match nothing, for `P * Q` one part is enough. The second claim is a fact
about languages, and it needs its own proof.

### A language and its words

**R1 · `constructor`** changes the **goal list**: an `↔` becomes its two directions, first `→`, then `←`.
Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R2 · `ext w`** changes the **goal and the context**: two languages are equal when they contain the same words.
Placeholders: `{α : Type} (L K : Language α)`.

| Before | After |
|---|---|
| `⊢ L = K` | `w : List α ⊢ w ∈ L ↔ w ∈ K` |

**R3 · `exact Language.notMem_zero w`** **closes** the goal `w ∉ 0`: the language `0` has no words. If you have
`hw : w ∈ 0` and the goal is `False`, then `exact Language.notMem_zero w hw` closes it. Placeholders:
`{α : Type} (w : List α)`.

| Before | After |
|---|---|
| `⊢ w ∉ 0` | no goals |

**R4 · `refine iff_of_false ?_ ?_`** changes the **goal list**: two false statements are equivalent, so you prove
both negations. The lemma is `iff_of_false : ¬A → ¬B → (A ↔ B)`. If you already have a proof of one part, write it
in place of its `?_`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ ¬A`, `⊢ ¬B` |

**R5 · `refine iff_of_true ?_ ?_`** changes the **goal list**: two true statements are equivalent. The lemma is
`iff_of_true : A → B → (A ↔ B)`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A`, `⊢ B` |

### Proof by contradiction, and getting a word out of a negation

**R6 · `by_contra hne`** changes the **goal and the context**: assume that the goal is false, and derive `False`.
Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ A` | `hne : ¬A ⊢ False` |

**R7 · `rw [not_or] at h`** changes the **context**. The lemma is `¬(A ∨ B) ↔ ¬A ∧ ¬B`. Placeholders:
`(A B C : Prop)`; `C` is the goal, which does not change.

| Before | After |
|---|---|
| `h : ¬(A ∨ B) ⊢ C` | `h : ¬A ∧ ¬B ⊢ C` |

**R8 · `rw [not_forall_not]`** changes the **goal** (with `at h`, the **context**). The lemma is
`(¬∀ x, ¬p x) ↔ ∃ x, p x`. It applies to `w ∉ L`, which is short for `¬(w ∈ L)`: if not every word is outside `L`,
then some word is in `L`. Placeholders: `{α : Type} (L : Language α)`.

| Before | After |
|---|---|
| `⊢ ¬∀ (w : List α), w ∉ L` | `⊢ ∃ x, x ∈ L` |

**R9 · `obtain ⟨⟨u, hu⟩, v, hv⟩ := h`** changes the **context**: it takes an `∧` of two `∃` apart and names the
witnesses `u`, `v` and their properties. Placeholders: `{β : Type} (p q : β → Prop) (C : Prop)`.

| Before | After |
|---|---|
| `h : (∃ x, p x) ∧ ∃ y, q y ⊢ C` | `u : β, hu : p u, v : β, hv : q v ⊢ C` |

**R10 · `rw [e] at h`**, with a general fact `e : ∀ x, p x ↔ q x`, changes the **context**: `rw` finds the `x` by
itself. Without `at h` it rewrites the goal. A second `e` in the same `rw [e, e]` does the next instance, for
another `x`. Placeholders: `{β : Type} (p q : β → Prop) (a : β) (C : Prop)`.

| Before | After |
|---|---|
| `h : p a ⊢ C` | `h : q a ⊢ C` |

**R11 · `apply h w`**, with `h : ∀ w, w ∉ L`, changes the **goal** from `False` to `w ∈ L`: because `L` has no
words, a word in `L` is a contradiction. You choose the word. Placeholders:
`{α : Type} (L : Language α) (w : List α)`.

| Before | After |
|---|---|
| `h : ∀ (w : List α), w ∉ L ⊢ False` | `h : ∀ (w : List α), w ∉ L ⊢ w ∈ L` |

### Products of languages

**R12 · `apply Language.append_mem_mul`** changes the **goal list**: one goal for each part of the word. The lemma
is `u ∈ L → v ∈ K → u ++ v ∈ L * K`; with both proofs at hand, write
`exact Language.append_mem_mul hu hv`. Placeholders: `{α : Type} (L K : Language α) (u v : List α)`.

| Before | After |
|---|---|
| `⊢ u ++ v ∈ L * K` | `⊢ u ∈ L`, `⊢ v ∈ K` |

**R13 · `rcases h with h | h`** changes the **goal list and the context**: one goal for each side of an `∨`.
Placeholders: `(A B C : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B ⊢ C` | `h : A ⊢ C`, `h : B ⊢ C` |

**R14 · `rw [zero_mul]`, `rw [mul_zero]`** change the **goal**: a product with the language `0` is `0`. These are
the general lemmas `0 * a = 0` and `a * 0 = 0`; Mathlib knows that languages satisfy them. Placeholders:
`{α : Type} (L : Language α)`.

| Before | After |
|---|---|
| `⊢ F (0 * L)` | `⊢ F 0` |
| `⊢ F (L * 0)` | `⊢ F 0` |

### Induction on a regular expression

**R15 · `induction P with | zero => … | epsilon => … | char a => … | plus P Q ihP ihQ => … | comp P Q ihP ihQ => …
| star P ih => …`** changes the **goal list**: one goal per constructor of `RegularExpression`, with one induction
hypothesis per smaller expression. Placeholders: `{α : Type} (T : RegularExpression α → Prop)`.

| Before | After: the first three goals |
|---|---|
| `P : RegularExpression α ⊢ T P` | `⊢ T RegularExpression.zero`, `⊢ T RegularExpression.epsilon`, `a : α ⊢ T (RegularExpression.char a)` |

| After: the last three goals |
|---|
| `ihP : T P, ihQ : T Q ⊢ T (P.plus Q)` |
| `ihP : T P, ihQ : T Q ⊢ T (P.comp Q)` |
| `ih : T P ⊢ T P.star` |

**R16 · `exact Bool.false_ne_true`** **closes** `¬(b = true)` when `b` computes to `false`. Lean unfolds the
function on a concrete constructor by itself. Placeholders: `{α : Type} (c : α)`.

| Before | After |
|---|---|
| `⊢ ¬letterFree (RegularExpression.char c) = true` | no goals |

**R17 · `rfl`** **closes** what holds by computing: a function applied to a concrete constructor, or a word in a
one-word language (`w ∈ {w}` is by definition the equation `w = w`). Placeholders: `{α : Type} (c d : α)`.

| Before | After |
|---|---|
| `⊢ letterFree RegularExpression.epsilon = true` | no goals |
| `⊢ [c, d] ∈ {[c, d]}` | no goals |
| `⊢ [] ∈ 1` | no goals |

**R18 · `change T`** changes the **goal** to `T`, when the two are equal by unfolding definitions. Use it to unfold
a recursive function by one constructor. Placeholders:
`(P Q : RegularExpression α) (F : Bool → Language α → Prop)`.

| Before | After |
|---|---|
| `⊢ F (letterFree (P.plus Q)) (P.plus Q).matches'` | `⊢ F (letterFree P && letterFree Q) (P.matches' + Q.matches')` |

The six equations for `matches'`, one per constructor. Each holds by unfolding, so `change` may replace one side by
the other, and `exact` accepts a proof about the right side when the goal shows the left side:

| The goal shows | It is the language |
|---|---|
| `RegularExpression.zero.matches'` | `0` |
| `RegularExpression.epsilon.matches'` | `1` |
| `(RegularExpression.char a).matches'` | `{[a]}` |
| `(P.plus Q).matches'` | `P.matches' + Q.matches'` |
| `(P.comp Q).matches'` | `P.matches' * Q.matches'` |
| `P.star.matches'` | `KStar.kstar P.matches'` |

**R19 · `rw [Bool.and_eq_true]`, `rw [Bool.or_eq_true]`** change the **goal**: a `Bool` computation becomes a
statement with `∧` or `∨`. Placeholders: `(b c : Bool) (F : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ F ((b && c) = true)` | `⊢ F (b = true ∧ c = true)` |
| `⊢ F ((b \|\| c) = true)` | `⊢ F (b = true ∨ c = true)` |

**R20 · `rw [add_eq_zero]`** changes the **goal**: a sum is `0` exactly when both parts are `0`. The lemma holds
where nothing is below `0`, as in `ℕ`; languages, ordered by "is contained in", qualify. For products of
languages this rewrite does not exist (see Traps). Placeholders: `{α : Type} (L K : Language α) (F : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ F (L + K = 0)` | `⊢ F (L = 0 ∧ K = 0)` |

**R21 · `apply and_congr`, `apply or_congr`** change the **goal list**: one `↔` for the left parts, one for the
right parts. With both proofs at hand, write `exact and_congr h1 h2`. Placeholders: `(A B C D : Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ B ↔ C ∧ D` | `⊢ A ↔ C`, `⊢ B ↔ D` |
| `⊢ A ∨ B ↔ C ∨ D` | `⊢ A ↔ C`, `⊢ B ↔ D` |

**R22 · `exact Language.nil_mem_kstar L`** **closes** the goal "the empty word is in the star of `L`", for every
`L`, also for `0`: zero words of `L` in a row give `[]`. `L` must be a language: in the exercise it is `P.matches'`
(see the equations in R18), not the expression `P`. Placeholders: `{α : Type} (L : Language α)`.

| Before | After |
|---|---|
| `⊢ [] ∈ KStar.kstar L` | no goals |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1: a fact about every expression, one constructor at a time** (R15, then R18), for `letters P ≤ size P`. In each
case, `change` unfolds both functions by one constructor, so that the parts in the goal are the ones the induction
hypotheses speak about:

```lean-goal
⊢ letters P ≤ size P
⊢ letters (P.comp Q) ≤ size (P.comp Q)
⊢ letters P + letters Q ≤ size P + size Q + 1
```

**W2: from "this language is `0`" to words, and back.** To prove `L ⊓ K = 0` from "no word of `L` is in `K`", use
R2, then R4 with R3 for the right side:

```lean-goal
⊢ L ⊓ K = 0
⊢ w ∈ L ⊓ K ↔ w ∈ 0
⊢ w ∉ L ⊓ K
```

In the other direction, put a word into the language, then rewrite the language to `0` (`rw [h] at hw`):

| Before | After `rw [h] at hw` |
|---|---|
| `h : L ⊓ K = 0, hw : w ∈ L ⊓ K ⊢ False` | `h : L ⊓ K = 0, hw : w ∈ 0 ⊢ False` |

**W3: a language is not `0` because you can name one of its words.** `[7]` is in `{[1, 2]} * K + {[7]}`, whatever
`K` is:

| Before | After `rw [h] at hw` |
|---|---|
| `hw : [7] ∈ {[1, 2]} * K + {[7]} ⊢ False` | `hw : [7] ∈ 0 ⊢ False` |

---

## Traps

- `rw [mul_eq_zero]`, the lemma you know from numbers, fails here: "failed to synthesize instance of type class
  `NoZeroDivisors (Language α)`". Mathlib states the property only for sets (those lemmas are banned here), so you prove it.
- `rw [add_eq_zero]` and `rw [RegularExpression.matches'_add]` both fail on `(P.plus Q).matches' = 0` with "Did not
  find an occurrence of the pattern": after `induction` the goal shows `P.plus Q`, not `P + Q`. Use `change` first
  (R18).
- If there is a `have` before `induction`, `rw [ihP]` fails with "Invalid rewrite argument: Expected an equality or
  iff proof or definition name, but `ihP` is a proof of …", although `ihP` is an `↔`. The hypothesis is fine; `rw`
  trips over an invisible mark that `have` leaves on the goal. `exact and_congr ihP ihQ` (R21) and
  `simp only [ihP, ihQ]` both work.
- Proving only `isEmpty P = true → P.matches' = 0` by induction and leaving `←` for later works. But the whole
  `↔` as the induction statement needs one induction instead of two.
- From `l * m = 0` you cannot prove `l = 0`: `m` may be the empty one. Assume that both are not `0` (R6, R7), and
  only then look for words.
- `rfl` proves `[] ∈ 1` and `[a] ∈ {[a]}`, but not `[] ∈ KStar.kstar L`: membership in a star is an `∃`. Use R22.
- `Language.nil_mem_kstar P`, with the expression `P`, fails with "Application type mismatch: The argument `P` has
  type `RegularExpression α` but is expected to have type `Language ?m`". Give it the language: `P.matches'`.
- With `h : L = 0` in the context, `exact Language.notMem_zero w` fails on `w ∉ L` ("Type mismatch"), and
  `rw [zero_mul]` fails on `L * K = 0` ("Did not find an occurrence of the pattern"): the goal does not show `0`
  yet. Put `rw [h]` first.
- `decide` fails on a case such as `¬isEmpty RegularExpression.epsilon = true`: "Expected type must not contain free
  variables". The alphabet `α` is a variable. Use R16.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add a fact | `have h : T := by …` | TACTIC_STATES |
| both directions of `↔` | `constructor` | R1 |
| language equation → one word | `ext w` | R2 |
| no word is in `0` | `Language.notMem_zero w` | R3 |
| `↔` between false / true statements | `refine iff_of_false ?_ ?_` / `iff_of_true` | R4, R5 |
| assume the opposite | `by_contra hne` | R6 |
| `¬(A ∨ B)` → `¬A ∧ ¬B` | `rw [not_or] at h` | R7 |
| "not all outside" → "some inside" | `rw [not_forall_not]` | R8 |
| name the witnesses | `obtain ⟨⟨u, hu⟩, v, hv⟩ := h` | R9 |
| use a general `↔` in a hypothesis | `rw [e] at h` | R10 |
| contradiction from a word in an empty language | `apply h w` | R11 |
| a word of `L * K` | `Language.append_mem_mul hu hv` | R12 |
| two cases from `A ∨ B` | `rcases h with h \| h` | R13 |
| `0 * L`, `L * 0` | `rw [zero_mul]`, `rw [mul_zero]` | R14 |
| induction on an expression | `induction P with …` | R15 |
| `¬false = true` | `exact Bool.false_ne_true` | R16 |
| holds by computing | `rfl` | R17 |
| unfold one constructor (six equations for `matches'`) | `change T` | R18 |
| `&&`, `\|\|` → `∧`, `∨` | `rw [Bool.and_eq_true]`, `rw [Bool.or_eq_true]` | R19 |
| `L + K = 0` | `rw [add_eq_zero]` | R20 |
| `↔` part by part | `and_congr h1 h2`, `or_congr h1 h2` | R21 |
| `[]` in a star | `Language.nil_mem_kstar L` (`L` is a language) | R22 |
