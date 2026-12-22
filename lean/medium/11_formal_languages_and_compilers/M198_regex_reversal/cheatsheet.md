# M198 · Reversing a regular expression: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E129 (a regular expression matches a word) is the warm-up: it
introduces `RegularExpression`, `matches'` and the operations on languages. The parts you need are repeated
here. **New here:** induction on a regular expression, a function that rewrites its syntax, and the reverse of a
language.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ X` is a proof state: hypotheses `Γ`, goal `X`. A cell shows only the hypotheses that change.
- `G` is "the rest of your goal" (`G : Language α → Prop`, for example). The step changes only the part inside
  `G (…)`, wherever it sits in a larger goal.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type: the alphabet (the type of letters).
  `P Q : RegularExpression α` are regular expressions, `L M : Language α` are languages.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's own objects: `stars P` counts how many times `star` occurs in `P`, and for
`P : RegularExpression Bool`, `flipBits P` replaces every letter `true` by `false` and the other way round.

## Reading the goals

| You see | It means |
|---|---|
| `RegularExpression α` | the type of regular expressions: trees with six constructors. The expression itself is only syntax |
| `RegularExpression.zero`, `RegularExpression.epsilon` | the expressions that match no word, and only the empty word |
| `RegularExpression.char a` | the expression that matches only the one-letter word `[a]` |
| `P.plus Q`, `P.comp Q`, `P.star` | "`P` or `Q`"; "`P`, then `Q`"; "any number of rounds of `P`" |
| `P.matches'` | the language of `P`: the set of words it matches. The `'` is part of the name |
| `Language α` | a set of words, that is, of `List α` |
| `0`, `1` (languages) | the language with no word; the language whose only word is the empty word `[]` |
| `{[a]}` (a language) | the language whose only word is `[a]` |
| `L + M`, `L * M` (languages) | the union; all words `u ++ v` with `u ∈ L` and `v ∈ M` |
| `L∗` | the Kleene star: all words made by appending zero or more words of `L`. The notation needs `open Computability`; `∗` is typed `\ast` and is not the `*` on the keyboard |
| `L.reverse`, `Language.reverse 0` | the words of the language, each written backwards |
| `w.reverse` (`w : List α`) | the word `w` written backwards. Same name as above, but on a list |

---

## Part 1 · `rrev_matches`

Statement: `(rrev P).matches' = P.matches'.reverse`. Changing the syntax with `rrev` and reversing the words of
the language give the same result.

`rrev` and `matches'` are both defined by recursion on the tree `P`, so the proof is an induction on `P`. In each
case, one layer of both functions is computed, and what remains is a fact about one operation on languages.

### Induction on a regular expression

**R1 · `induction P with | zero => … | epsilon => … | char a => … | plus P Q ihP ihQ => … | comp P Q ihP ihQ => … | star P ih => …`**
changes the **goal list**: one goal per constructor. `plus` and `comp` have two parts, so they give two induction
hypotheses; `star` gives one; the other three give none. Placeholders: `(T : RegularExpression α → Prop)
(P : RegularExpression α)`.

| Before | After |
|---|---|
| `P : RegularExpression α ⊢ T P` | `⊢ T RegularExpression.zero`, `⊢ T RegularExpression.epsilon`, `a : α ⊢ T (RegularExpression.char a)`, `ihP : T P, ihQ : T Q ⊢ T (P.plus Q)`, `ihP : T P, ihQ : T Q ⊢ T (P.comp Q)`, `ih : T P ⊢ T P.star` |

### Computing one layer

**R2 · `simp only [f]`** changes the **goal**: a recursive function `f` applied to a constructor becomes the
right-hand side of its defining equation. It stops at `f P`, because `P` is a variable and no equation fits.
Placeholders: `(P : RegularExpression α)`, and `f` is any function defined by cases, here `stars`.

| Before | After `simp only [stars]` |
|---|---|
| `⊢ G (stars P.star)` | `⊢ G (stars P + 1)` |

**R3 · `simp only [RegularExpression.matches']`** changes the **goal**: the same step for Mathlib's `matches'`.
Each constructor becomes an operation on languages. You can put it in one call with R2:
`simp only [f, RegularExpression.matches']`. Placeholders: `(P Q : RegularExpression α) (a : α)`.

| Before | After |
|---|---|
| `⊢ G RegularExpression.zero.matches'` | `⊢ G 0` |
| `⊢ G RegularExpression.epsilon.matches'` | `⊢ G 1` |
| `⊢ G (RegularExpression.char a).matches'` | `⊢ G {[a]}` |
| `⊢ G (P.plus Q).matches'` | `⊢ G (P.matches' + Q.matches')` |
| `⊢ G (P.comp Q).matches'` | `⊢ G (P.matches' * Q.matches')` |
| `⊢ G P.star.matches'` | `⊢ G P.matches'∗` |

### Pushing `reverse` through an operation on languages

**R4 · `rw [Language.reverse_zero]`, `rw [Language.reverse_one]`** change the **goal**: no word, and only the empty
word, stay the same when written backwards.

| Before | After |
|---|---|
| `⊢ G (Language.reverse 0)` | `⊢ G 0` |
| `⊢ G (Language.reverse 1)` | `⊢ G 1` |

**R5 · `rw [Language.reverse_add]`** changes the **goal**. The lemma is
`(L + M).reverse = L.reverse + M.reverse`. Placeholders: `(L M : Language α)`.

| Before | After |
|---|---|
| `⊢ G (L + M).reverse` | `⊢ G (L.reverse + M.reverse)` |

**R6 · `rw [Language.reverse_mul]`** changes the **goal**. The lemma is `(L * M).reverse = M.reverse * L.reverse`.
The factors change places: `u ++ v` written backwards is `v.reverse ++ u.reverse`. Placeholders:
`(L M : Language α)`.

| Before | After |
|---|---|
| `⊢ G (L * M).reverse` | `⊢ G (M.reverse * L.reverse)` |

**R7 · `rw [Language.reverse_kstar]`** changes the **goal**. The lemma is `L∗.reverse = L.reverse∗`: the rounds
come in the opposite order, but any number of rounds is allowed anyway. Placeholders: `(L : Language α)`.

| Before | After |
|---|---|
| `⊢ G L∗.reverse` | `⊢ G L.reverse∗` |

### From languages to words

**R8 · `ext w`** changes the **goal and the context**: two languages are equal when they contain the same words.
Placeholders: `(L M : Language α)`.

| Before | After |
|---|---|
| `⊢ L = M` | `w : List α ⊢ w ∈ L ↔ w ∈ M` |

**R9 · `rw [Language.mem_reverse]`** changes the **goal**. The lemma is `w ∈ L.reverse ↔ w.reverse ∈ L`. On the left
`reverse` acts on the language, on the right on the word. Placeholders: `(L : Language α) (w : List α)`.

| Before | After |
|---|---|
| `⊢ G (w ∈ L.reverse)` | `⊢ G (w.reverse ∈ L)` |

**R10 · `change T`** changes the **goal** to `T`, when the two are equal by unfolding definitions. Here `u ∈ {v}`
unfolds to `u = v`. You write the whole new goal, so one `change` can restate both sides of an `↔`. It also unfolds
`matches'` on a constructor and membership in `L.reverse`, but it is easier to write `T` when the goal already shows
what is there. Placeholders:
`(u v : List α) (B : Prop)`.

| Before | After `change u = v ↔ B` |
|---|---|
| `⊢ u ∈ {v} ↔ B` | `⊢ u = v ↔ B` |

**R11 · `rw [List.reverse_eq_iff]`, then `rw [List.reverse_singleton]`** change the **goal**. The first lemma is
`u.reverse = v ↔ u = v.reverse`: it moves `reverse` to the other side. The second is `[a].reverse = [a]`.
Placeholders: `(u v : List α) (a : α)`.

| Before | After |
|---|---|
| `⊢ G (u.reverse = v)` | `⊢ G (u = v.reverse)` |
| `⊢ G [a].reverse` | `⊢ G [a]` |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1: induction for a function that changes the tree.** The claim is `stars (flipBits P) = stars P`: changing
letters adds no star. After R1, `rfl` closes the three cases without parts. In the case `star P`, one layer of both
functions is computed (R2), and then the induction hypothesis fits:

| Before | After `simp only [flipBits, stars]` |
|---|---|
| `ih : stars (flipBits P) = stars P ⊢ stars (flipBits P.star) = stars P.star` | `ih : stars (flipBits P) = stars P ⊢ stars (flipBits P) + 1 = stars P + 1` |

`rw [ih]` makes both sides the same, and `rw` then closes the goal by itself. The cases `plus` and `comp` go the
same way with `rw [ihP, ihQ]`.

**W2: `reverse` goes inside one operation at a time** (R6, then R5, then R7). After the last `rw` both sides are the
same, and the goal is closed:

```lean-goal
⊢ ((K + L) * M∗).reverse = M.reverse∗ * (K.reverse + L.reverse)
⊢ M∗.reverse * (K + L).reverse = M.reverse∗ * (K.reverse + L.reverse)
⊢ M∗.reverse * (K.reverse + L.reverse) = M.reverse∗ * (K.reverse + L.reverse)
```

**W3: a language equation proved word by word** (R8, then R9 twice). `rw [List.reverse_reverse]`, the lemma
`w.reverse.reverse = w`, closes the last goal:

```lean-goal
⊢ L.reverse.reverse = L
⊢ w ∈ L.reverse.reverse ↔ w ∈ L
⊢ w.reverse ∈ L.reverse ↔ w ∈ L
⊢ w.reverse.reverse ∈ L ↔ w ∈ L
```

---

## Traps

- `rw [ihP]` before R2 and R3 fails with "Did not find an occurrence of the pattern `(rrev P).matches'`". The goal
  still has `rrev (P.comp Q)`. Compute one layer first.
- `rw [RegularExpression.matches'_mul]` fails on `(P.comp Q).matches'` with "Did not find an occurrence of the
  pattern `(?P * ?Q).matches'`". The lemma is stated with `*`, but induction shows the constructor `comp`. The same
  holds for `matches'_add` and `plus`. `simp only [RegularExpression.matches']` (R3) works on the constructors.
- Plain `simp` writes a union of languages as `⊔` instead of `+`. In the case `plus`, `simp [rrev, ihP, ihQ]` stops
  at a goal with `⊔`, and there `rw [Language.reverse_add]` no longer finds `(?l + ?m).reverse`. This is not a dead
  end, because `rfl` closes that goal, but `simp only` with the names you want avoids it.
- `rfl` closes the case `zero`, but fails for `epsilon` and `char` ("is not definitionally equal to the right-hand
  side"). There the two languages contain the same words, but not by unfolding definitions alone.
- `rw [Set.mem_singleton_iff]` and `simp` both fail on `w ∈ {[a]}` when `{[a]}` is a `Language`: the lemma is about
  `Set`, and Lean does not look through the name `Language` here. Use `change` (R10).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a regular expression | `induction P with …` (six cases) | R1 |
| compute one layer of a recursive function | `simp only [f]` | R2 |
| language of a constructor → operation on languages | `simp only [RegularExpression.matches']` | R3 |
| use an induction hypothesis | `rw [ih]` | TACTIC_STATES |
| reverse of `0`, of `1` | `rw [Language.reverse_zero]`, `rw [Language.reverse_one]` | R4 |
| reverse of `L + M` | `rw [Language.reverse_add]` | R5 |
| reverse of `L * M` (factors swap) | `rw [Language.reverse_mul]` | R6 |
| reverse of `L∗` | `rw [Language.reverse_kstar]` | R7 |
| language equation → one word | `ext w` | R8 |
| `w ∈ L.reverse` → `w.reverse ∈ L` | `rw [Language.mem_reverse]` | R9 |
| `u ∈ {v}` → `u = v` | `change u = v ↔ …` | R10 |
| `u.reverse = v` → `u = v.reverse` | `rw [List.reverse_eq_iff]` | R11 |
| `[a].reverse` → `[a]` | `rw [List.reverse_singleton]` | R11 |
| see the state | infoview | |
