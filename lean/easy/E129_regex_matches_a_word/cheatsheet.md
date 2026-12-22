# E129 · A regular expression matches a word: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `rw`, `apply`, `show` and `simp`. **New here:**
Mathlib's languages (`Language`) and regular expressions (`RegularExpression`):

- **A word** over an alphabet `α` is a list `w : List α`. The empty word is `[]`, and `u ++ v` is `u`
  followed by `v`.
- **A language** `L : Language α` is a set of words. `w ∈ L` says that `w` is one of them.
- **A regular expression** `R : RegularExpression α` is only syntax: a tree built from letters. Its
  meaning is the language `R.matches'`, so "`R` matches `w`" is written `w ∈ R.matches'`.

## How to read an entry

Each entry is one tactic, or one lemma used with `rw` or `apply`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Language α → Prop`). The step changes only the part inside
  `P (…)`, wherever it sits in a larger goal.
- `{α : Type}` is any type; it is the alphabet.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `RegularExpression.char a` | the regular expression that matches only the one-letter word `[a]` |
| `R * S` (regular expressions) | the regular expression "first `R`, then `S`" |
| `R.star` | the regular expression "`R`, any number of times", written R* on paper |
| `R.matches'` | the language of `R`: the set of words it matches. The `'` is part of the name |
| `{w}` (a language) | the language whose only word is `w`; `{[a]}` contains the one-letter word `[a]` |
| `L * M` (languages) | all words `u ++ v` with `u ∈ L` and `v ∈ M` |
| `L∗` | the Kleene star of `L`: all words made by appending zero or more words of `L`. The notation needs `open Computability`, and `∗` is typed `\ast`; it is not the `*` on the keyboard |
| `ws.flatten` | the words in the list `ws : List (List α)` appended in order: `[[1], [2, 3]].flatten` is `[1, 2, 3]` |
| `case a` | only a label that `apply` puts on a goal; it has nothing to do with the letter `a` |

---

## Part 1 · `matches_abb`

Statement: for any letters `a` and `b`, the word `[a, b, b]` is in the language of
`char a * (char b).star`. The proof has to say how the word is matched: which part comes from
`char a`, which part comes from the star, and which piece each round of the star matches.

### From a regular expression to its language

**R1 · `rw [RegularExpression.matches'_mul]`** changes the **goal**. The lemma is
`(R * S).matches' = R.matches' * S.matches'`: the `*` on the left joins regular expressions, and the
`*` on the right multiplies languages. Placeholders:
`{α : Type} (R S : RegularExpression α) (P : Language α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (R * S).matches'` | `⊢ P (R.matches' * S.matches')` |

**R2 · `rw [RegularExpression.matches'_star]`** changes the **goal**. The lemma is
`R.star.matches' = R.matches'∗`. Placeholders:
`{α : Type} (R : RegularExpression α) (P : Language α → Prop)`.

| Before | After |
|---|---|
| `⊢ P R.star.matches'` | `⊢ P R.matches'∗` |

**R3 · `rw [RegularExpression.matches'_char]`** changes the **goal**. The lemma is
`(RegularExpression.char c).matches' = {[c]}`. One `rw` does one letter; for a second letter, name the
lemma a second time. Placeholders: `{α : Type} (c : α) (P : Language α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (RegularExpression.char c).matches'` | `⊢ P {[c]}` |

`simp` knows these three lemmas and applies them all by itself.

### Membership in a product and in a star

**R4 · `show w' ∈ _`** changes the **goal**: it replaces the word by another way of writing the same
word. Lean checks that the two are equal by computing, and `_` keeps the language as it is. R5 and R7
need the word in a certain shape, and this step is where you choose the parts. Placeholders:
`{α : Type} (c d e : α) (L : Language α)`; the step is `show [c, d] ++ [e] ∈ _`.

| Before | After |
|---|---|
| `⊢ [c, d, e] ∈ L` | `⊢ [c, d] ++ [e] ∈ L` |

**R5 · `apply Language.append_mem_mul`** changes the **goal list**: one goal becomes two, one for each
part of the word. The lemma is `u ∈ L → v ∈ M → u ++ v ∈ L * M`. Placeholders:
`{α : Type} (L M : Language α) (u v : List α)`.

| Before | After |
|---|---|
| `⊢ u ++ v ∈ L * M` | `⊢ u ∈ L`, `⊢ v ∈ M` |

**R6 · `rfl`** **closes** the goal `w ∈ {w}`: a one-word language contains its word. By definition the
membership is the equation `w = w`. Placeholders: `{α : Type} (w : List α)`.

| Goal | Closed by |
|---|---|
| `⊢ w ∈ {w}` | `rfl` |

**R7 · `apply Language.join_mem_kstar`** changes the **goal**: to show that a word is in `L∗`, it is
enough that every piece is in `L`. The lemma is `(∀ y ∈ ws, y ∈ L) → ws.flatten ∈ L∗`.
Placeholders: `{α : Type} (L : Language α) (ws : List (List α))`.

| Before | After |
|---|---|
| `⊢ ws.flatten ∈ L∗` | `⊢ ∀ y ∈ ws, y ∈ L` |

**R8 · `simp`** changes the **goal**: a statement about every member of a list literal becomes a
statement about the members themselves. Equal members are listed once. Placeholders:
`{α : Type} (L : Language α) (u : List α)`.

| Before | After |
|---|---|
| `⊢ ∀ y ∈ [u, u, u], y ∈ L` | `⊢ u ∈ L` |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1 · a product.** `[1, 2, 3]` is in `{[1, 2]} * {[3]}`: R4 cuts the word, R5 splits the goal, and R6
closes both parts.

```lean-goal
⊢ [1, 2, 3] ∈ {[1, 2]} * {[3]}
⊢ [1, 2] ++ [3] ∈ {[1, 2]} * {[3]}
⊢ [1, 2] ∈ {[1, 2]}
⊢ [3] ∈ {[3]}
```

**W2 · a star.** Three rounds of `{[c, d]}`: R4 with one piece per round, R7, R8, then R6.

```lean-goal
⊢ [c, d, c, d, c, d] ∈ {[c, d]}∗
⊢ [[c, d], [c, d], [c, d]].flatten ∈ {[c, d]}∗
⊢ ∀ y ∈ [[c, d], [c, d], [c, d]], y ∈ {[c, d]}
⊢ [c, d] ∈ {[c, d]}
```

---

## Traps

- `apply Language.append_mem_mul` directly on `[a, b, b] ∈ …` fails with "could not unify the
  conclusion": Lean does not guess where to cut the word. Do R4 first. The same holds for
  `Language.join_mem_kstar`, which needs a visible `.flatten`.
- The pieces of a star are words, not letters. `[b, b].flatten` is a type error; the list of pieces is
  `[[b], [b]]`.
- `show` accepts any cut that spells the same word, also a useless one. After
  `show [a, b] ++ [b] ∈ _`, R5 leaves `[a, b] ∈ {[a]}`, which is false.
- `simp` does not close `[b] ∈ {[b]}`; it reports "simp made no progress". Use `rfl` (R6).
- `rw [RegularExpression.matches'_char]` fails at the start: the goal contains the language of the
  whole expression, not yet the language of `char a`. Do R1 first, and R2 before the second letter.
- Step 1 of the SKELETON is there for you, not for Lean: `apply` can unfold `matches'` by itself, so
  the proof also goes through without R1–R3. The goals are then harder to read.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| language of `R * S` → product of languages | `rw [RegularExpression.matches'_mul]` | R1 |
| language of `R.star` → star of a language | `rw [RegularExpression.matches'_star]` | R2 |
| language of `char c` → `{[c]}` | `rw [RegularExpression.matches'_char]` | R3 |
| choose the parts of a word | `show u ++ v ∈ _` / `show [u, v].flatten ∈ _` | R4 |
| `u ++ v ∈ L * M` → one goal per part | `apply Language.append_mem_mul` | R5 |
| `w ∈ {w}` | `rfl` | R6 |
| `ws.flatten ∈ L∗` → check each piece | `apply Language.join_mem_kstar` | R7 |
| `∀ y ∈ [u, u], …` → the members | `simp` | R8 |
| see the state | infoview | |
