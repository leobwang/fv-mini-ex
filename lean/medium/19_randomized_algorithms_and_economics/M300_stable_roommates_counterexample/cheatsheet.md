# M300 · Stable roommates can have no stable matching: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E158 has the same words (rank table, blocking pair) for men
and women. **New here:** matching inside one group, and finite case analysis on an unknown function.

- A **rank table** `rank i j` gives the place of `j` on `i`'s list, 0 = best. So *smaller is better*: "`i`
  prefers `j` to `k`" is `rank i j < rank i k`.
- A **pairing** is a function `μ`, person → roommate, that never returns the person (`μ i ≠ i`) and undoes
  itself (`μ (μ i) = i`; such a function is called an *involution*).
- A **blocking pair** is two persons who are not roommates and prefer each other to their roommates. A pairing
  is **stable** when it has none.
- Between two sides (men and women, hospitals and students) a stable matching always exists: the Gale–Shapley
  algorithm finds one. This problem shows that the two sides are needed. Within one group it can fail.

## How to read an entry

Each entry is one tactic. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `G` alone, as a goal, is any goal: the step does not touch it. `P` is "the rest of your goal".
- The guide's own definitions play the role of the exercise's: `Law f` is a law with two parts about a function
  `f`; `value i x` is what item `x` is worth to person `i`; `Envies a i j` says that person `i` would rather
  have the item of `j`, when `a` gives each person an item.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 4` | the numbers `0, 1, 2, 3`; here the four persons |
| `μ : Fin 4 → Fin 4` | the pairing: `μ i` is the roommate of person `i` |
| `μ (μ i) = i` | the roommate of my roommate is me |
| `![![a, b], ![c, d]]` | a table with rows `a b` and `c d`; applied to a row, then a column |
| `rank i j < rank i (μ i)` | `i` prefers `j` to the present roommate |
| `∃ i j, Blocks μ i j` | some pair `i`, `j` blocks `μ` |
| `case inl`, `case inr.inl`, `case inr.inr` | the first, second and third alternative of `A ∨ B ∨ C` |
| `left✝`, `right✝` | a part you named `_`; it is there but you cannot refer to it |

---

## Part 1 · `no_stable`

Statement: every pairing `μ` of the four persons has a blocking pair. There are three pairings, one for each
roommate of person 3. The proof does not list all functions `μ`: it splits on `μ 3`, and the pairing law then
forces the other values.

The theorem ends in `:=`, so a tactic proof starts with `by`: replace `sorry` with `by`, and write the tactics
indented below it.

### Using the pairing law

**R1 · `obtain ⟨p, q⟩ := h i`** changes the **context**: the law `h`, which holds for all indices, is used at
the index `i`, and its two parts get names. `h` may be stated by a defined name; Lean looks inside it. Write
`_` for a part you do not need. Placeholders: `(f : Fin 3 → Fin 3) (i : Fin 3) (h : Law f)`, any goal `G`, where
`Law f` is `∀ i, f i ≠ 2 ∧ f (f i) = f i`.

| Before | After |
|---|---|
| `h : Law f ⊢ G` | `h : Law f, p : f i ≠ 2, q : f (f i) = f i ⊢ G` |

**R2 · `rw [← e]`** with `e : f i = j` changes the **goal**: the variable `j` is replaced by `f i`. The arrow
means "right to left". Use it when a law speaks about `f (f i)` and your goal about `f j`. Placeholders:
`{α : Type} (f : α → α) (P : α → Prop) (i j : α)`.

| Before | After |
|---|---|
| `e : f i = j ⊢ P (f j)` | `e : f i = j ⊢ P (f (f i))` |

**W1 · a general fact from a law** (guide W1). `intro i j e`, then R1 at `i`, then R2; the goal is now the
second part of the law:

```lean-goal
⊢ ∀ (i j : Fin 3), f i = j → f j = j
⊢ f j = j
⊢ f (f i) = f i
```

### Finite case analysis

**R3 · `omega` on `Fin n`** changes the **goal list**: it closes a goal that lists the values left for `x`.
`omega` is a decision procedure for linear arithmetic on integers; it knows that an element of `Fin n` is a
number below `n`. It reads the hypotheses in the context, so put the needed facts there first. A term such as
`f 1` counts as one unknown number. Placeholders: `(x : Fin 3)`.

| Before | After |
|---|---|
| `p : x ≠ 1 ⊢ x = 0 ∨ x = 2` | no goals |

**R4 · `rcases h with h | h | h`** changes the **goal list**: one goal per alternative, each with its own `h`.
Start each one with `·`. Placeholders: `(A B C G : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B ∨ C ⊢ G` | `h : A ⊢ G` \| `h : B ⊢ G` \| `h : C ⊢ G` |

**R5 · `have b := s i j`** changes the **context**: a general fact `s` is used at fixed indices. If you also have
its premise `e`, then `s i j e` gives the conclusion. Without `e` you get an implication, which R6 can use.
Placeholders: `(f : Fin 3 → Fin 3) (R : Fin 3 → Fin 3 → Prop) (i j : Fin 3)`,
`(s : ∀ i j, f i = j → R i j)`.

| Before | After `have b := s i j` | After `have c := s i j e` |
|---|---|---|
| `e : f i = j ⊢ G` | `e : f i = j, b : f i = j → R i j ⊢ G` | `e : f i = j, b : f i = j → R i j, c : R i j ⊢ G` |

**R6 · `omega` with implications** changes the **goal list**: it closes `x = 2` when the hypotheses exclude all
other values. Here `x = 0` would give `y = 1` by `b`, against `hy`, and `x = 1` is excluded by `p`. For each
wrong value, one hypothesis must exclude it. Placeholders: `(x y : Fin 3)`.

| Before | After |
|---|---|
| `p : x ≠ 1, hy : y = 2, b : x = 0 → y = 1 ⊢ x = 2` | no goals |

**W2 · which item is left** (guide W2). Three people hold three different items (`inj`). Person 0 has item 2 and
person 1 does not have item 1. R5 adds `b`, then R6 closes the goal:

| Before | After `have b := inj 0 1` | After `omega` |
|---|---|---|
| `h0 : a 0 = 2, p : a 1 ≠ 1 ⊢ a 1 = 0` | `h0 : a 0 = 2, p : a 1 ≠ 1, b : a 0 = a 1 → 0 = 1 ⊢ a 1 = 0` | no goals |

### Giving and checking the pair

**R7 · `refine ⟨a, b, ?_⟩`** changes the **goal**: you name the two witnesses of `∃ i j`, and `?_` is what is left
to prove. Placeholders: `{α : Type} (P : α → α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `⊢ ∃ i j, P i j` | `⊢ P a b` |

**R8 · `unfold D`** changes the **goal**: the defined name `D` is replaced by its body, with the arguments filled
in. Placeholders: `(a : Fin 3 → Fin 3) (i j : Fin 3)`, with the guide's `Envies`.

| Before | After |
|---|---|
| `⊢ Envies a i j` | `⊢ value i (a i) < value i (a j)` |

**R9 · `simp [table, h₁, h₂]`** changes the **goal list**: it closes a comparison of table entries. It replaces
`a 0` and `a 1` by their known values, unfolds the table, looks the entries up and compares the numbers. It also
handles `∧` and `≠` between numbers. Placeholders: `(a : Fin 3 → Fin 3)`, with the guide's table `value`.

| Before | After |
|---|---|
| `h0 : a 0 = 1, h1 : a 1 = 0 ⊢ value 0 (a 0) < value 0 (a 1)` | no goals |

**W3 · name a pair and check it** (guide W3). R7, then R8, then R9:

```lean-goal
⊢ ∃ i j, Envies a i j
⊢ Envies a 0 1
⊢ value 0 (a 0) < value 0 (a 1)
```

---

## Traps

- `decide`, `of_decide_eq_true` and `fin_cases` are banned: checking all functions `μ` by brute force hides
  the reason. Use R3 and R4 for the split and `omega`, `simp` or `rfl` for small facts about `Fin`.
- Do not name the pair (R7) before the split (R4). The blocking pair is different in each case, so no single
  pair works for every `μ`.
- `omega` fails with `omega could not prove the goal` and `No usable constraints found` when the facts are not
  in the context. It does not look inside `IsPairing`, and it does not use a `∀` such as `sym`: take the
  instances out first (R1, R5).
- If `omega` cannot find a roommate, go through the wrong persons one by one: which hypothesis excludes each?
  A person is excluded as their own roommate by R1, and as the roommate of somebody who already has another
  one by R5.
- In the proof of `sym`, `rw [e]` fails with `Did not find an occurrence of the pattern μ i`: the goal
  `μ j = i` contains `j`, not `μ i`. Write `rw [← e]` (R2).
- Plain `simp [rank, …]` on `Blocks μ i j` fails with `simp made no progress`, because `Blocks` is a name. Use
  R8 first.
- If `simp` leaves comparisons between `rank` entries, you forgot `rank` in the list. If `μ` is still
  in the goal, you forgot a hypothesis about `μ`. If `False` is left, the pair does not block: go back to the
  rank table.
- In `rank i j` the person who ranks comes first. Both arguments are in `Fin 4`, so Lean does not notice a swap.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the two parts of the pairing law at `i` | `obtain ⟨p, q⟩ := h i` | R1 |
| replace `j` by `μ i`, from `e : μ i = j` | `rw [← e]` | R2 |
| the list of values left for `μ i` | `omega`, with `μ i ≠ i` in the context | R3 |
| one goal per alternative | `rcases hc with h3 \| h3 \| h3` | R4 |
| a general fact at fixed persons | `have b := sym i j`; with the premise, `sym i j e` | R5 |
| the only value left | `omega`, with one fact against each wrong value | R6 |
| name a pair | `refine ⟨a, b, ?_⟩` | R7 |
| a defined `Prop` → its body | `unfold Blocks` | R8 |
| known values, table entries, comparisons | `simp [rank, h₁, h₂]` | R9 |
| "`i` prefers `j` to `k`" | `rank i j < rank i k` (0 = best) | |
| see the state | infoview | |
