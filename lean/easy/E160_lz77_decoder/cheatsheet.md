# E160 · Running the LZ77 decoder: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `inductive`, `match` and `Option`.
**New here:** `List.foldlM` in `Option` (a fold that can fail), and the LZ77 decoder. Topic 19 reuses
the decoder's definitions in all its LZ77 problems.

**The model.** The symbols have any type `α`. A token either writes a symbol or repeats old output:

| Token | When it is valid | What it does to the output `out` |
|---|---|---|
| `lit a` | always | appends `a` |
| `copy dist len` | `1 ≤ dist` and `dist ≤ out.length` | `len` times: appends the symbol `dist` places before the current end |

The end moves after every symbol, so a copy with `len > dist` goes on to read what it has just written.
For example `lit 'x'` followed by `copy 1 3` gives `xxxx`. This decoder has no limit on `dist` other than
the output length; real formats also limit it to a window.

## How to read an entry

Each entry is one tactic step. It says what changes (the **goal**) or that it **closes** the goal, lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`.
- Placeholders are written as Lean binders: `{α β : Type}` are any types.
- Some entries use the guide's bank account. `Op` has the operations `put n` and `take n`. `act bal op`
  runs one operation on the balance `bal` and is `none` when there is not enough money. `balance ops`
  folds `act` over the list, from 0.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Tok.lit 'a'`, `.lit 'a'` | the same token. The leading dot lets Lean fill in the type's name |
| `'a'` | one character, of type `Char` |
| `some x`, `none` | the two shapes of an `Option`: a result `x`, or failure |
| `xs ++ ys` | the lists `xs` and `ys` joined |
| `xs.getD i d` | the element of `xs` at index `i`, counted from 0, or `d` if there is none |
| `default` | a fixed element of `α`, supplied by `[Inhabited α]`. A valid copy never uses it |
| `List.foldlM f b l`, `l.foldlM f b` | start from `b`, apply `f` to each element of `l` in turn, stop at the first `none` |
| `do let init ← o; …` | if `o` is `some init`, go on with `init`; if `o` is `none`, the result is `none` |
| `o.bind g` | the same thing as a function call: `g` applied to the value of `o`, or `none` |

---

## Part 1 · `ex_overlap`

Statement: `decode [.lit 'a', .lit 'b', .copy 2 3] = some ['a', 'b', 'a', 'b', 'a']`. The copy is longer
(3) than its distance (2), so its last symbol is one that the copy itself wrote. Work out the output on
paper before you let Lean do it.

### Proving an equation by computing

**R1 · `rfl`** **closes** `a = b` when both sides compute to the same value. Variables are allowed as long
as the computation never has to look at them: in the second row `b : ℕ` is unknown, but `act` only looks
at the operation.

| Before | After |
|---|---|
| `⊢ balance [Op.put 5, Op.take 2] = some 3` | no goals |
| `⊢ act b (Op.put 1) = some (b + 1)` | no goals |

**R2 · `decide`** **closes** a true statement that has a yes/no test (a `Decidable` instance) by evaluating
the test. Here the test is equality on `Option ℕ`. The statement may not contain variables.

| Before | After |
|---|---|
| `⊢ balance [Op.put 5, Op.take 7] = none` | no goals |

### Running a fold by hand (optional here)

You do not need R3–R7 to close the goal. They show each token being processed, and they are what you use
when a length in the token list is a variable, where computing alone gets stuck.

**R3 · `rw [d]`** for a definition `d` changes the **goal**: `d` applied to its arguments becomes its body.
For a definition by cases, the case that matches the argument is used. Placeholders: `(ops : List Op)`,
`(b n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (balance ops)` | `⊢ P (List.foldlM act 0 ops)` |
| `⊢ P (act b (Op.take n))` | `⊢ P (if n ≤ b then some (b - n) else none)` |

**R4 · `rw [List.foldlM_cons, Option.bind_eq_bind]`** changes the **goal**: the first element leaves the
list. The first lemma produces a `do` block; the second writes it with `Option.bind`, the form that R5 and
R6 match. Placeholders: `{α β : Type} (f : β → α → Option β) (b : β) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldlM f b (a :: l))` | `⊢ P ((f b a).bind fun init => List.foldlM f init l)` |

**R5 · `rw [Option.bind_some]`** changes the **goal**: a step that succeeded passes its value on.
Placeholders: `{α β : Type} (a : α) (g : α → Option β)`.

| Before | After |
|---|---|
| `⊢ P ((some a).bind g)` | `⊢ P (g a)` |

**R7 · `rw [if_pos hc]`, `rw [if_neg hc]`** change the **goal**: an `if` becomes one of its branches. `hc`
is a proof of `c` for `if_pos` and of `¬c` for `if_neg`. When `c` is concrete, write
`rw [if_pos (by decide)]`. Placeholders: `{α : Type} (c : Prop) [Decidable c] (x y : α)`.

| Before | After |
|---|---|
| `hc : c ⊢ P (if c then x else y)` | `⊢ P x` |
| `hc : ¬c ⊢ P (if c then x else y)` | `⊢ P y` |

### Worked combination (W1, not the exercise's object)

**W1.** `doubling xs n` runs `n` rounds, and each appends twice the last element. From the second round on
it reads what it wrote itself, as an overlapping copy does. R1 runs all the rounds at once:

```lean-goal
⊢ doubling [3] 3 = [3, 6, 12, 24]
```

---

## Part 2 · `ex_invalid`

Statement: `decode [.lit 'a', .copy 2 1] = (none : Option (List Char))`. When the copy runs, the output
has length 1, so distance 2 points before its start and `step` returns `none`. R1 or R2 closes this goal
too. To see where the `none` comes from, use R3–R5 and `if_neg` (R7) from Part 1, then R6.

**R6 · `rw [Option.bind_none]`** changes the **goal**: after a failed step the rest of the run is skipped.
Placeholders: `{α β : Type} (g : α → Option β)`.

| Before | After |
|---|---|
| `⊢ P (none.bind g)` | `⊢ P none` |

### Worked combination (W2, not the exercise's object)

**W2.** A run on the account that fails at its second operation, so the third never runs. After R3, after
R4, R3, R5 for the first operation, after R4, R3 for the second, and after `if_neg` (R7); R6 finishes:

```lean-goal
⊢ List.foldlM act 0 [Op.put 5, Op.take 7, Op.put 9] = none
⊢ List.foldlM act (0 + 5) [Op.take 7, Op.put 9] = none
⊢ ((if 7 ≤ 0 + 5 then some (0 + 5 - 7) else none).bind fun init => List.foldlM act init [Op.put 9]) = none
⊢ (none.bind fun init => List.foldlM act init [Op.put 9]) = none
```

---

## Traps

- A copy is not "take the last `dist` symbols once". It writes one symbol at a time and the end moves with
  it, so `len` may be larger than `dist`.
- On a wrong output, `rfl` says *is not definitionally equal to the right-hand side*, and `decide` says it
  *proved that the proposition … is false*. The second message is the clearer one: the statement is wrong,
  not the tactic.
- `decide` refuses a goal with variables (*Expected type must not contain free variables*). With
  `(a b : Char)` in place of `'a'` and `'b'`, `rfl` still proves the first theorem and `decide` does not.
- Plain `simp` makes no progress here, because it does not unfold your definitions unless you name them.
- To compute instead of prove, write `#eval decode [.lit 'a', .copy 1 4]` below the definitions and read
  the answer in the infoview.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| both sides compute to the same value | `rfl` | R1 |
| the same, without variables, and a clear message if it is false | `decide` | R2 |
| replace a definition by its body | `rw [d]` | R3 |
| take the first element off a `foldlM` | `rw [List.foldlM_cons, Option.bind_eq_bind]` | R4 |
| go on after a step that gave `some a` | `rw [Option.bind_some]` | R5 |
| stop after a step that gave `none` | `rw [Option.bind_none]` | R6 |
| pick a branch of an `if` | `rw [if_pos (by decide)]` / `rw [if_neg (by decide)]` | R7 |
| see the state | infoview | |
