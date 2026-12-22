# M296 · LZ77 back-references may overlap: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and the decoder from E160, whose definitions are reused
unchanged. **New here:** token lists whose copy length is a variable, so computing alone gets stuck;
induction on that length for an output that grows; `List.replicate` and `List.flatten`.

**The model.** `lit a` appends the symbol `a`. `copy dist len` appends `len` symbols one at a time, each read
`dist` places before the current end; it is valid when `1 ≤ dist ≤ out.length`. The end moves after every
symbol, so with `len > dist` the later reads see what the same copy wrote. This decoder has no limit on `dist`
other than the output length; real formats also limit it to a window.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal. `G` alone is a goal that the step does not touch.
- Placeholders are written as Lean binders: `{α β : Type}` are any types.
- The guide has its own objects. `act bal op` runs one operation (`put n` or `take n`) on the bank balance
  `bal` and is `none` when there is not enough money; `balance ops` folds `act` over the list, from 0.
  `grow xs n` appends the current length of the list, `n` times. `blink xs n` appends the negation of the
  last element, `n` times.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Tok.copy 1 n`, `.copy 1 n` | the same token. The leading dot lets Lean fill in the type's name |
| `List.replicate m x` | the list of `m` copies of `x` |
| `ls.flatten` | the lists in `ls`, joined into one list |
| `xs ++ ys ++ zs` | `(xs ++ ys) ++ zs`: `++` groups to the left |
| `xs.getD i d` | the element of `xs` at index `i`, counted from 0, or `d` if there is none |
| `default` | a fixed element of `α`, supplied by `[Inhabited α]`. A valid copy never uses it |
| `List.foldlM f b l` | start from `b`, apply `f` to each element of `l` in turn, stop at the first `none` |
| `o.bind g`, `o.bind fun init => …` | `g` applied to the value of `o`, or `none` if `o` is `none` |
| `pure x` | in `Option`, the same as `some x` |
| `k.succ` | `k + 1` |
| `n✝`, `a✝` | names that Lean made up; you cannot type them (R7) |

---

## Part 1 · `run_length`

Statement: `decode [.lit a, .copy 1 n] = some (List.replicate (n + 1) a)`. The copy reads one place back, so
every round reads the symbol that the round before wrote: a run of `a`.

The theorem ends in `:=`, so a tactic proof starts with `by`: replace `sorry` with `by`, and write the tactics
indented below it. Your lemma about `copyN` goes above the theorem, outside the `SPEC` regions. It needs the
same binders as the theorem, `{α : Type} [Inhabited α]` included, because `copyN` uses `default`.

### Induction with a growing argument

A recursive call `f (longer list) n` can only be rewritten with a hypothesis about that longer list. So the
statement you prove by induction must cover every list the recursion meets, with a `∀` in front of it.

**R7 · `induction n with`** on a goal `∀ k, …` changes the **goal list and the context**: one goal for `0` and
one for `n + 1`. Because `∀ k` is part of the goal, the hypothesis `ih` holds for every `k` too. Do not
`intro k` before the induction. The table shows Lean's own names, which end in `✝` and cannot be typed;
`induction n with | zero => … | succ n ih => …` names them, and then `ih` is the `a✝` below.
Placeholders: `(Q : ℕ → ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `n : ℕ ⊢ ∀ (k : ℕ), Q n k` | `⊢ ∀ (k : ℕ), Q 0 k`, `a✝ : ∀ (k : ℕ), Q n✝ k ⊢ ∀ (k : ℕ), Q (n✝ + 1) k` |

**R1 · `rw [d]`** for a definition `d` changes the **goal**: `d` applied to its arguments becomes its body.
For a definition by cases, the case that matches the argument is used; for a recursive one this runs one
round. Placeholders: `(ops : List Op)`, `(xs : List ℕ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (balance ops)` | `⊢ P (List.foldlM act 0 ops)` |
| `⊢ P (grow xs (n + 1))` | `⊢ P (grow (xs ++ [xs.length]) n)` |

**R9 · `have h1 : xs.getD i d = c := by simp`** changes the **context**: it adds the value of one read. `simp`
computes the length and finds the position in the list, for `++` and for `List.replicate`. Write the left side
exactly as `rw [copyN]` leaves it, then `rw [h1]` finds it. Placeholders: `{α : Type} (xs : List α) (c d : α)`.

| Before | After |
|---|---|
| `⊢ G` | `h1 : (xs ++ [c]).getD ((xs ++ [c]).length - 1) d = c ⊢ G` |

**R10 · `rw [← List.replicate_succ']`** changes the **goal**. The lemma is
`List.replicate (n + 1) x = List.replicate n x ++ [x]`, and right to left it glues the last symbol on. The
version without `'` puts the extra symbol in front (R14). Placeholders: `{α : Type} (n : ℕ) (x : α)`.

| Before | After |
|---|---|
| `⊢ P (List.replicate n x ++ [x])` | `⊢ P (List.replicate (n + 1) x)` |

**R8 · `rw [ih]`** with `ih : ∀ k, …` changes the **goal**: Lean finds the `k` for which the left side of `ih`
occurs. You may also name it, `rw [ih (k + 1)]`. Placeholders: `{α : Type} (f g : ℕ → α) (k : ℕ)`.

| Before | After |
|---|---|
| `ih : ∀ (k : ℕ), f k = g k ⊢ P (f (k + 1))` | `⊢ P (g (k + 1))` |

**R11 · `have e : m = n := by omega`, then `rw [e]`** changes the **goal**: a length is replaced by an equal
one. `omega` proves equations and inequalities between sums of natural numbers. If the two sides of the goal
become the same, `rw` closes it. Placeholders: `(m n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (m + n + 1)` | `⊢ P (n + (m + 1))` |

### Running the tokens

**R2 · `rw [List.foldlM_cons, Option.bind_eq_bind]`** changes the **goal**: the first element leaves the list.
Placeholders: `{α β : Type} (f : β → α → Option β) (b : β) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldlM f b (a :: l))` | `⊢ P ((f b a).bind fun init => List.foldlM f init l)` |

**R3 · `rw [Option.bind_some]`** changes the **goal**: a step that succeeded passes its value on.
Placeholders: `{α β : Type} (a : α) (g : α → Option β)`.

| Before | After |
|---|---|
| `⊢ P ((some a).bind g)` | `⊢ P (g a)` |

**R4 · `rw [if_pos (by simp)]`** changes the **goal**: an `if` becomes its first branch, when `simp` can prove
the condition. Placeholders: `{α : Type} (l : List ℕ) (m : ℕ) (x y : α)`.

| Before | After |
|---|---|
| `⊢ P (if 1 ≤ (l ++ [m]).length then x else y)` | `⊢ P x` |

**R5 · `rw [List.foldlM_nil]`** changes the **goal**: with no elements left, the result is the current value.
Placeholders: `{α β : Type} (f : β → α → Option β) (b : β)`.

| Before | After |
|---|---|
| `⊢ P (List.foldlM f b [])` | `⊢ P (pure b)` |

**R6 · `exact congrArg some h`** **closes** `some x = some y`, given `h : x = y`. `pure x` on the left is
accepted too. The two sides of `h` need not be written as in the goal: it is enough that they compute to the
same thing, as `[] ++ [c]` and `List.replicate (0 + 1) c` do. Placeholders: `{α : Type} (x y : α)`.

| Before | After |
|---|---|
| `h : x = y ⊢ pure x = some y` | no goals |

### Worked combinations (W1, W2, not the exercise's objects)

**W1.** A run on the account with variables `m`, `n`, where computing alone gets stuck. After R1; after R2, R1,
R3 for the `put`; after R2, R1, R4, R3 for the `take`; after R5; then R6 closes it with
`h : 0 + (m + n) - n = m`:

```lean-goal
⊢ balance [Op.put (m + n), Op.take n] = some m
⊢ List.foldlM act 0 [Op.put (m + n), Op.take n] = some m
⊢ List.foldlM act (0 + (m + n)) [Op.take n] = some m
⊢ List.foldlM act (0 + (m + n) - n) [] = some m
⊢ pure (0 + (m + n) - n) = some m
```

**W2.** `grow [] n = List.range n`, where `List.range k` is `[0, 1, …, k - 1]`. Induction on that statement
fails, because the recursion leaves `[]` at once. The claim that works starts from any `List.range k`:
`∀ k, grow (List.range k) n = List.range (k + n)`. Its successor case, after running one round, after gluing
the last element on, and after R8; R11 finishes:

```lean-goal
⊢ grow (List.range k ++ [k]) n = List.range (k + (n + 1))
⊢ grow (List.range k.succ) n = List.range (k + (n + 1))
⊢ List.range (k.succ + n) = List.range (k + (n + 1))
```

---

## Part 2 · `period_two`

Statement: `decode [.lit a, .lit b, .copy 2 (2 * k)] = some ((List.replicate (k + 1) [a, b]).flatten)`. The copy
reads two places back, so its rounds write `a`, `b`, `a`, `b`, …. The plan is that of Part 1, with R1–R9 again.
What differs is that the induction advances by two rounds at a time, and that the `∀` is over a list.

**R12 · `rw [Nat.mul_succ]`** changes the **goal**: `m * (k + 1)` becomes `m * k + m`. With `2 * k + 2` as its
length, a recursive function can run two rounds (R1, twice). Placeholders: `(k : ℕ)`; here `m` is `3`.

| Before | After |
|---|---|
| `⊢ P (3 * (k + 1))` | `⊢ P (3 * k + 3)` |

**R13 · `have e : … = … := by simp`, then `rw [e]`** changes the **goal**: the same list, grouped differently.
Use it to bring a list into the form that `ih` is about. Placeholders: `{α : Type} (xs : List α) (x y z : α)`.

| Before | After |
|---|---|
| `⊢ P (xs ++ [x] ++ [y] ++ [z])` | `⊢ P (xs ++ [x, y, z])` |

**R14 · `rw [List.replicate_succ (n := k)]`, then `rw [List.flatten_cons]`** changes the **goal**: the first of
the `k + 1` blocks comes out in front. `(n := k)` picks the `replicate` to rewrite when the goal has several.
Placeholders: `{α : Type} (k : ℕ) (l : List α)`.

| Before | After `List.replicate_succ` | After `List.flatten_cons` |
|---|---|---|
| `⊢ P (List.replicate (k + 1) l).flatten` | `⊢ P (l :: List.replicate k l).flatten` | `⊢ P (l ++ (List.replicate k l).flatten)` |

**R15 · `rw [List.append_assoc]`** changes the **goal**: `++` is regrouped to the right. Placeholders:
`{α : Type} (xs ys zs : List α)`.

| Before | After |
|---|---|
| `⊢ P (xs ++ ys ++ zs)` | `⊢ P (xs ++ (ys ++ zs))` |

### Worked combination (W3, not the exercise's object)

**W3.** `blink` negates the last element, so two rounds append `false, true`. The claim is
`∀ xs, blink (xs ++ [true]) (2 * k) = xs ++ [true] ++ (List.replicate k [false, true]).flatten`. In the
successor case, with a fact for each of the two reads (R9), after R12, after two rounds, and after R8:

```lean-goal
⊢ blink (xs ++ [true]) (2 * k + 2) = xs ++ [true] ++ (List.replicate (k + 1) [false, true]).flatten
⊢ blink (xs ++ [true] ++ [false] ++ [true]) (2 * k) = xs ++ [true] ++ (List.replicate (k + 1) [false, true]).flatten
⊢ xs ++ [true] ++ [false] ++ [true] ++ (List.replicate k [false, true]).flatten = xs ++ [true] ++ (List.replicate (k + 1) [false, true]).flatten
```

---

## Traps

- A copy is not "take the last `dist` symbols once". The end moves with every symbol, so the second read of a
  copy already sees what the first one wrote.
- If the lemma is about one fixed output, `rw [ih]` in the successor case says *Did not find an occurrence of
  the pattern*: the goal has the longer output, and `ih` does not cover it. Generalize the statement (R7).
- `rw [copyN]` on a length such as `2 * (k + 1)` says *Failed to rewrite using equation theorems for `copyN`*.
  The length must have the form `… + 1` or `… + 2` first (R12).
- `if_pos (by decide)`, which worked in E160, says here *Expected type must not contain free variables*: the
  output contains the variable `a`. Use `by simp` (R4).
- With several `replicate`s in the goal, a bare `rw [List.replicate_succ]` rewrites the first one it finds,
  which can be the wrong one (R14).
- `exact congrArg some h` fails with a *type mismatch* while the lengths differ as sums, for example `n + 1`
  against `0 + 1 + n` with a variable `n`. Make them equal first (R11).
- `rw [h]` needs the left side of `h` literally. When the two sides are only equal by computing, use `exact` (R6).
- Plain `simp`, `grind` and `aesop` do not prove either theorem, even with `decode`, `step` and `copyN` named:
  none of them invents the general statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a definition, or run one round | `rw [d]` | R1 |
| take the first token off a `foldlM` | `rw [List.foldlM_cons, Option.bind_eq_bind]` | R2 |
| go on after a step that gave `some a` | `rw [Option.bind_some]` | R3 |
| take the valid branch of an `if` | `rw [if_pos (by simp)]` | R4 |
| no tokens left | `rw [List.foldlM_nil]` | R5 |
| close `some x = some y` from `h : x = y` | `exact congrArg some h` | R6 |
| induction when an argument grows | state it with `∀`, then `induction n with` | R7 |
| use `ih` at the longer argument | `rw [ih]` | R8 |
| the value of one read | `have h1 : xs.getD i d = c := by simp` | R9 |
| `replicate n x ++ [x]` → `replicate (n + 1) x` | `rw [← List.replicate_succ']` | R10 |
| equal lengths, written differently | `have e : m = n := by omega`, `rw [e]` | R11 |
| `m * (k + 1)` → `m * k + m` | `rw [Nat.mul_succ]` | R12 |
| regroup a list | `have e : … = … := by simp`, `rw [e]` | R13 |
| take the first block out | `rw [List.replicate_succ (n := k), List.flatten_cons]` | R14 |
| `(xs ++ ys) ++ zs` → `xs ++ (ys ++ zs)` | `rw [List.append_assoc]` | R15 |
| see the state | infoview | |
