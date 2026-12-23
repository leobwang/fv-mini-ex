# E193 · Simulation as a pure function: restoring a snapshot and replaying: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `List`, `++` and `rw`.
**New here:** a simulation written as a fold over its inputs, and two core library lemmas about lists,
`List.foldl_append` and `List.take_append_drop`.

**The model.** Time is discrete: one *frame* is one call of `step`.

| Name | Meaning |
|---|---|
| `S` | the type of states: everything the simulation remembers between frames |
| `I` | the type of inputs: everything that reaches the simulation from outside in one frame |
| `step s i` | the state after one frame that starts in state `s` with input `i` |
| `run step s xs` | the state after one frame per element of `xs`, in order, starting in `s` |
| `run step s (xs.take k)` | the *snapshot*: the state after the first `k` inputs |

**Why it matters.** `step` is a function, so the same state and the same input always give the same next
state: the simulation is *deterministic*. Two machines that start in the same state and apply the same
inputs therefore stay in the same state, and only the inputs need to be sent. This is *lockstep*
networking. The second theorem is what lets a program save one snapshot, go back to it later and replay the
recorded inputs. A real engine fits this model only if everything `step` reads is part of `S` or `I`,
including the clock and the state of the random number generator.

## How to read an entry

Each entry is one tactic step. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a
  larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `List.foldl f b xs` | `xs.foldl f b`: start with `b` and apply `f` once per element, from the left. For `[x, y]` it is `f (f b x) y` |
| `xs ++ ys` | the elements of `xs`, then those of `ys` |
| `List.take k xs` | `xs.take k`: the first `k` elements (all of `xs` if it has fewer) |
| `List.drop k xs` | `xs.drop k`: `xs` without its first `k` elements (`[]` if it has at most `k`) |
| `run step (run step s xs) ys` | a run whose start state is the end state of another run |

---

## Part 1 · `run_append`

Statement: `run step s (xs ++ ys) = run step (run step s xs) ys`. Running all the inputs of `xs ++ ys` ends
in the same state as running `xs` and then running `ys` from there. Unfold `run` (R1), then use the library
lemma about folds (R2).

**R1 · `unfold balance`** changes the **goal**: every use of a defined name becomes its body. The guide's
example is `balance b xs := xs.foldl (fun a x => a + x) b`, the balance of an account that starts at `b`,
after the payments `xs`. Placeholders: `(b c : Int) (xs ys : List Int) (P : Int → Int → Prop)`.

| Before | After |
|---|---|
| `⊢ P (balance b xs) (balance c ys)` | `⊢ P (List.foldl (fun a x => a + x) b xs) (List.foldl (fun a x => a + x) c ys)` |

**R2 · `rw [List.foldl_append]`** changes the **goal**: a fold over `xs ++ ys` becomes a fold over `ys` that
starts from the result of the fold over `xs`. The lemma is
`List.foldl f b (l ++ l') = List.foldl f (List.foldl f b l) l'`. Placeholders:
`{α β : Type} (f : β → α → β) (b : β) (xs ys : List α) (P : β → Prop)`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f b (xs ++ ys))` | `⊢ P (List.foldl f (List.foldl f b xs) ys)` |

### Worked combination (W1, on an object that is not the exercise's)

**W1.** One more payment `x` adds `x` to the balance. R1, then R2. What remains is a fold over the
one-element list `[x]`, which computes to one addition, so `rfl` closes it:

```lean-goal
⊢ balance b (xs ++ [x]) = balance b xs + x
⊢ List.foldl (fun a x => a + x) b (xs ++ [x]) = List.foldl (fun a x => a + x) b xs + x
⊢ List.foldl (fun a x => a + x) (List.foldl (fun a x => a + x) b xs) [x] = List.foldl (fun a x => a + x) b xs + x
```

---

## Part 2 · `restore_and_replay`

Statement: `run step (run step s (xs.take k)) (xs.drop k) = run step s xs`. Start from the snapshot after `k`
frames and replay the remaining inputs: the result is the state of the full run. The left side has the form
of the right side of `run_append`, so use that theorem backwards (R3), then rejoin the list (R4).

**R3 · `rw [← e]`** with a general equation `e` changes the **goal**: a copy of the right side of `e` becomes
the left side. Lean finds the values of the variables of `e` by matching, so you need not give them.
Placeholders: `(g : Nat → Nat) (e : ∀ a b, g (a + b) = g a * g b) (m n : Nat) (P : Nat → Prop)`. In the
exercise `e` is the theorem of Part 1.

| Before | After |
|---|---|
| `⊢ P (g m * g n)` | `⊢ P (g (m + n))` |

**R4 · `rw [List.take_append_drop]`** changes the **goal**: the first `k` elements followed by the others are
the whole list. The lemma is `List.take i l ++ List.drop i l = l`, and it has no condition on `i`.
Placeholders: `{α : Type} (k : Nat) (xs : List α) (P : List α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (List.take k xs ++ List.drop k xs)` | `⊢ P xs` |

### Worked combination (W2, on an object that is not the exercise's)

**W2.** The lengths of the two pieces add up. `List.length_append` says
`(as ++ bs).length = as.length + bs.length`. Use it backwards (R3), then R4. `rw` tries `rfl` at the end, and
that closes the last goal `xs.length = xs.length`:

```lean-goal
⊢ (List.take k xs).length + (List.drop k xs).length = xs.length
⊢ (List.take k xs ++ List.drop k xs).length = xs.length
```

---

## Traps

- `rw [List.foldl_append]` before unfolding fails with *Did not find an occurrence of the pattern*: `rw` does
  not look inside `run`.
- `rw [run]` unfolds only the first run it finds (and any copies equal to it). `unfold run` unfolds them all.
- `rw [run_append]` without `←` fails in Part 2: the goal contains no run over a `++`.
- `rfl` does not prove Part 1. A fold computes only when the list is written out, and `xs` is a variable.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| replace a defined name by its body, everywhere | `unfold f` | R1 |
| fold over `xs ++ ys` → two folds | `rw [List.foldl_append]` | R2 |
| use a proved equation from right to left | `rw [← e]` | R3 |
| `xs.take k ++ xs.drop k` → `xs` | `rw [List.take_append_drop]` | R4 |
| see the state | infoview | |
