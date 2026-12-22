# E165 · Service received under a schedule: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** the topic's model of one processor.
Time is a slot number `s : ℕ`, slot `s` standing for the interval `[s, s+1)`. A schedule is a function
`ℕ → Option ι`, where `ι` is the type of tasks. Service is a count of slots, written with Mathlib's finite sets
(`Finset`).

## How to read an entry

Each entry is one tactic or command. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`). The step changes only the part inside `P (…)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Option (Fin 3)` | either `none` or `some i` with `i` one of `0, 1, 2` |
| `sched s = some i` | task `i` runs in slot `s` |
| `sched s = none` | the processor is idle in slot `s` |
| `Finset.range t` | the finite set `{0, 1, …, t-1}`: the slots before time `t` |
| `S.filter p`, printed `{s ∈ S \| p s}` | the elements `s` of `S` that satisfy `p` |
| `S.card` | the number of elements of `S` |
| `service sched i t` | the number of slots `s < t` with `sched s = some i` |

The first 12 slots of `demoSched` (`-` is idle):

| slot | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| runs | 0 | 1 | - | 1 | 0 | 1 | - | 1 | 0 | 1 | - | 1 |

---

## Part 1 · `demo_service`

Statement: in the first 12 slots of `demoSched`, task 0 receives 3 units of service, task 1 receives 6
and task 2 receives 0. Every value is fixed, so Lean can count.

**R1 · `#eval e`** changes nothing: it is a command, not a tactic. Written between declarations, it runs
`e` and prints the value in the infoview. `#eval threesBelow 10` prints `4`. To print the first values of
a function on `ℕ`, map it over a list: `#eval (List.range 14).map duty`.

**R2 · `unfold f`** changes the **goal**: it replaces a defined function, applied to its arguments, by its
body. Use it to see what is being counted; R3 does not need it. Placeholders: `(n : ℕ) (P : ℕ → Prop)`, and
`threesBelow n`, defined in the guide as the number of `s < n` with `s % 3 = 0`.

| Before | After |
|---|---|
| `⊢ P (threesBelow n)` | `⊢ P {s ∈ Finset.range n \| s % 3 = 0}.card` |

**R3 · `decide`** changes the **goal list**: it closes a true statement about fixed values. It evaluates
the statement, here both conjuncts of an `∧`, and succeeds when the answer is `true`. It needs a
`Decidable` instance for the statement: `=` on `ℕ` has one, and so has an `∧` of decidable statements.
Placeholders: none. `decide` works only on fixed values.

| Before | After |
|---|---|
| `⊢ threesBelow 10 = 4 ∧ threesBelow 0 = 0` | no goals |

### Worked combination (W1, on objects that are not the exercise's)

**W1.** `duty d : Option Bool` says who is on duty on day `d`, and `daysOff n` counts the days before `n`
with `duty d = none`. Print the function (R1), unfold the count (R2), then R3:

```lean-goal
⊢ daysOff 14 = 4
⊢ {d ∈ Finset.range 14 | duty d = none}.card = 4
```

---

## Traps

- `Finset.range 12` stops at 11. Slot 12 belongs to the next window, so `service sched i t` counts the
  slots in `[0, t)`.
- `rfl` fails on an `∧`: it proves only equations. `decide` handles the whole conjunction.
- `simp [service, demoSched]` does not finish: it leaves the filtered sets uncounted. `omega` treats
  `service demoSched 0 12` as an unknown number and fails.
- `decide` needs a fixed `t`. On `service demoSched 2 t = 0` with a variable `t` it fails with
  `Expected type must not contain free variables`. A statement about every `t` needs a proof, not a count.
- `native_decide` is not allowed (it trusts compiled code); `decide` checks the count in the kernel.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| see who runs in each slot | `#eval (List.range 12).map demoSched` | R1 |
| see a service count | `#eval service demoSched 1 12` | R1 |
| see which slots are counted | `unfold service` | R2 |
| prove a fixed count, or an `∧` of them | `decide` | R3 |
| see the state | infoview | |
