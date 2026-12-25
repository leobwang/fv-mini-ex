# E158 · Blocking pairs in a 2×2 marriage market: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** the vocabulary of matching markets, as the
later matching problems use it.

- A **rank table** is a function `Fin k → Fin k → ℕ`: row = the person who ranks, column = the person
  ranked, entry = the place on the list, 0 = best. So *smaller is better*: "`m` prefers `w` to `w'`" is
  `mrank m w < mrank m w'`.
- A **matching** is a one-to-one function `μ : Fin k → Fin k`, man → his wife. The definitions below do not test
  "one-to-one": `![0, 0]`, both men married to woman 0, also satisfies `Stable`, but it is no matching.
- A **blocking pair** is a man and a woman, not married to each other, who both prefer each other to
  their partners in `μ`. They would leave together, so `μ` would not last.
- A matching is **stable** when it has no blocking pair.

## How to read an entry

Each entry is one tactic or command. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- The guide's own definitions play the role of the exercise's: `value i x` is what item `x` is worth to
  person `i`, `Envies a i j` says that person `i` would rather have `j`'s item under the allocation `a`,
  and `EnvyFree a` that no one envies anyone.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 2` | the indices `0, 1`; here the men, and also the women |
| `![a, b]` | the function on `Fin 2` with `0 ↦ a` and `1 ↦ b` |
| `![a, b] 1` | its value at `1`, which is `b` |
| `![![a, b], ![c, d]]` | a table with rows `a b` and `c d`; applied to a row, then a column |
| `mrank m w` | the place of woman `w` on man `m`'s list, 0 = best |
| `wrank w m` | the place of man `m` on woman `w`'s list, 0 = best (the woman comes first) |
| `Blocks ![0, 1] 1 0` | man 1 and woman 0 block the matching `0 ↦ 0, 1 ↦ 1` |
| `Stable ![1, 0]` | no pair blocks the matching `0 ↦ 1, 1 ↦ 0` |
| `∀ (m' : Fin 2), μ m' = w → …` | for the husband `m'` of `w` (whoever `μ` sends to `w`) |

---

## Part 1 · `identity_blocked`

Statement: under the matching `![0, 1]`, man 1 and woman 0 form a blocking pair. Man 1 is married to
woman 1, his second choice, and woman 0 to man 0, her second choice.

**R1 · `#eval e`** changes nothing: it is a command, not a tactic. Written between declarations, it
prints the value of `e` in the infoview. Use it to look up a table entry. `#eval value 0 1` prints `2`,
the entry in row 0, column 1 of the guide's table.

**R2 · `unfold D`** changes the **goal**: the defined name `D` is replaced by its body, with the
arguments filled in. Placeholders: `(a : Fin 3 → Fin 3) (i j : Fin 3)`, with the guide's `Envies`.

| Before | After |
|---|---|
| `⊢ Envies a i j` | `⊢ value i (a i) < value i (a j)` |

**R4 · `decide`** changes the **goal list**: it closes a true statement about concrete values by
evaluating it. To do that, Lean needs an evaluation procedure, an instance of the type class `Decidable`.
It has one for `=` and `<` on `ℕ`, for `∧`, `¬` and `→` between decidable statements, and for `∀` over a
finite type such as `Fin 3`, where it tries every value. It has none for a `Prop` you defined yourself,
which is why R2 comes first. Placeholders: none, since `decide` works only on fixed values.

| Before | After |
|---|---|
| `⊢ value 0 0 = 5 ∧ ∀ (i : Fin 3), i ≠ 2 → value i 2 < value i 1` | no goals |

**W1 · one envious pair** (guide W1). R2 fills in the concrete allocation, then R4 looks the entries up:

```lean-goal
⊢ Envies ![1, 0, 2] 0 1
⊢ value 0 (![1, 0, 2] 0) < value 0 (![1, 0, 2] 1)
```

---

## Part 2 · `swap_stable`

Statement: no pair `(m, w)` blocks the matching `![1, 0]`. Woman 0 and man 1 are each other's first
choice and are married, so neither will leave, and the other two are married to each other.

**R3 · `unfold D E`** changes the **goal**: `D` is replaced by its body, then the `E` inside that body by
its own. The names are taken left to right, so write the outer one first. Placeholders:
`(a : Fin 3 → Fin 3)`, with the guide's `EnvyFree` and `Envies`.

| Before | After `unfold EnvyFree` | After `unfold Envies` |
|---|---|---|
| `⊢ EnvyFree a` | `⊢ ∀ (i j : Fin 3), ¬Envies a i j` | `⊢ ∀ (i j : Fin 3), ¬value i (a i) < value i (a j)` |

Then R4 closes the goal: a `∀` over two indices in `Fin 2` is four cases, and `decide` checks them all.

**W2 · no envious pair** (guide W2). R3 in one step, then R4 on nine pairs:

```lean-goal
⊢ EnvyFree ![0, 1, 2]
⊢ ∀ (i j : Fin 3), ¬value i (![0, 1, 2] i) < value i (![0, 1, 2] j)
```

---

## Traps

- `decide` as the first step fails with `failed to synthesize Decidable (Blocks ![0, 1] 1 0)`. This does not
  say the statement is false, only that Lean has no evaluation procedure for the name. Unfold it first (R2).
  When a statement really is false, the message is `decide proved that the proposition … is false`.
- `unfold Stable` alone is not enough: `decide` then fails on `∀ (m w : Fin 2), ¬Blocks ![1, 0] m w`, because
  `Blocks` is still a name. Unfold both (R3).
- `unfold Blocks` on `Stable ![1, 0]`, and also `unfold Blocks Stable`, fail with `failed to unfold Blocks`:
  the name appears only after `Stable` has been replaced.
- `mrank` and `wrank` need no unfolding: `decide` computes them. `simp` does need them by name. After
  `unfold Blocks`, plain `simp` stops at `mrank 1 0 < mrank 1 1 ∧ wrank 0 1 < wrank 0 0`.
- Mind the argument order: `mrank` takes the man first, `wrank` the woman first. Both are indexed by `Fin 2`,
  so Lean does not notice a swap.
- `![0, 1]` is a matching in `Blocks ![0, 1] 1 0` and a row of ranks inside `mrank`. Only the position tells.
- Stable does not mean that everyone gets their first choice: under `![1, 0]`, man 0 has his second.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| look up a table entry | `#eval mrank 1 0` | R1 |
| a defined `Prop` → its body | `unfold Blocks` | R2 |
| nested definitions → their bodies | outer name first: `unfold Stable Blocks` | R3 |
| a true statement about fixed values | `decide` | R4 |
| "`m` prefers `w` to `w'`" | `mrank m w < mrank m w'` (0 = best) | |
| see the state | infoview | |
