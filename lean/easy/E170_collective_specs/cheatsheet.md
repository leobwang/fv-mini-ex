# E170 · Collectives as functions: all-gather after reduce-scatter is all-reduce: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `rw`, `rfl` and functions as values. **New here:**
the way every problem of the interconnects topic models data and collectives:

- `n` nodes share a vector split into `n` equal chunks. Nodes and chunks are both `Fin n`.
- A **state** is `x : Fin n → Fin n → ℝ`: `x i c` is chunk `c` as node `i` holds it.
- A **collective** is a function from states to states, given by its result only (no schedule, no
  time, no faults). Reduction is `+` on `ℝ`, written `∑ j, x j c`.
- `allReduce`, `reduceScatter` and `allGather` are the three specs the later ring, adjoint and
  lower-bound problems refer to. A schedule (who sends which chunk at which step) is correct when its
  final state equals one of these functions.

## How to read an entry

Each entry is one tactic, used on its own or with a definition's name. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- The guide's collectives `allToAll` and `broadcast` play the role of the exercise's three.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n` | the indices `0, …, n-1`; here both the node set and the chunk set |
| `x : Fin n → Fin n → ℝ` | a state: node index first, chunk index second |
| `x i c` | chunk `c` as node `i` holds it |
| `y : Fin n → ℝ` | one value per node: after a reduce-scatter, node `i` holds `y i`, its own chunk `i` |
| `∑ j, x j c` | `x 0 c + x 1 c + … + x (n-1) c`: chunk `c` summed over every node (`Finset.sum` over all of `Fin n`) |
| `allReduce x` | the state after an all-reduce, itself a function `Fin n → Fin n → ℝ` |
| `allReduce x i` | node `i`'s data after the all-reduce, a function `Fin n → ℝ` of the chunk |
| `allGather (reduceScatter x) i c` | chunk `c` at node `i` after a reduce-scatter followed by an all-gather |
| `(_i c : Fin n)` in a definition | the argument `_i` is not used: the result is the same at every node |

---

## Part 1 · `allGather_reduceScatter`

Statement: `allGather (reduceScatter x) = allReduce x`. Both sides are states, so this is an equation
between functions of two arguments. After the reduce-scatter node `c` owns chunk `c` fully summed; the
all-gather copies that value to every node as its chunk `c`, which is what an all-reduce leaves there.
NCCL's ring all-reduce is built exactly this way: n−1 reduce-scatter steps, then n−1 all-gather steps.

**R1 · `funext i c`** changes the **goal and the context**. Two functions are equal when they agree at
every argument (function extensionality). Give one name per argument: two for a state, one for a node's
data. Placeholders: `{n : ℕ} (f g : Fin n → Fin n → ℝ)` and `(u v : Fin n → ℝ)`. `ext i c` does the
same here.

| Before | After |
|---|---|
| `⊢ f = g` | `i c : Fin n ⊢ f i c = g i c` |
| `⊢ u = v` | `c : Fin n ⊢ u c = v c` |

**R2 · `rw [D]`** changes the **goal**: a defined name, applied to **all** its arguments, is replaced by its
body. Lean generates the equation `D args = body` from the definition, and `rw` uses it left to right.
Placeholders: `{n : ℕ} (x : Fin n → Fin n → ℝ) (i c : Fin n)`, with the guide's
`allToAll x i c = x c i`. If the goal is `a = a` afterwards, `rw` closes it by itself.

| Before | After |
|---|---|
| `⊢ P (allToAll x i c)` | `⊢ P (x c i)` |

In the exercise the left side is `allGather (reduceScatter x) i c`. Only `allGather` has all its
arguments there (`reduceScatter x` has no node yet). Unfolding it turns the left side into
`reduceScatter x c`, and that one can then be unfolded too. W1 is the same order on another collective.

**W1 · all-to-all twice gives the state `s` back** (guide W1): R1, then R2 on the outer `allToAll`, then R2
on the inner one. The second rewrite leaves `s i c = s i c`, and `rw` closes it.

```lean-goal
⊢ allToAll (allToAll s) = s
⊢ allToAll (allToAll s) i c = s i c
⊢ allToAll s c i = s i c
```

---

## Part 2 · `allReduce_replicated`

Statement: `allReduce x i = allReduce x i'` for any two nodes `i`, `i'`. Each side is a node's data, a
function of the chunk, so R1 takes one name. Afterwards every node holds the same thing, which is what
lets a data-parallel trainer apply the same gradient on every replica.

**R3 · `rw [D, D]`** changes the **goal**, one copy of `D` per rewrite. `rw [D]` fixes the arguments of the
equation at the first match it finds and then rewrites only the copies with those arguments. The same
name at another node is a different term, so it needs a second rewrite. Placeholders:
`{n : ℕ} (r : Fin n) (x : Fin n → Fin n → ℝ) (i i' c : Fin n) (P : ℝ → ℝ → Prop)`, with the guide's
`broadcast r x _i c = x r c`.

| Before | After the first `rw [broadcast]` | After the second |
|---|---|---|
| `⊢ P (broadcast r x i c) (broadcast r x i' c)` | `⊢ P (x r c) (broadcast r x i' c)` | `⊢ P (x r c) (x r c)` |

**Why `rfl` also proves both theorems** (guide W2). Every definition here is a plain formula, so Lean can
unfold both sides to the same term, and `rfl` checks that in one step. The `rw` chain shows the
intermediate states. It is also the chain that still works in the later problems, where a schedule's
final state is built from many steps and is no longer equal to the spec by unfolding alone.

---

## Traps

- `rw [reduceScatter]` as the first rewrite fails ("Failed to rewrite using equation theorems"):
  in `allGather (reduceScatter x) i c` the name `reduceScatter` is not yet applied to a node. Unfold the
  outer `allGather` first.
- `rw [allGather]` before `funext` fails for the same reason: in `allGather (reduceScatter x) = …` it has
  no node or chunk arguments.
- After `funext i c`, `rw [allGather, allReduce]` leaves `reduceScatter x c = ∑ j, x j c` open. `rw` closes
  a goal only when both sides are written the same; it does not unfold definitions to check. Unfold all
  three names.
- `simp` makes no progress on either theorem, and `grind` fails: neither unfolds a definition you do not
  name. `simp [allGather, reduceScatter, allReduce]` would work.
- `funext i c` on `allReduce x i = allReduce x i'` fails: a node's data takes one argument (the chunk).
  Write `funext c`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| equation of states → one node, one chunk | `funext i c` | R1 |
| equation of node data → one chunk | `funext c` | R1 |
| unfold a collective applied to its arguments | `rw [allGather]` | R2 |
| unfold nested collectives | outer name first: `rw [outer, inner]` | R2, W1 |
| the same name at two nodes | `rw [D, D]` | R3 |
| both sides equal by unfolding | `rfl` | W2 |
| several rewrites in one step | `rw [l₁, l₂, l₃]` | TACTIC_STATES |
| see the state | infoview | |
