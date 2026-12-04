# M323 · Design the 4-node ring all-reduce schedule: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `def`, `if … then … else`, `simp`. The generic tactics
`fin_cases` and `ring` from [`TACTIC_STATES.md`](../../../TACTIC_STATES.md) (first used in E072 and E034).
The (node, chunk) table of the topic warm-up E170. **New here:** a schedule as a definition you design,
`Fin.ofNat`, `#eval` as a design test, `simp +decide`, and ring all-reduce itself:

Ring all-reduce (as in NCCL) runs on n nodes, here n = 4. Every node starts with its own vector of n
chunks, and at the end every node must hold the sum of all nodes' vectors. It runs in two phases of
n − 1 synchronous steps each. In every step, every node sends one chunk to its successor on the ring.

- **Reduce-scatter** (`rsStep`): the receiver adds the incoming chunk to its own copy. After n − 1 steps
  each node owns one chunk that is fully summed, a different chunk at each node.
- **All-gather** (`agStep`): the receiver overwrites its copy with the incoming chunk. After n − 1 steps
  every node has every summed chunk.

Each node sends 2(n − 1) chunks of size M/n for a vector of size M. Who sends which chunk when is the
schedule, and that is what you design.

## How to read an entry

Each entry is one tactic, one command or one lemma. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[AddCommMonoid β]`
  is a requirement on `β` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 4` | the labels `0, 1, 2, 3`, used both for nodes and for chunks. `+` and `-` wrap around mod 4 |
| `pred j = j + 3` | the node before `j` on the ring 0 → 1 → 2 → 3 → 0 (that is `j - 1` mod 4). It sends to `j` |
| `x j c` | chunk `c` of node `j`'s vector; `x : Fin 4 → Fin 4 → ℤ` is the whole (node, chunk) table |
| `rsSched s i`, `agSched s i` | the chunk node `i` sends to its successor at step `s` of reduce-scatter, of all-gather |
| `rsStep s b`, `agStep s b` | the table `b` after step `s`: only the chunk that arrived at each node changes |
| `f ∘ g` | composition: `(f ∘ g) x = f (g x)`, so `final` runs `rsStep 0` first and `agStep 2` last |
| `∑ j, x j c` | `x 0 c + x 1 c + x 2 c + x 3 c`: chunk `c` summed over all nodes |
| `Fin.ofNat 4 s` | the natural number `s` as a label in `Fin 4`, that is `s % 4` (R1) |
| `↑1` | what `simp` turns `Fin.ofNat 4 1` into: the numeral `1` cast into `Fin 4` |
| `(fun i => i) ⟨2, ⋯⟩` | the label `2`, printed this way after `fin_cases` |
| `case «1».«2»` | the goal for node `1`, chunk `2` |

---

## Part 1 · `rsSched` (definition body)

You write a function `ℕ → Fin 4 → Fin 4`: the step number and the sending node give the chunk sent.
Follow one chunk around the ring. In reduce-scatter it must visit every node once and pick up one addend
per hop, and a node can only pass on a partial sum that it holds. So a node forwards at step s + 1 the
chunk it added to at step s.

**R1 · `Fin.ofNat 4 s`** turns a step number `s : ℕ` into a label in `Fin 4`, namely `s % 4`. You need it
because there is no automatic conversion from `ℕ` to `Fin 4`. With a numeral, `simp` evaluates it, which
changes the **goal**, except on `1`: `Fin.ofNat 4 1` becomes `↑1`, the natural number `1` cast into
`Fin 4`, which `+decide` still evaluates (R6). Placeholders: `(P : Fin 4 → Prop)`.

| Before | After `simp` |
|---|---|
| `⊢ P (Fin.ofNat 4 6)` | `⊢ P 2` |
| `⊢ P (Fin.ofNat 4 1)` | `⊢ P ↑1` |

**R2 · `Fin 4` arithmetic** wraps around mod 4. With numerals, `simp` evaluates it, which changes the
**goal**. So `j + 3` and `j - 1` are the same node.
Placeholders: `(P : Fin 4 → Prop)`.

| Before | After `simp` |
|---|---|
| `⊢ P (1 - 2)` | `⊢ P 3` |

**R3 · `#eval e`** changes no goal: Lean prints the value of `e`. `List.finRange 4` is the list
`[0, 1, 2, 3]` in `Fin 4`, and a nested `map` over it prints a 4 × 4 table. The guide prints the addition
table of `Fin 4`:

```
[[0, 1, 2, 3], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 1, 2]]
```

To test a schedule, `#eval` the table of `final` on the input `x j c = 10 ^ j`, written
`final (fun j _ => 10 ^ (j : ℕ)) i c`. Digit `j` of an entry, counted from the right, says how many times
node `j`'s data reached it. A correct all-reduce prints `1111` in all 16 entries. `1100` means nodes 0 and
1 are missing, and a `2` means some data was added twice.

---

## Part 2 · `agSched` (definition body)

The same kind of function. All-gather starts where reduce-scatter ended: at step 0 every node sends the
chunk it completed, which is the chunk it received at reduce-scatter step 2, `rsSched 2 (pred i)`. After
that it forwards what it has just received. Compute `rsSched 2 (pred i)` for your `rsSched` with R2,
using `pred i = i + 3`. The entries are R1, R2 and R3 again.

---

## Part 3 · `final_eq_sum`

Statement: `final x i c = ∑ j, x j c` for every input table `x`, node `i` and chunk `c`. After all 6 steps,
every node holds every chunk summed over all nodes. With `i` and `c` fixed, everything in the goal is a
concrete expression except the 16 unknowns `x j c`. So split into the 16 cases, evaluate, and compare
sums.

**R4 · `fin_cases i <;> fin_cases c`** changes the **goal list and the context**: `i` and `c` leave the
context, and there is one goal for each of the 4 × 4 pairs. Placeholders: `(P : Fin 4 → Fin 4 → Prop)`.

| Before | After |
|---|---|
| `i c : Fin 4 ⊢ P i c` | `⊢ P ((fun i => i) ⟨0, ⋯⟩) ((fun i => i) ⟨0, ⋯⟩)`, `⊢ P ((fun i => i) ⟨0, ⋯⟩) ((fun i => i) ⟨1, ⋯⟩)`, …, `⊢ P ((fun i => i) ⟨3, ⋯⟩) ((fun i => i) ⟨3, ⋯⟩)` (16 goals) |

**R5 · `Function.comp_apply`** changes the **goal**: `(f ∘ g) x a = f (g x) a`. `simp [final]` unfolds the
name `final` and then applies this lemma by itself, so you never write it. Placeholders:
`{α β : Type} (f g : (α → β) → α → β) (x : α → β) (a : α)`; here `α` is a chunk label and `β` is `ℤ`.

| Before | After `simp only [Function.comp_apply]` |
|---|---|
| `⊢ P ((f ∘ g) x a)` | `⊢ P (f (g x) a)` |

**R6 · `simp +decide`** changes the **goal**. `+decide` lets `simp` settle any `if` guard that contains no
variables by evaluating it. After `fin_cases` every guard in the goal is like that, for example
`2 = rsSched 1 (pred 3)`. `+decide` evaluates your schedule functions too, so they need not be in the
`simp` list. Plain `simp` can stop at a guard it does not evaluate: in the example, the first `simp` turns
`Fin.ofNat 4 1` into `↑1` and then gets stuck. Placeholders: `{α : Type} (a b : α)`.

| Before | After `simp` | After `simp +decide` |
|---|---|---|
| `⊢ P (if 0 = 2 - Fin.ofNat 4 1 then a else b)` | `⊢ P (if 0 = 2 - ↑1 then a else b)` | `⊢ P b` |

**R7 · `Fin.sum_univ_four`** changes the **goal**: a sum over `Fin 4` becomes four terms. Placeholders:
`{β : Type} [AddCommMonoid β] (f : Fin 4 → β)`. `[AddCommMonoid β]` means `β` has a `0` and a
commutative, associative `+`; `ℤ` qualifies.

| Before | After `rw [Fin.sum_univ_four]` |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1 + f 2 + f 3)` |

After R4 and one `simp +decide` with `final`, the two step names, `pred` and R7, each of the 16 goals
is the four values `x j c` of one chunk on both sides, grouped differently. `ring` closes that
(TACTIC_STATES, "Closing"). If `ring` fails with all five names in the `simp` list, the schedule is
wrong: go back to the `#eval` table (R3). (With a name missing, `ring` fails too, so check the list first.)

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: a 3-node ring reduce.** At step `s`, node `s` passes its partial sum to node `s + 1`, so after
steps 0 and 1 node 2 holds the total. The `#eval` on the input `x k = 10 ^ k` prints `[1, 11, 111]`,
and the entry for node 2 is `111`. The proof is one `simp +decide` with the run, the step and
`Fin.sum_univ_three` (R5, R6 and the `Fin 3` twin of R7), then `ring`:

```lean-goal
⊢ toyRun x 2 = ∑ j, x j
⊢ x 2 + (x 1 + x 0) = x 0 + x 1 + x 2
```

**W2: a 3-node ring broadcast, checked at every node.** `fin_cases j` (R4) gives one goal per node,
and `simp +decide` (R6) closes each:

| Before | After `fin_cases j` |
|---|---|
| `⊢ bcast x j = x 0` | `⊢ bcast x ((fun i => i) ⟨0, ⋯⟩) = x 0`, `⊢ bcast x ((fun i => i) ⟨1, ⋯⟩) = x 0`, `⊢ bcast x ((fun i => i) ⟨2, ⋯⟩) = x 0` |

---

## Traps

- `j + s` with `s : ℕ` and `j : Fin 4` is a type error ("has type ℕ but is expected to have type Fin 4"):
  there is no coercion from `ℕ` to `Fin 4`. Write `Fin.ofNat 4 s` (R1).
- Plain `simp [final, rsStep, agStep, pred, Fin.sum_univ_four]` keeps guards such as `0 = rsSched 2 0`.
  With the schedule names added it keeps guards such as `0 = 2 - ↑1`. Either way the goal stays a tower
  of nested `if`s, and `ring` on it runs out of time ("maximum number of heartbeats") instead of failing
  fast. Use `simp +decide` (R6).
- `pred j` is `j + 3`, not `j - 1`. They are the same node (R2), but write the step definitions as given:
  they are frozen.
- A schedule that type-checks is not yet correct. `ring` failing on some of the 16 goals means the design
  is wrong, not the proof. Find the bad entries with the `#eval` table (R3).
- `t1 ; t2` runs `t2` on the first goal only. After `fin_cases`, use `<;>` or `all_goals`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| step number `s : ℕ` as a label | `Fin.ofNat 4 s` | R1 |
| wrap-around arithmetic on labels | `+`, `-` on `Fin 4` (`j + 3` is `j - 1`) | R2 |
| test a design | `#eval (List.finRange 4).map fun i => (List.finRange 4).map fun c => …` | R3 |
| one goal per node and chunk | `fin_cases i <;> fin_cases c` | R4 |
| unfold a run of steps | `simp [run, step₁, step₂]` (uses `Function.comp_apply`) | R5 |
| decide closed `if` guards | `simp +decide [names]` | R6 |
| sum over `Fin 4` → 4 terms | `Fin.sum_univ_four` (in the `simp` list) | R7 |
| equal sums in another order | `ring` | TACTIC_STATES |
| see the state | infoview | |
