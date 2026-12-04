# E168 · FIFO's Belady anomaly: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and `push Not` (E041). **New here:** the topic's cache
simulators. A cache is a `List` of pages, a request sequence is a `List` served head first, a miss
costs 1 and a hit 0. Lean can run such a simulator on fixed inputs and use the result as a proof.

## How to read an entry

Each entry is one tactic or command. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `fifoStep k q x` | the FIFO queue `q` (oldest page first) after request `x`, with room for `k` pages |
| `fifoMisses k q σ` | the number of misses FIFO with `k` frames has on the requests `σ`, starting from queue `q` |
| `[]` | the empty list: here the empty cache (a cold start) |
| `x ∈ q` | page `x` is in the cache: a hit |
| `q ++ [x]` | `q` with `x` appended at the back (the newest end) |
| `q.tail` | `q` without its first element: the oldest page is evicted |
| `beladySeq` | the twelve requests `[1, 2, 3, 4, 1, 2, 5, 1, 2, 3, 4, 5]` |
| `¬∀ (σ : List ℕ), A σ ≤ B σ` | it is not true that `A σ ≤ B σ` for every request list `σ` |
| `∃ σ, B σ < A σ` | some request list `σ` has `B σ < A σ` |

For example, with 3 frames the queue runs `[1]`, `[1,2]`, `[1,2,3]`, then `4` evicts `1`: `[2,3,4]`,
then `1` evicts `2`: `[3,4,1]`, and so on.

---

## Part 1 · `fifo_belady_counts`

Statement: from an empty cache, FIFO misses 9 times on `beladySeq` with 3 frames and 10 times with 4
frames. Both sides are numbers that Lean can compute.

**R1 · `#eval e`** changes nothing: it is a command, not a tactic. Written between declarations, it runs
`e` and prints the value in the infoview. Use it to see what a simulator does before you state or prove
anything. `#eval coldMisses [] [1, 2, 1, 3, 2]` prints `3`.

**R2 · `decide`** changes the **goal list**: it closes a statement about concrete values. It evaluates
the statement, here both conjuncts of an `∧`, and succeeds when the answer is `true`. It needs a
`Decidable` instance for the statement: `=` and `<` on `ℕ`, `∧`, `¬`, `x ∈ l` on a list all have one.
Placeholders: none. `decide` works only on fixed values.

| Before | After |
|---|---|
| `⊢ coldMisses [] [1, 2, 1, 3, 2] = 3 ∧ coldMisses [] [4, 4, 4] = 1` | no goals |

---

## Part 2 · `fifo_not_monotone`

Statement: it is not true that for every request list `σ`, FIFO with 4 frames misses at most as often
as FIFO with 3 frames. To refute a `∀`, exhibit one `σ` where it fails.

**R3 · `push Not`** changes the **goal**: it moves `¬` inward. `¬ ∀ x, …` becomes `∃ x, ¬ …`, and
`¬ (a ≤ b)` becomes `b < a`. Placeholders: `{α : Type} (f g : α → ℕ)`.

| Before | After |
|---|---|
| `⊢ ¬∀ (x : α), f x ≤ g x` | `⊢ ∃ x, g x < f x` |

Then `refine ⟨w, ?_⟩` (TACTIC_STATES, "Structure") fills in the witness `w`, and the goal is
concrete again, so R2 finishes.

### Worked combinations (W1, W2, on objects that are not the exercise's)

**W1.** `¬ ∀ σ : List ℕ, coldMisses [] σ ≤ 2`: R3, the witness `[1, 2, 3]`, then R2.

```lean-goal
⊢ ¬∀ (σ : List ℕ), coldMisses [] σ ≤ 2
⊢ ∃ σ, 2 < coldMisses [] σ
⊢ 2 < coldMisses [] [1, 2, 3]
```

**W2: the contrast.** LRU (least recently used) keeps its pages most recent first,
`lruStep k c x = (x :: c.erase x).take k`, so a hit also moves the page to the front. On the same twelve
requests LRU misses 10 times with 3 frames and 8 times with 4, by R2. LRU never has the anomaly: its
`k`-frame cache is always contained in its `(k+1)`-frame cache (the stack property, hard problem H185).
FIFO's caches are not nested. After the first `5`, 3 frames hold `{1, 2, 5}`, while 4 frames hold
`{2, 3, 4, 5}`: `1` and `2` are missing, and both are requested next.

---

## Traps

- `decide` cannot decide a `∀` or `∃` over all lists: `decide` on the Part 2 statement fails with
  `failed to synthesize Decidable ¬∀ (σ : List ℕ), …`. Reduce it to a concrete statement first (R3 and a
  witness).
- `rfl` fails on an `∧`: it proves only equations. `decide` handles the whole conjunction.
- `omega` and `simp` do not run the simulator: on `fifoMisses 3 [] beladySeq < fifoMisses 4 [] beladySeq`
  omega treats both sides as unknowns and fails, and plain `simp` makes no progress.
- `refine ⟨w, ?_⟩` right after the statement fails: the goal is a `¬`, which is a function to `False`,
  not an `∃`. Run R3 first.
- `native_decide` is not allowed (it trusts compiled code); `decide` checks the computation in the kernel.
- `decide` uses no hypotheses. It succeeds only when the goal itself is concrete.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| see what a simulator returns | `#eval fifoMisses 3 [] beladySeq` | R1 |
| a concrete count, or an `∧` of them | `decide` | R2 |
| `¬ ∀ x, f x ≤ g x` → `∃ x, g x < f x` | `push Not` | R3 |
| prove an `∃` with a witness `w` | `refine ⟨w, ?_⟩` | TACTIC_STATES |
| see the state | infoview | |
