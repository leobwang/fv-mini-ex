# M295 · Huffman is optimal for three symbols: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), including `inductive` types and recursive functions on them.
**New here:** case analysis on the shape of a tree, ruling out shapes by counting leaves, and what a
rearrangement of a list (`List.Perm`) preserves.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- `G` alone is a goal that the step does not touch.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- The guide has its own tree type, arithmetic expressions `Ex`: `num n` is a number, `neg e` is `-e`, and
  `add e f` is `e + f`. `nums : Ex → List ℕ` lists the numbers in an expression from left to right, and
  `ops : Ex → ℕ` counts its operations (`neg` and `add`).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `WTree.leaf w` | the tree that is one leaf of weight `w`; you may type `.leaf w` where a `WTree` is expected |
| `l.node r` | how Lean prints `WTree.node l r`, the tree with subtrees `l` and `r` |
| `(WTree.leaf w).node (r1.node r2)` | a leaf `w` beside a node with subtrees `r1` and `r2` |
| `leaves t` | the list of weights at the leaves of `t`, from left to right |
| `cost t` | the sum of weight × depth over the leaves of `t` |
| `huffman3 a b c` | Huffman's tree: `a` and `b` at depth 2, `c` at depth 1 |
| `l₁ ++ l₂` | the two lists joined |
| `l₁.Perm l₂` | `l₂` is a rearrangement of `l₁`: the same elements, each equally often |
| `x ∈ l` | `x` is an element of the list `l` |
| `l.length`, `l.sum` | the number of elements of `l`, and their sum |
| `case node.leaf.node` | which constructors the case splits chose on the way to this goal |
| `r✝` | a name that Lean made up; you cannot type it. Name the arguments in the `rcases` pattern (R3) |

---

## Part 1 · `huffman3_optimal`

Statement: if `a ≤ b ≤ c` and the leaves of `t` are a rearrangement of `[a, b, c]`, then Huffman's tree costs at
most as much as `t`. The proof goes through the shapes of `t`. A tree with one or two leaves is impossible; in
every other shape the cost can be bounded from the total weight and the weight at depth 1.

The theorem ends in `:=`, so a tactic proof starts with `by`: replace `sorry` with `by`, and write the tactics
indented below it.

### What a rearrangement preserves

**R1 · `have hlen := h.length_eq`** changes the **context**. The lemma is
`List.Perm.length_eq : l₁.Perm l₂ → l₁.length = l₂.length`, and `h.length_eq` applies it to `h`. Placeholders:
`{α : Type} (l₁ l₂ : List α)`.

| Before | After |
|---|---|
| `h : l₁.Perm l₂ ⊢ G` | `h : l₁.Perm l₂, hlen : l₁.length = l₂.length ⊢ G` |

**R2 · `have hsum := h.sum_eq`** changes the **context**. The lemma is
`List.Perm.sum_eq : l₁.Perm l₂ → l₁.sum = l₂.sum`. Placeholders: `(l₁ l₂ : List ℕ)`.

| Before | After |
|---|---|
| `h : l₁.Perm l₂ ⊢ G` | `h : l₁.Perm l₂, hsum : l₁.sum = l₂.sum ⊢ G` |

### Case analysis on the shape

**R3 · `rcases e with …`** changes the **goal list**: one goal per constructor. `|` separates the
constructors, in the order of the `inductive` definition, and `⟨…⟩` names the arguments of one constructor. For `Ex` the pattern is `n | e1 | ⟨e1, e2⟩`. Placeholders: `(Q : Ex → Prop) (e : Ex)`.

| Before | After |
|---|---|
| `e : Ex ⊢ Q e` | `n : ℕ ⊢ Q (Ex.num n)`, `e1 : Ex ⊢ Q e1.neg`, `e1 e2 : Ex ⊢ Q (e1.add e2)` |

Where a name could stand, a second pattern splits that argument too. In
`rcases e with n | (n | e2 | ⟨e2, e3⟩) | ⟨e1, e2⟩` the middle part splits the argument of `neg`, so there are
five goals:

| Before | After |
|---|---|
| `e : Ex ⊢ Q e.neg` | `n : ℕ ⊢ Q (Ex.num n).neg` |
| | `n : ℕ ⊢ Q (Ex.num n).neg.neg` |
| | `e2 : Ex ⊢ Q e2.neg.neg.neg` |
| | `e2 e3 : Ex ⊢ Q (e2.add e3).neg.neg` |
| | `e1 e2 : Ex ⊢ Q (e1.add e2).neg` |

Earlier hypotheses that mention `e` are rewritten in every goal. So make `hlen` and `hsum` (R1, R2) before the
split, once, and each goal has its own version.

**R4 · `simp [f] at h`** changes the **context**: it unfolds `f` and evaluates `++`, `sum`, `length` and `∈`
of explicit lists in `h`. It also cancels equal numbers on the two sides. If `h` becomes `False`, the goal is
**closed**. Placeholders: `(e : Ex) (n : ℕ)`.

| Before | After |
|---|---|
| `h : (nums ((Ex.num n).add e)).length = [n, n, n].length ⊢ G` | `h : (nums e).length = 2 ⊢ G` |
| `h : (nums (Ex.num n)).length = [n, n, n].length ⊢ G` | closed, because `1 = 3` is false |

### The weight at depth 1

**R5 · `have hw := h.mem_iff.mp hx`** changes the **context**. The lemma is
`List.Perm.mem_iff : l₁.Perm l₂ → (x ∈ l₁ ↔ x ∈ l₂)`, and `.mp` is the left-to-right direction of `↔`.
Placeholders: `{α : Type} (l₁ l₂ : List α) (x : α)`. When `l₁` can be computed, prove `x ∈ l₁` on the spot and
write the type of `hw`, so that Lean knows which `x` you mean:
`have hw : x ∈ l₂ := h.mem_iff.mp (by simp [f])`.

| Before | After |
|---|---|
| `h : l₁.Perm l₂, hx : x ∈ l₁ ⊢ G` | `h : l₁.Perm l₂, hx : x ∈ l₁, hw : x ∈ l₂ ⊢ G` |

**R6 · `simp at hw`** changes the **context**: membership in an explicit list becomes a disjunction of
equations, which `omega` can read (R8). Placeholders: `(x m n : ℕ)`.

| Before | After |
|---|---|
| `hw : x ∈ [m, n] ⊢ G` | `hw : x = m ∨ x = n ⊢ G` |

### Evaluating the goal and finishing

**R7 · `simp [f]`** changes the **goal**: it unfolds `f`, then evaluates `++`, `sum` and `length` of explicit
lists. It closes the goal if what remains is trivial. Name every function that should be unfolded:
`simp [f, g]`. Placeholders: `(e : Ex) (x : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (nums ((Ex.num x).add e)).sum` | `⊢ P (x + (nums e).sum)` |

**R8 · `omega`** **closes** a goal made of `+`, `-`, multiplication by numerals, `=`, `≤` and `<` over `ℕ` or
`ℤ`. It uses every such hypothesis in the context and splits their `∨` by itself. Any other term, such as
`l.sum`, counts as one unknown number, and over `ℕ` it is at least 0. Placeholders:
`(l : List ℕ) (x m n : ℕ)`.

| Before | After |
|---|---|
| `h1 : x = m ∨ x = n, h2 : m ≤ n ⊢ x ≤ l.sum + n` | closed |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: a bound from a rearrangement.** `[x, y]` is a rearrangement of `[m, n]` with `m ≤ n`, and the goal is
`m ≤ y`. R2 and R5, then `simp at hsum hw`, give `omega` all it needs:

| Before | After |
|---|---|
| `hmn : m ≤ n, h : [x, y].Perm [m, n] ⊢ m ≤ y` | `hmn : m ≤ n, hsum : x + y = m + n, hw : x = m ∨ x = n ⊢ m ≤ y` |

**W2: a bound by shape.** An expression with two numbers has at least one operation. Take `hlen` (R1), then split
(R3). A single number is impossible, so R4 closes that goal. In the other two shapes the bound holds whatever
the parts are, so they stay unsplit, and `simp [ops]` (R7) closes both goals.

| Before | After `rcases` |
|---|---|
| `hlen : (nums e).length = [m, n].length ⊢ 1 ≤ ops e` | `hlen : (nums (Ex.num k)).length = [m, n].length ⊢ 1 ≤ ops (Ex.num k)` |
| | `⊢ 1 ≤ ops e1.neg` |
| | `⊢ 1 ≤ ops (e1.add e2)` |

---

## Traps

- `omega` does not unfold `leaves`, `cost` or `huffman3`, and `[a, b, c].sum` is an unknown number to it. Run
  `simp [f] at h` (R4) and `simp [f, g]` (R7) first. If its counterexample lists such a term after `where`, check
  whether you still have to evaluate it.
- When the tree has the right shape and `omega` still fails, read the constraints it prints. If they allow
  the weight at depth 1 to be larger than `c`, `hw` (R5, R6) is missing. If `[a, b, c].sum` appears after `where`,
  `hsum` (R2) is not evaluated.
- For a tree with one or two leaves, `hsum` and `hw` are not enough: the inequality is false for most weights.
  Do not evaluate the costs there; show that `hlen` is impossible (R4).
- You do not have to split further than the five shapes. The costs of the smaller subtrees are natural numbers,
  and `omega` knows that these are at least 0.
- `node` has two arguments, so its pattern is `⟨l, r⟩`. In `rcases t with w | l | r` the `|` separates
  constructors, not arguments: `l | r` splits the left subtree again, and names such as `r✝` appear.
- `simp` in the proof of `w ∈ leaves (…)` (R5) needs the function: `by simp [leaves]`. Plain `by simp` fails
  with "`simp` made no progress".
- `No goals to be solved` after `simp [f] at h`: `h` was false, and `simp` has already closed the goal (R4).
  Delete the next line.
- `grind [leaves, cost, huffman3]` fails here, also when it is given the lemmas R1, R2 and R5. Do the case
  split by hand.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| rearrangement → equal lengths / equal sums | `have hlen := h.length_eq` / `have hsum := h.sum_eq` | R1, R2 |
| split by shape | `rcases t with w \| ⟨l, r⟩` | R3 |
| evaluate a hypothesis, or close the goal if it is false | `simp [f] at h` | R4 |
| member of one list → member of its rearrangement | `have hw : x ∈ l₂ := h.mem_iff.mp (by simp [f])` | R5 |
| `x ∈ [m, n]` → `x = m ∨ x = n` | `simp at hw` | R6 |
| evaluate functions on a tree in the goal | `simp [f, g]` | R7 |
| linear arithmetic over `ℕ`, with `∨` in hypotheses | `omega` | R8 |
| see the state | infoview | |
