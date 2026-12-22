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
  `size : Ex → ℕ` counts its constructors.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `WTree.leaf w` | the tree that is one leaf of weight `w`; you may type `.leaf w` where a `WTree` is expected |
| `l.node r` | how Lean prints `WTree.node l r`, the tree with subtrees `l` and `r` |
| `(WTree.leaf w).node (s.node u)` | a leaf `w` beside a node with subtrees `s` and `u` |
| `leaves t` | the list of weights at the leaves of `t`, from left to right |
| `cost t` | the sum of weight × depth over the leaves of `t` |
| `l₁ ++ l₂` | the two lists joined |
| `l₁.Perm l₂` | `l₂` is a rearrangement of `l₁`: the same elements, each equally often |
| `x ∈ l` | `x` is an element of the list `l` |
| `l.length`, `l.sum` | the number of elements of `l`, and their sum |
| `case node.leaf.node.leaf.leaf` | which constructors the case splits chose on the way to this goal |
| `e✝` | a name that Lean made up; you cannot type it (R5) |

---

## Part 1 · `huffman3_attains`

Statement: the tree that Huffman's algorithm builds has the leaves `[a, b, c]` and costs
`2 * a + 2 * b + c`. The tree is explicit, so both halves are computations. Split the `∧` with `constructor`
(TACTIC_STATES, "Structure").

The theorem ends in `:=`, so a tactic proof starts with `by`: replace `sorry` with `by`, and write the tactics
indented below it.

**R1 · `simp only [f]`** for a recursive function `f` changes the **goal**: `f` applied to a constructor
becomes the right side of the matching equation in `f`'s definition. Placeholders: `(e f : Ex)
(P : List ℕ → Prop)`; the function is `nums`.

| Before | After |
|---|---|
| `⊢ P (nums (e.add f))` | `⊢ P (nums e ++ nums f)` |

**R2 · `simp [f]`** changes the **goal**: it unfolds `f` as in R1, then also evaluates `++`, `sum` and `length`
of explicit lists. It closes the goal if what remains is trivial. Name every function that should be unfolded:
`simp [f, g]`. Placeholders: `(x y : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (nums ((Ex.num x).add (Ex.num y))).sum` | `⊢ P (x + y)` |

**R3 · `omega`** **closes** a goal made of `+`, `-`, multiplication by numerals, `=`, `≤` and `<` over `ℕ` or
`ℤ`. It uses every such hypothesis in the context and splits their `∨` by itself. Any other term, such as
`l.length`, counts as one unknown number. Placeholders: `(l : List ℕ) (x m n : ℕ)`.

| Before | After |
|---|---|
| `h1 : x = m ∨ x = n, h2 : m ≤ n, h3 : l.length + x = 7 ⊢ 7 ≤ l.length + n` | closed |

---

## Part 2 · `huffman3_optimal`

Statement: if `a ≤ b ≤ c` and the leaves of `t` are a rearrangement of `[a, b, c]`, then
`2 * a + 2 * b + c ≤ cost t`. The proof goes through the shapes of `t`. Most shapes have the wrong number of
leaves; the bound is computed in the few that remain.

### A fact about every tree

**R4 · `intro e`** changes the **goal and the context**: it names the variable of a `∀`. Placeholders:
`(Q : Ex → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (e : Ex), Q e` | `e : Ex ⊢ Q e` |

**R5 · `induction e`** changes the **goal list**: one goal per constructor. In each, the context gains one
induction hypothesis per subtree, saying that `Q` holds for it. Placeholders: `(Q : Ex → Prop) (e : Ex)`.

| Before | After |
|---|---|
| `e : Ex ⊢ Q e` | `n✝ : ℕ ⊢ Q (Ex.num n✝)` (case `num`) |
| | `e✝ : Ex, e_ih✝ : Q e✝ ⊢ Q e✝.neg` (case `neg`) |
| | `e✝ f✝ : Ex, e_ih✝ : Q e✝, f_ih✝ : Q f✝ ⊢ Q (e✝.add f✝)` (case `add`) |

To choose the names yourself, write one branch per constructor, with its arguments first and then the
induction hypotheses:

```lean
induction e with
| num n => …
| neg e ih => …
| add e f ihe ihf => …
```

**R6 · `rw [List.length_append]`** changes the **goal**. The lemma is
`(l₁ ++ l₂).length = l₁.length + l₂.length`. Placeholders: `{α : Type} (l₁ l₂ : List α) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (l₁ ++ l₂).length` | `⊢ P (l₁.length + l₂.length)` |

### What a rearrangement preserves

**R7 · `have hlen := h.length_eq`** changes the **context**. The lemma is
`List.Perm.length_eq : l₁.Perm l₂ → l₁.length = l₂.length`, and `h.length_eq` applies it to `h`. Placeholders:
`{α : Type} (l₁ l₂ : List α)`.

| Before | After |
|---|---|
| `h : l₁.Perm l₂ ⊢ G` | `h : l₁.Perm l₂, hlen : l₁.length = l₂.length ⊢ G` |

**R8 · `have hsum := h.sum_eq`** changes the **context**. The lemma is
`List.Perm.sum_eq : l₁.Perm l₂ → l₁.sum = l₂.sum`. Placeholders: `(l₁ l₂ : List ℕ)`.

| Before | After |
|---|---|
| `h : l₁.Perm l₂ ⊢ G` | `h : l₁.Perm l₂, hsum : l₁.sum = l₂.sum ⊢ G` |

### Case analysis on the shape

**R9 · `rcases e with …`** changes the **goal list**: one goal per constructor, without induction hypotheses.
`|` separates the constructors, in the order of the `inductive` definition, and `⟨…⟩` names the arguments of
one constructor. For `Ex` the pattern is `n | e1 | ⟨e1, e2⟩`. Placeholders: `(Q : Ex → Prop) (e : Ex)`.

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

Earlier hypotheses that mention `e` are rewritten in every goal. So make `hlen` and `hsum` (R7, R8) before the
split, once, and each goal has its own version.

**R10 · `simp [f] at h`** changes the **context**: it evaluates `h` as R2 evaluates the goal, and also cancels
equal numbers on the two sides. If `h` becomes `False`, the goal is **closed**. Placeholders:
`(e : Ex) (n : ℕ)`.

| Before | After |
|---|---|
| `h : (nums ((Ex.num n).add e)).length = [n, n, n].length ⊢ G` | `h : (nums e).length = 2 ⊢ G` |
| `h : (nums (Ex.num n)).length = [n, n, n].length ⊢ G` | closed, because `1 = 3` is false |

**R11 · `have h1 := H e`** changes the **context**: a fact about all `e` gives its instance at one `e`.
Placeholders: `(Q : Ex → Prop) (H : ∀ e, Q e) (e : Ex)`.

| Before | After |
|---|---|
| `H : ∀ (e : Ex), Q e ⊢ G` | `H : ∀ (e : Ex), Q e, h1 : Q e ⊢ G` |

### The weight at depth 1

**R12 · `have hw := h.mem_iff.mp hx`** changes the **context**. The lemma is
`List.Perm.mem_iff : l₁.Perm l₂ → (x ∈ l₁ ↔ x ∈ l₂)`, and `.mp` is the left-to-right direction of `↔`.
Placeholders: `{α : Type} (l₁ l₂ : List α) (x : α)`. When `l₁` can be computed, prove `x ∈ l₁` on the spot and
write the type of `hw`, so that Lean knows which `x` you mean:
`have hw : x ∈ l₂ := h.mem_iff.mp (by simp [f])`.

| Before | After |
|---|---|
| `h : l₁.Perm l₂, hx : x ∈ l₁ ⊢ G` | `h : l₁.Perm l₂, hx : x ∈ l₁, hw : x ∈ l₂ ⊢ G` |

**R13 · `simp at hw`** changes the **context**: membership in an explicit list becomes a disjunction of
equations, which `omega` can read (R3). Placeholders: `(x m n : ℕ)`.

| Before | After |
|---|---|
| `hw : x ∈ [m, n] ⊢ G` | `hw : x = m ∨ x = n ⊢ G` |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1: a lower bound for every expression.** `∀ e : Ex, 1 ≤ size e`, by R4 and R5. In the `add` case,
`simp only [size]` (R1) and `omega` (R3) finish the goal.

| Start | After `intro e` | After `induction e`, case `add` |
|---|---|---|
| `⊢ ∀ (e : Ex), 1 ≤ size e` | `e : Ex ⊢ 1 ≤ size e` | `e_ih✝ : 1 ≤ size e✝, f_ih✝ : 1 ≤ size f✝ ⊢ 1 ≤ size (e✝.add f✝)` |

**W2: an impossible shape.** `H` says that every expression contains a number. An expression with at least three
numbers cannot have exactly two. Take `H` at both unknown parts (R11), then evaluate `hlen` (R10):

| Before | After |
|---|---|
| `hlen : (nums (e.neg.add ((Ex.num n).add f))).length = [n, n].length ⊢ G` | `h1 : 1 ≤ (nums e).length, h2 : 1 ≤ (nums f).length, hlen : (nums e).length + ((nums f).length + 1) = 2 ⊢ G` |

`omega` finds the contradiction. The goal `G` plays no part.

**W3: a bound from a rearrangement.** `[x, y]` is a rearrangement of `[m, n]` with `m ≤ n`, and the goal is
`m ≤ y`. R8 and R12, then `simp at hsum hw`, give `omega` all it needs:

| Before | After |
|---|---|
| `hmn : m ≤ n, h : [x, y].Perm [m, n] ⊢ m ≤ y` | `hmn : m ≤ n, hsum : x + y = m + n, hw : x = m ∨ x = n ⊢ m ≤ y` |

---

## Traps

- `omega` does not unfold `leaves` or `cost`, and `[a, b, c].length` and `[a, b, c].sum` are unknown numbers to
  it. Run `simp [f] at h` (R10) and `simp [f, g]` (R2) first. If its counterexample lists such a term after
  `where`, check whether you still have to evaluate it.
- An unknown length may be 0 for `omega`. Without the instances of `pos` (R11), its counterexample gives some
  subtrees no leaves, and the shapes with too many leaves are not ruled out.
- `have pos : ∀ s, …` comes before the split of `t`, so that every goal has it. Inside it, use `induction`, not
  `rcases`: `rcases` gives no hypothesis about the subtrees, and `omega` then fails with `a + b ≤ 0`.
- `node` has two arguments, so its pattern is `⟨l, r⟩`. In `rcases t with w | l | r` the `|` separates
  constructors, not arguments: `l | r` splits the left subtree again, and names such as `r✝` appear.
- `simp` in the proof of `w ∈ leaves (…)` (R12) needs the function: `by simp [leaves]`. Plain `by simp` fails
  with "`simp` made no progress".
- `No goals to be solved` after `simp [f] at h`: `h` was false, and `simp` has already closed the goal (R10).
  Delete the next line.
- When the tree has the right shape and `omega` still fails, read its counterexample. If the weight at depth 1
  is larger than `c` there, `hw` (R12, R13) is missing. If the weights do not add up, `hsum` (R8) is missing or
  not evaluated.
- `grind [leaves, cost]` proves Part 1 in one step, but it fails on Part 2, also when it is given the
  lemmas R7, R8 and R12. Doing Part 1 by hand is practice for the last step of Part 2.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| split `A ∧ B` | `constructor` | TACTIC_STATES |
| unfold a recursive function one step | `simp only [f]` | R1 |
| evaluate functions on an explicit tree | `simp [f, g]` | R2 |
| linear arithmetic over `ℕ`, with `∨` in hypotheses | `omega` | R3 |
| a fact about all trees | `have pos : ∀ s : T, … := by`, then `intro s` and `induction s with …` | R4, R5 |
| length of `l₁ ++ l₂` | `rw [List.length_append]` | R6 |
| rearrangement → equal lengths / equal sums | `have hlen := h.length_eq` / `have hsum := h.sum_eq` | R7, R8 |
| split by shape | `rcases t with w \| ⟨l, r⟩` | R9 |
| evaluate a hypothesis, or close the goal if it is false | `simp [f] at h` | R10 |
| use a `∀` fact at one tree | `have h1 := pos s` | R11 |
| member of one list → member of its rearrangement | `have hw : x ∈ l₂ := h.mem_iff.mp (by simp [f])` | R12 |
| `x ∈ [m, n]` → `x = m ∨ x = n` | `simp at hw` | R13 |
| see the state | infoview | |
