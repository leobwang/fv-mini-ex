# M294 · Kraft's inequality for code trees: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), including `induction` on `Nat` or `List`. **New here:**
induction on a tree with two subtrees, sums over a mapped list (`List.map`, `List.sum`), and rewriting
under a `fun`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a
  larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[Monoid M]` is a
  requirement on `M` (a *type class*). Each entry says which familiar types meet it.
- The guide's own objects are drinks. `Drink` has the constructors `water`, `syrup` and `pour a b`. Three
  functions recurse on it: `parts : Drink → List ℕ`, `share : Drink → ℚ` and `Pure : Drink → Prop`.
  `count d` is `(parts d).sum`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

Replace `sorry` with `by`, and write the tactics indented below it.

## Reading the goals

| You see | It means |
|---|---|
| `CTree.leaf`, `l.node r` | the constructors `.leaf` and `.node l r`, as Lean prints them |
| `List.map f xs` | `xs.map f`: apply `f` to every element of `xs` |
| `xs ++ ys` | `xs` followed by `ys` |
| `xs.sum` | the sum of the list; the empty list has sum `0` |
| `fun x => x + 1` | `(· + 1)`, the function that adds one |
| `g ∘ f` | the function `x ↦ g (f x)`: `f` runs first |
| `HPow.hPow (1 / 2)` | the function `fun n => (1 / 2) ^ n`, printed without its argument. It appears after R7 and needs no action |
| `case node` | the infoview's label for the goal of the constructor `node` |

To see the definitions at work, put `#eval lengths (.node .leaf (.node .leaf .leaf))` below the first
spec region. It prints `[1, 2, 2]`: the code words are 0, 10 and 11, and none is a prefix of another.

---

## Part 1 · `kraft_le`

Statement: for every tree `t`, `kraftSum t ≤ 1`. The induction hypotheses speak about `kraftSum l` and
`kraftSum r`, but the goal is about `kraftSum (l.node r)`. The helper `kraftSum_node` of the SKELETON
connects them. State it above the SKELETON comment, outside the spec regions; R1–R10 prove it, and R11–R13
prove the theorem.

### An equation between functions

**R1 · `funext n`** changes the **goal and the context**. Two functions are equal when they agree at every
argument. Placeholders: `{α β : Type} (f g : α → β)`.

| Before | After |
|---|---|
| `⊢ f = g` | `n : α ⊢ f n = g n` |

**R2 · `rw [Function.comp_apply]`** changes the **goal**. The lemma is `(g ∘ f) x = g (f x)`. Lean also
evaluates a `fun` applied to an argument, so nothing is left of the composition. Placeholders:
`{α β γ : Type} (f : α → β) (g : β → γ) (x : α)`.

| Before | After |
|---|---|
| `⊢ P ((g ∘ f) x)` | `⊢ P (g (f x))` |

**R3 · `rw [pow_succ]`** changes the **goal**. The lemma is `a ^ (n + 1) = a ^ n * a`. Placeholders:
`{M : Type} [Monoid M] (a : M) (n : ℕ)` (`M` has an associative `*` with a `1`; `ℚ` qualifies).

| Before | After |
|---|---|
| `⊢ P (a ^ (n + 1))` | `⊢ P (a ^ n * a)` |

If both sides are the same afterwards, `rw` closes the goal by itself.

### Opening definitions

**R4 · `unfold D`** changes the **goal**: every use of `D` becomes its body, on both sides of an equation.
Placeholders: `(d : Drink)`, with `count` as `D`.

| Before | After |
|---|---|
| `⊢ P (count d)` | `⊢ P (parts d).sum` |

**R5 · `rw [f]` for a recursive `f`** changes the **goal**: `f` applied to a constructor becomes the
matching line of its definition. Uses of `f` on a variable stay as they are. Placeholders: `(a b : Drink)`,
with `parts` as `f`.

| Before | After |
|---|---|
| `⊢ P (parts (a.pour b))` | `⊢ P (parts a ++ parts b)` |

### Sums over lists

**R6 · `rw [List.map_map]`** changes the **goal**: two `map`s in a row become one `map` of the composition.
Placeholders: `{α β γ : Type} (f : α → β) (g : β → γ) (xs : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.map g (List.map f xs))` | `⊢ P (List.map (g ∘ f) xs)` |

**R7 · `rw [List.sum_map_mul_right]`** changes the **goal**: a factor on the right of every term moves out
of the sum. The function must have the form `fun i => f i * c`. Placeholders:
`{ι : Type} (f : ι → ℚ) (c : ℚ) (xs : List ι)`.

| Before | After |
|---|---|
| `⊢ P (List.map (fun i => f i * c) xs).sum` | `⊢ P ((List.map f xs).sum * c)` |

**R8 · `rw [List.map_append]`** changes the **goal**: `map` goes into both halves of `++`. Placeholders:
`{α β : Type} (f : α → β) (xs ys : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.map f (xs ++ ys))` | `⊢ P (List.map f xs ++ List.map f ys)` |

**R9 · `rw [List.sum_append]`** changes the **goal**: the sum of `xs ++ ys` becomes two sums. Placeholders:
`(xs ys : List ℚ)`.

| Before | After |
|---|---|
| `⊢ P (xs ++ ys).sum` | `⊢ P (xs.sum + ys.sum)` |

**R10 · `ring`** **closes** an equation that follows from the rules for `+` and `*`. In a field such as `ℚ`
it also handles division by a numeral. It treats anything else, such as the sum of a list, as an unknown.
Placeholders: `(x y : ℚ)`. It closes this goal:

```lean-goal
⊢ (x + y) * (1 / 5) = (y + x) / 5
```

### Induction on a tree

**R11 · `induction d with …`** changes the **goal list and the context**: one goal per constructor. A
constructor with two subtrees gives two induction hypotheses. Placeholders: `(P : Drink → Prop) (d : Drink)`.

The guide leaves the goals open with `?_`, to show them together. In a proof, write each case after its `=>`:

```lean
induction d with
| water => …
| syrup => …
| pour a b iha ihb => …
```

| Before | After |
|---|---|
| `d : Drink ⊢ P d` | `⊢ P Drink.water`, `⊢ P Drink.syrup`, `a b : Drink, iha : P a, ihb : P b ⊢ P (a.pour b)` |

**R12 · `simp [D, f]`** **closes** a goal about a constructor without subtrees: `simp` opens the definitions
you name and computes. Name every definition on the way, here `count` and `parts`. It closes this goal:

```lean-goal
⊢ count Drink.syrup ≤ 1
```

**R13 · `linarith`** **closes** an inequality or equation that is a linear combination of hypotheses in the
context. Division by a numeral is fine. It does not open definitions. Placeholders: `(x y : ℚ)`.

| Before | After |
|---|---|
| `hx : x ≤ 1, hy : y ≤ 1 ⊢ (x + 3 * y) / 4 ≤ 1` | no goals |

### Worked combinations (on objects that are not the exercise's)

**W1: a shift inside a sum.** The goal has `3 ^ n` mapped over a list whose elements were all increased by
one. First a fact `hg` between functions, by R1, R2, R3:

```lean-goal
⊢ ((fun n => 3 ^ n) ∘ fun x => x + 1) = fun n => 3 ^ n * 3
⊢ ((fun n => 3 ^ n) ∘ fun x => x + 1) n = 3 ^ n * 3
⊢ 3 ^ (n + 1) = 3 ^ n * 3
```

Then R6, `rw [hg]` and R7 act on the main goal, and `ring` closes the last line:

```lean-goal
⊢ (List.map (fun n => 3 ^ n) (List.map (fun x => x + 1) xs)).sum = 3 * (List.map (fun n => 3 ^ n) xs).sum
⊢ (List.map ((fun n => 3 ^ n) ∘ fun x => x + 1) xs).sum = 3 * (List.map (fun n => 3 ^ n) xs).sum
⊢ (List.map (fun n => 3 ^ n * 3) xs).sum = 3 * (List.map (fun n => 3 ^ n) xs).sum
⊢ (List.map (HPow.hPow 3) xs).sum * 3 = 3 * (List.map (fun n => 3 ^ n) xs).sum
```

`HPow.hPow 3` and `fun n => 3 ^ n` are the same function, and `ring` sees that.

**W2: an upper bound by induction.** `share d ≤ 1`, where `share (a.pour b)` is defined as
`(share a + 3 * share b) / 4`. In the `pour` case, `rw [share]` (R5) gives a goal that `linarith` closes
from `iha` and `ihb`:

| Before | After `rw [share]` |
|---|---|
| `iha : share a ≤ 1, ihb : share b ≤ 1 ⊢ share (a.pour b) ≤ 1` | `iha : share a ≤ 1, ihb : share b ≤ 1 ⊢ (share a + 3 * share b) / 4 ≤ 1` |

---

## Part 2 · `kraft_full`

Statement: if `t` is full, then `kraftSum t = 1`. Use the same induction and the same helper. New is the
hypothesis `h : Full t`, which changes with the tree.

**R11 with a hypothesis about `d`** changes the **goal list and the context**. A hypothesis `h : Q d` that
mentions `d` becomes a premise of each induction hypothesis, and each goal gets its own `h`. Nothing extra
has to be written. Placeholders: `(P Q : Drink → Prop) (d : Drink)`. The `pour` goal:

| Before | After (the `pour` goal) |
|---|---|
| `d : Drink, h : Q d ⊢ P d` | `iha : Q a → P a, ihb : Q b → P b, h : Q (a.pour b) ⊢ P (a.pour b)` |

**R14 · using a recursive Prop at a constructor.** `Pure` is defined by recursion, so `Pure Drink.water` *is*
`False` and `Pure (a.pour b)` *is* `Pure a ∧ Pure b`. The infoview does not show this, but `exact` and
`obtain` compute it.

- `exact h.elim` **closes** any goal when `h` computes to `False`. Placeholders: `(G : Prop)`.
- `obtain ⟨ha, hb⟩ := h` changes the **context** when `h` computes to an `∧`: `h` becomes two facts.
  Placeholders: `(G : Prop) (a b : Drink)`.

| Before | After |
|---|---|
| `h : Pure Drink.water ⊢ G` | no goals |
| `h : Pure (a.pour b) ⊢ G` | `ha : Pure a, hb : Pure b ⊢ G` |

**W3: an exact value.** `Pure d` implies `share d = 1`. An induction hypothesis `iha : Pure a → share a = 1`
is a function: applied to `ha : Pure a`, it gives the equation `share a = 1`, and `rw` can use that. After
R11 and R14, the `pour` case runs through these goals, and `norm_num` closes the last one:

```lean-goal
⊢ share (a.pour b) = 1
⊢ (share a + 3 * share b) / 4 = 1
⊢ (1 + 3 * share b) / 4 = 1
⊢ (1 + 3 * 1) / 4 = 1
```

The steps are `rw [share]`, `rw [iha ha]`, `rw [ihb hb]`.

---

## Traps

- **`rw` cannot rewrite under a `fun`.** With the goal at `List.map ((fun n => …) ∘ fun x => x + 1) (…)`,
  `rw [pow_succ]` says ``Did not find an occurrence of the pattern ?a ^ (?n + 1)``. Prove an equation between
  whole functions and rewrite with that (R1–R3, W1).
- **Write `(1 / 2 : ℚ)` in your own statements.** In `fun n => (1 / 2) ^ n` nothing mentions `ℚ`, so Lean
  picks `ℕ`, where `1 / 2` is `0`. The `have` still succeeds and prints exactly like the right one, but
  `rw [hf]` then fails with ``Did not find an occurrence of the pattern``.
- **`* (1 / 2)`, not `/ 2`.** R7 looks for a product. If the function is `fun n => (1 / 2) ^ n / 2`,
  `rw [List.sum_map_mul_right]` does not find its pattern. The division comes back at the end, with `ring`.
- **`rw [List.map_append]` right after `unfold kraftSum` fails.** There is no `++` in the goal until
  `rw [lengths]` has opened `lengths (l.node r)` (R5).
- **`simp [kraftSum, lengths]` does not prove the helper.** It turns `(1 / 2) ^ n` into `(2 ^ n)⁻¹` and stops
  with the `∘` still inside the sums. Its result no longer matches your `hf`.
- **`linarith` without the helper fails.** To `linarith`, `kraftSum (l.node r)` is an unknown unrelated to
  `kraftSum l` and `kraftSum r`. Do `rw [kraftSum_node]` first.
- **`ihl h` is a type mismatch** in `kraft_full`: `h` has type `Full (l.node r)`, and `ihl` expects `Full l`.
  Split `h` first (R14). `rw [ihl]` without an argument is accepted, but it leaves `Full l` as an extra goal.
- **`grind` and `try?` are banned.** Once the helper is proved, either one finishes the inductions, and you
  would skip what this problem practises: using the induction hypotheses yourself (R11, R13, R14, W3).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| equation between functions | `funext n` | R1 |
| `(g ∘ f) x → g (f x)` | `rw [Function.comp_apply]` | R2 |
| `a ^ (n + 1) → a ^ n * a` | `rw [pow_succ]` | R3 |
| open a definition | `unfold D` | R4 |
| one step of a recursive function | `rw [f]` | R5 |
| two `map`s → one | `rw [List.map_map]` | R6 |
| change the function inside `map` | `rw [hg]` with `hg` an equation of functions | W1 |
| common factor out of a list sum | `rw [List.sum_map_mul_right]` | R7 |
| split `map` and `sum` over `++` | `rw [List.map_append, List.sum_append]` | R8, R9 |
| finish an equation in `ℚ` | `ring` | R10 |
| induction on a tree | `induction d with` and one line per constructor | R11 |
| constructor without subtrees | `simp [D, f]` | R12 |
| linear bound from the hypotheses | `linarith` | R13 |
| hypothesis that computes to `False` | `exact h.elim` | R14 |
| hypothesis that computes to `∧` | `obtain ⟨ha, hb⟩ := h` | R14 |
| induction hypothesis with a premise | `rw [iha ha]` | W3 |
| numeric goal | `norm_num` | W3 |
