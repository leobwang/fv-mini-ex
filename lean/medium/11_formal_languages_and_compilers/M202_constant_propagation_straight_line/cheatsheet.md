# M202 · Constant propagation through straight-line code: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M038 (constant folding inside one expression) and M047 (the same
programs, a backward analysis) are close relatives, but the parts you need are repeated here. **New here:**
a *forward dataflow analysis*, that is, a table of facts computed along the program; a *dataflow invariant*,
the relation between that table and the running state which you state yourself; and proving a theorem about
one start value through a lemma about all good ones. Core Lean only, no Mathlib.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `G : Prop` is a goal that the step does not touch.
- "no goals" means the tactic closed the goal.
- `{α β : Type}` are any two types.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's own objects: `Tree` = `leaf n | node l r` with the sum of its leaves `tot t` and its mirror image
`mirror t`; `addO : Option Nat → Option Nat → Option Nat`, addition of numbers that may be missing;
`AllLe f b`, which says `∀ k, f k ≤ b`; `bump f k`, the function `f` with its value at `k` raised by 1;
`go c l`, which walks through the list `l` with a counter `c` that grows by 2 and replaces the elements read at an
odd count by 0.

## Reading the goals

| You see | It means |
|---|---|
| `State` | `Nat → Int`: the variable number `x` holds `s x` |
| `Prog` | `List (Nat × AExp)`: assignments `(x, a)`, meaning `x := a`, the first one first |
| `aeval s a` | the value of the expression `a` in the state `s` |
| `update s x v` | the state `s` with `x` now holding `v` |
| `exec p s` | the state after running `p` from `s` |
| `AEnv` | `Nat → Option Int`: the table of known values |
| `env x = some n`, `env x = none` | the table says that `x` holds `n`; the table says nothing about `x` |
| `simpA env a` | `a` with known variables replaced by their values and constant sums and products computed |
| `constOf e` | `some n` if `e` is the constant `n`, otherwise `none` |
| `setEnv env x o` | the table `env` with the entry of `x` replaced by `o`; `o = none` erases it |
| `cp env p` | the simplified program, when `env` is known before `p` |
| `fun x => none` | the empty table; `(fun x => none) x` computes to `none` |
| `AExp.num n`, `a.plus b` | the constructors `.num n` and `.plus a b` |
| `match e, e' with \| … => … \| …` | an unfolded definition that waits for the form of `e` and `e'` (R4, R7) |
| `n✝`, `heq✝` | names made by Lean, which you cannot type; `next` names them (R4) |

---

## Part 1 · `cp_correct`

Statement: `exec (cp (fun _ => none) p) s = exec p s`. Run the program that constant propagation produces from
the empty table, or run the original: from every state `s` the final states are equal, in all variables.

The two programs run side by side. After some assignments both are in the same state, but `cp` now works with a
table that is no longer empty. The proof needs a fact about this table and this state that holds at the
start, survives every assignment, and makes each replacement safe. This is the invariant you define.

### The value of a simplified expression

**R1 · `induction t with | leaf n => … | node l r ihl ihr => …`** changes the **goal list**: one goal per
constructor, and an induction hypothesis for every argument that is itself a `Tree`. For `AExp` the cases are
`num n`, `var x`, `plus a b iha ihb`, `times a b iha ihb`. Placeholders: `(P : Tree → Prop) (t : Tree)`.

| Before | After |
|---|---|
| `t : Tree ⊢ P t` | `n : Nat ⊢ P (Tree.leaf n)`, `l r : Tree, ihl : P l, ihr : P r ⊢ P (l.node r)` |

**R2 · `rfl`** **closes** an equation whose two sides compute to the same term. The definitions are unfolded on
constructors by themselves. Placeholders: `(m n : Nat)`.

| Before | After |
|---|---|
| `⊢ tot ((Tree.leaf m).node (Tree.leaf n)) = tot (Tree.leaf m) + tot (Tree.leaf n)` | no goals |

**R3 · `simp only [f]`** changes the **goal**: `f` applied to a constructor becomes the right side of `f`'s
equation. Several names can be given at once: `simp only [f, g]`. Placeholders: `(l r : Tree)`.

| Before | After |
|---|---|
| `⊢ P (tot (l.node r))` | `⊢ P (tot l + tot r)` |

**R4 · `split`** changes the **goal list and the context**: a `match` in the goal gives one goal per arm, and
each goal gains the equation that says which arm was taken. The new names are unusable (`n✝`, `heq✝`); start the
goal with `· next n hn => …` to name them, oldest first. Placeholders:
`(g : Nat → Option Nat) (k d : Nat) (f : Nat → Nat)`.

| Before | After |
|---|---|
| `⊢ P (match g k with \| some n => f n \| none => d)` | `n✝ : Nat, heq✝ : g k = some n✝ ⊢ P (f n✝)`, `heq✝ : g k = none ⊢ P d` |

**R5 · `exact h k hk`** **closes** the goal with a fact of the form `∀ k, Q k → …`. Such a fact is a function: give
it the variable, then a proof of the premise. If the equation comes out the wrong way round, add `.symm`:
`(h k hk).symm`. `exact` also works when the goal only *computes* to the equation, as in the second row, where
`tot (Tree.leaf (g k))` is `g k`. In the same way `aeval s (AExp.num n)` is `n` and `aeval s (AExp.var x)` is `s x`.
Placeholders: `(Q : Nat → Prop) (f g : Nat → Nat)`.

| Before | After |
|---|---|
| `h : ∀ (k : Nat), Q k → f k = g k, hk : Q k ⊢ g k = f k` | no goals |
| `h : ∀ (k : Nat), Q k → f k = g k, hk : Q k ⊢ tot (Tree.leaf (g k)) = f k` | no goals |

**R6 · `rw [← h]`** changes the **goal**: the right side of the equation `h` is replaced by its left side. Use it
when the goal holds the simple form and you need the complicated one, for instance because the other side of the
goal is made of complicated ones. Placeholders: `(l : Tree)`.

| Before | After |
|---|---|
| `h : tot (mirror l) = tot l ⊢ P (tot l)` | `⊢ P (tot (mirror l))` |

**R7 · `split` with two arguments and a catch-all arm** changes the **goal list and the context**. The first arm
gives one equation per argument: `· next m n hm hn => …`. The catch-all arm says only that the first arm does
not apply. Placeholders: `(g : Nat → Option Nat) (j k d : Nat) (f : Nat → Nat → Nat)`.

| Before | After |
|---|---|
| `⊢ P (match g j, g k with \| some m, some n => f m n \| x, x_1 => d)` | `heq✝¹ : g j = some m✝, heq✝ : g k = some n✝ ⊢ P (f m✝ n✝)`, `x✝ : ∀ (m n : Nat), g j = some m → g k = some n → False ⊢ P d` |

### One assignment

**R8 · `intro j`** changes the **goal and the context**. The goal is a name whose definition is a `∀`; `intro` looks
through the definition by itself. It can introduce the premises in the same step: `intro y n hy`. Placeholders:
`(f : Nat → Nat) (b : Nat)`.

| Before | After |
|---|---|
| `⊢ AllLe f b` | `j : Nat ⊢ f j ≤ b` |

**R9 · `by_cases hjk : j = k`** changes the **goal list**: the same goal twice, once with `hjk : j = k` and once
with `hjk : ¬j = k`. Placeholders: `(P : Nat → Nat → Prop) (j k : Nat)`.

| Before | After |
|---|---|
| `⊢ P j k` | `hjk : j = k ⊢ P j k`, `hjk : ¬j = k ⊢ P j k` |

**R10 · `simp only [f, if_pos h] at hv ⊢`** changes the **context and the goal**: it unfolds `f` in the hypothesis
`hv` and in the goal (`⊢`, typed `\|-`), then keeps the `then` branch. The lemma is
`if_pos : c → (if c then t else e) = t`. Placeholders: `(f : Nat → Nat) (j k v : Nat) (hjk : j = k)`.

| Before | After |
|---|---|
| `hv : bump f k j = v ⊢ P (bump f k j)` | `hv : f j + 1 = v ⊢ P (f j + 1)` |

**R11 · `simp only [f, if_neg h] at hv ⊢`** changes the **context and the goal** in the same way and keeps the `else`
branch. The lemma is `if_neg : ¬c → (if c then t else e) = e`. Placeholders: as in R10, with `(hjk : ¬j = k)`.

| Before | After |
|---|---|
| `hv : bump f k j = v ⊢ P (bump f k j)` | `hv : f j = v ⊢ P (f j)` |

**R12 · `unfold f at h`, then `split at h`** change the **context**, then the **goal list**. `unfold` shows the
`match` inside `f`, although the argument is not a constructor. `split at h` gives one goal per arm, in which `h`
holds the result of that arm. Placeholders: `(g : Nat → Option Nat) (j k v : Nat)`.

| Before | After `unfold addO at h` | After `split at h` |
|---|---|---|
| `h : addO (g j) (g k) = some v ⊢ G` | `h : (match g j, g k with \| some m, some n => some (m + n) \| x, x_1 => none) = some v`, goal `⊢ G` | `heq✝¹ : g j = some m✝, heq✝ : g k = some n✝, h : some (m✝ + n✝) = some v ⊢ G`, `h : none = some v ⊢ G` |

**R13 · `exact Option.some.inj h`** **closes** `a = b`. The lemma is `Option.some.inj : some a = some b → a = b`.
As in R5, the goal may also be one that only computes to `a = b` (second row). Placeholders: `(a b : Nat)`.

| Before | After |
|---|---|
| `h : some a = some b ⊢ a = b` | no goals |
| `h : some a = some b ⊢ tot (Tree.leaf a) = b` | no goals |

**R14 · `contradiction`** **closes** any goal when a hypothesis is impossible, here because `none` and `some v` are
different constructors. It also computes: a function that always returns `none` counts as `none`.
Placeholders: `(k v : Nat)`.

| Before | After |
|---|---|
| `h : none = some v ⊢ G` | no goals |
| `h : (fun x => none) k = some v ⊢ G` | no goals |

### The whole program

**R15 · `induction l generalizing b with | nil => … | cons x l ih => …`** changes the **goal list**: `b`, and every
hypothesis about `b`, goes into the induction hypothesis. So `ih` can be used at any `b` for which the
hypothesis holds, not only at the one you started with. Several variables: `generalizing b c`. Placeholders:
`{α β : Type} (Q : β → Prop) (P : List α → β → Prop) (l : List α) (b : β)`.

| Before | After |
|---|---|
| `l : List α, hb : Q b ⊢ P l b` | `hb : Q b ⊢ P [] b`, `ih : ∀ (b : β), Q b → P l b, hb : Q b ⊢ P (x :: l) b` |

**R16 · `obtain ⟨x, a⟩ := xa`** changes the **context**: a pair is replaced by its two components. Placeholders:
`{α β : Type} (P : α × β → Prop)`.

| Before | After |
|---|---|
| `xa : α × β ⊢ P xa` | `x : α, a : β ⊢ P (x, a)` |

**R17 · `apply h`**, with `h : ∀ b, Q b → P b`, changes the **goal** to the premise. Lean finds `b` by comparing the
goal with `P b`. If you already have a proof `hc` of the premise, `exact h _ hc` closes the goal in one step.
Placeholders: `{β : Type} (P Q : β → Prop) (c : β)`.

| Before | After |
|---|---|
| `⊢ P c` | `⊢ Q c` |

### Worked combinations (W1–W4, on objects that are not the exercise's)

**W1: rewrite the right side towards the left.** `tot (mirror t) = tot t` by R1. In the `node` case (shown again
on its own in the guide), R3 unfolds both sides, and then R6 is used with both induction hypotheses:

```lean-goal
⊢ tot (mirror r) + tot (mirror l) = tot l + tot r
⊢ tot (mirror r) + tot (mirror l) = tot (mirror l) + tot (mirror r)
```

**W2: one changed point.** If all values of `f` are at most `b`, then all values of `bump f k` are at most
`b + 1`. R8 takes one point `j` and R9 asks whether it is the changed one. Then R10 and R11 evaluate `bump`:

```lean-goal
⊢ bump f k j ≤ b + 1
⊢ f j + 1 ≤ b + 1
⊢ f j ≤ b + 1
```

**W3: what a result says about the arguments.** From `h : addO (g j) (g k) = some v` it follows that both
arguments are present and add up to `v`: R12, then R13 in the first arm and R14 in the second.

**W4: one start value, through all good ones.** `go 0 l = l`. An induction on this statement gets stuck, because
the tail is read with the counter 2 and not 0. The lemma `go_even` says which counters are good, the even
ones: `c % 2 = 0 → go c l = l`. Its proof is R15; the next counter `c + 2` is good again. The theorem is its case
`c = 0`, by R17:

```lean-goal
⊢ go 0 l = l
⊢ 0 % 2 = 0
```

---

## Traps

- Induction on `cp_correct` itself is a dead end. In the `cons` case `ih` is about `cp (fun x => none) p`, but the goal
  has `cp (setEnv (fun x => none) x (constOf …)) p`, and `rw [ih]` fails with "Did not find an occurrence of
  the pattern `exec (cp (fun x => none) p) s`". `induction p generalizing s` fails in the same way (the pattern
  then ends in `?s`): the table is still the empty one, and it is not a variable you could generalize.
- An invariant that is too strong fails at the start. If you ask that the table knows every variable,
  `∀ x, env x = some (s x)`, the empty table leaves the goal `(fun x => none) x = some (s x)`, which is false.
  The table may be silent; it may not be wrong.
- `induction p` without `generalizing env s` gives an `ih` about the old table and the old state only. `apply ih`
  then fails with "could not unify the type of `ih`". This is a dead end too (R15).
- An assignment must also **erase**. When `simpA env a` is not a constant, `cp` sets the entry of `x` to `none`. A pass
  that keeps the old entry turns `x0 := 2; x0 := x5; x1 := x0` into `x0 := 2; x0 := x5; x1 := 2`, which is wrong
  whenever `x5` is not 2. So in step 3 of the SKELETON the new table is the one from `cp`, not `env`.
- In the `plus` case `rw [iha]` fails with "Did not find an occurrence of the pattern `aeval s (simpA env a)`". The
  left side of the goal has a `match` on `simpA env a`, and `aeval` is around the whole `match`. Rewrite the right
  side (R6).
- If you `split` before `rw [← iha, ← ihb]`, that only costs a step: the first arm still closes with the `rw`
  afterwards, and the second with `simp only [aeval, iha, ihb]`.
- `split at hy` fails with "Could not split an `if` or `match` expression in the type" as long as `hy` shows
  `constOf (…)`. Unfold it first (R12).
- `simp only [update, if_pos hyx]` without `at hy ⊢` changes the goal only. `hy` keeps its `setEnv`, and using it gives
  "Application type mismatch" (R10).
- In the `var` case with a known variable the goal is `aeval s (AExp.num n) = aeval s (AExp.var x)`, which computes to
  `n = s x`. `exact h x n hn` is a type mismatch, because `Agree` gives `s x = n`: add `.symm` (R5). `rw [h x n hn]`
  fails with "Did not find an occurrence of the pattern `s x`", because `rw` looks at the text of the goal and
  does not compute.
- In the `y = x` case with a constant the last goal is `aeval s (AExp.num m) = n`, which computes to `m = n` (R13).
  `rw [Option.some.inj hy]` only costs a step here: it leaves `aeval s (AExp.num n) = n`, and `rfl` closes that.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on an expression | `induction a with \| num n => … \| var x => … \| plus a b iha ihb => … \| times a b iha ihb => …` | R1 |
| both sides compute to the same | `rfl` | R2 |
| `f` on a constructor → its equation | `simp only [f]` | R3 |
| `match` in the goal → one goal per arm | `split`, then `· next n hn => …` | R4, R7 |
| use `h : ∀ k, Q k → …` | `exact h k hk`, `exact (h k hk).symm` | R5 |
| right side of `h` → left side | `rw [← h]` | R6 |
| open a definition that is a `∀` | `intro y n hy` | R8 |
| is it the changed variable? | `by_cases hyx : y = x` | R9 |
| unfold and take the `then` branch, in `hy` and the goal | `simp only [f, if_pos hyx] at hy`; add ⊢ at the end for the goal too | R10 |
| the same, `else` branch | `simp only [f, if_neg hyx] at hy`; add ⊢ at the end for the goal too | R11 |
| `match` hidden in a hypothesis | `unfold f at h`, `split at h` | R12 |
| `some a = some b` → `a = b` | `Option.some.inj h` | R13 |
| `none = some v` in the context | `contradiction` | R14 |
| induction where other variables change | `induction l generalizing b c with …` | R15 |
| split a pair | `obtain ⟨x, a⟩ := xa` | R16 |
| goal → premise of a lemma | `apply h`; with a proof of the premise `exact h _ hc` | R17 |
| one start value | state a lemma for all good start values, then `apply` it | W4 |
| see the state | infoview | |
