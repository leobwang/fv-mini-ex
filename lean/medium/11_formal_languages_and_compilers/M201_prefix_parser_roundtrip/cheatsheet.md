# M201 · A recursive-descent parser for prefix notation: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). Core Lean only, no Mathlib. **New here:** a function with a
fuel argument, `do` blocks over `Option` in proofs, and finding a statement general enough for the induction.

**The parser.** A *token* is one symbol of the input. `parseF` is a *recursive-descent* parser: it makes one
recursive call per operand, and each call returns the tokens it did not use. Its first argument is *fuel*, a number
that drops by one at each nested call, so Lean can see that the recursion ends. `parseF` returns `none` when no
expression starts the input or when the fuel runs out. `parse` calls `parseF` with one unit of fuel per token, and
also returns `none` when tokens are left over.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal.
- "no goals" means the step closed the goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- The infoview prints a `do` block with one step per line. A cell puts the steps side by side:
  `do let a ← x g a` is the step `let a ← x`, then the step `g a`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's own objects: `Shape` is a tree, either `Shape.dot` or `l.join r` with two subtrees `l` and `r`.
`dbl xs k` doubles every number in the list `xs`; `k` is its fuel, and `none` means that the fuel ran out.
`dblAll xs` calls `dbl` with enough fuel, and answers `none` when the result is the empty list.

## Reading the goals

| You see | It means |
|---|---|
| `Option β` | a result that may be missing: `some b` (it is `b`) or `none` (failure) |
| `do let a ← x …` | run `x`. If it is `none`, the whole block is `none`. If it is `some v`, go on with `a := v` |
| `pure b` | how the infoview prints `return b`. In `Option` it is `some b` |
| `let __x ← x`, then `__x.fst`, `__x.snd` | how the infoview prints `let (a, b) ← x`: the pair has the name `__x`, and its parts are `__x.fst` and `__x.snd` |
| `x.bind f` | the same step without `do` notation: `f v` when `x = some v`, and `none` when `x = none` |
| `f + 1` (fuel) | at least one unit left: the function can make one step and call itself with `f` |
| `t :: ts`, `xs ++ ys`, `[]` | the list with first element `t`; `xs` followed by `ys`; the empty list |
| `xs.length` | the number of elements of `xs` |
| `a.plus b` | `Expr.plus a b`, the tree for "a + b" |
| `Tok.plus` | the token `+`. It is a symbol without operands, not a tree |
| `match x with … \| x => none` | in the last line `x` is a fresh name that matches everything else: `_` in the source |
| `heq✝`, `a✝` | a name that Lean invented. You cannot type it; `rename_i` gives it a usable name (R20) |

---

## Part 1 · `parse_print`

Statement: `parse (print e) = some e`, for every tree `e`. Reading back what `print` wrote gives the same tree.
In particular, two different trees never have the same printed form.

`parse` only starts `parseF` and looks at the leftover tokens. All the work is in `parseF`, so the proof is about
`parseF`. Its calls do not start on `print a` alone, and their fuel is not exactly the length of `print a`. The
statement you prove by induction must cover the calls that really happen.

### Induction and case splits

**R1 · `induction s with | dot => … | join l r ihl ihr => …`** changes the **goal list and the context**: one goal
per constructor, and one induction hypothesis per subtree. A variable that is under `∀` in the goal is under `∀`
in the hypotheses too, so you may use them at any value. Placeholders: `(P : Shape → Nat → Prop) (s : Shape)`.

| Before | After |
|---|---|
| `s : Shape ⊢ ∀ (k : Nat), P s k` | `⊢ ∀ (k : Nat), P Shape.dot k` |
| | `ihl : ∀ (k : Nat), P l k, ihr : ∀ (k : Nat), P r k ⊢ ∀ (k : Nat), P (l.join r) k` |

**R3 · `intro x hx`** changes the **goal and the context**: a `∀` variable and a premise become hypotheses.
Placeholders: `{α : Type} (Q G : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (x : α), Q x → G x` | `x : α, hx : Q x ⊢ G x` |

**R4 · `cases k with | zero => … | succ k => …`** changes the **goal list and the context**: `k` is `0` or a
successor, in every hypothesis as well. There is no induction hypothesis. Placeholders: `(P Q : Nat → Prop)
(k : Nat)`.

| Before | After |
|---|---|
| `hk : Q k ⊢ P k` | `hk : Q 0 ⊢ P 0`, `hk : Q (k + 1) ⊢ P (k + 1)` |

**R6 · `simp [d] at h`** **closes** the goal when `h` simplifies to `False`. `d` stands for the definitions `simp`
must unfold to see it. Placeholders: `(G : Prop) (xs ys : List Nat) {α : Type} (x : α)`.

| Before | After |
|---|---|
| `h : dbl xs 0 = some ys ⊢ G` | no goals, with `simp [dbl] at h` |
| `h : (x :: xs).length ≤ 0 ⊢ G` | no goals, with `simp at h` |

### Unfolding, lengths and lists

**R7 · `simp only [f]`** changes the **goal**: it replaces a call of `f` by the right side of the equation that
applies. A function that recurses on fuel unfolds only when the fuel is visibly `0` or `k + 1`. With `at h` it
changes the hypothesis `h` instead. Placeholders: `(P : Option (List Nat) → Prop) (x k : Nat) (xs : List Nat)`.

| Before | After |
|---|---|
| `⊢ P (dbl (x :: xs) (k + 1))` | `⊢ P do let ys ← dbl xs k pure (2 * x :: ys)` |

**R8 · `simp only [List.length_cons, List.length_append] at h`** changes the **context**: the length of a list
built with `::` and `++` becomes a sum. Placeholders: `{α : Type} (x : α) (xs ys : List α) (k : Nat)`.

| Before | After |
|---|---|
| `h : (x :: (xs ++ ys)).length ≤ k ⊢ G` | `h : xs.length + ys.length + 1 ≤ k ⊢ G` |

**R9 · `simp only [List.cons_append, List.append_assoc]`** changes the **goal**. The lemmas are
`(x :: xs) ++ ys = x :: (xs ++ ys)` and `(xs ++ ys) ++ zs = xs ++ (ys ++ zs)`: the first element comes to the
front, and `++` groups to the right. Placeholders: `{α : Type} (x : α) (xs ys zs : List α)`.

| Before | After |
|---|---|
| `⊢ P (x :: (xs ++ ys) ++ zs)` | `⊢ P (x :: (xs ++ (ys ++ zs)))` |

### Computing with a `do` block in the goal

**R10 · `rw [h k (by omega)]`** changes the **goal**: a call is replaced by its result. Here `h` has a premise,
`h : ∀ (k : Nat), 3 ≤ k → c k = some v`, and `(by omega)` proves it for the `k` you give. If a later argument can
be read off the goal, write `_` for it. Placeholders: `{α β : Type} (c : Nat → Option α) (g : α → Option β)
(v : α)`.

| Before | After |
|---|---|
| `hk : 5 ≤ k ⊢ P do let a ← c k g a` | `hk : 5 ≤ k ⊢ P do let a ← some v g a` |

**R11 · `simp only [Option.bind_eq_bind, Option.bind_some]`** changes the **goal**: a step on `some v` succeeds and
hands `v` to the rest of the block. The first lemma turns the `do` step into `Option.bind`, the second computes
it. Placeholders: `{α β : Type} (g : α → Option β) (v : α)`.

| Before | After |
|---|---|
| `⊢ P do let a ← some v g a` | `⊢ P (g v)` |

**R12 · `omega`** **closes** linear equations and inequalities about `Nat`, using the hypotheses. A length such as
`xs.length` counts as an unknown number. Placeholders: `{α : Type} (xs ys : List α) (k : Nat)`.

| Before | After |
|---|---|
| `h : xs.length + ys.length + 1 ≤ k + 1 ⊢ ys.length ≤ k` | no goals |

### Using the general fact

**R13 · `have h' := h a ha`** changes the **context**: it adds the general fact `h` for one chosen value `a`, with a
proof `ha` of its premise. For a premise `n ≤ n`, the proof is `Nat.le_refl _`. Placeholders:
`{α : Type} (Q R : α → Prop) (a : α)`.

| Before | After |
|---|---|
| `h : ∀ (x : α), Q x → R x, ha : Q a ⊢ G` | `h' : R a ⊢ G` |

**R14 · `rw [List.append_nil]`** changes the **goal**. The lemma is `xs ++ [] = xs`. With `at h` it changes `h`.
Placeholders: `{α : Type} (xs : List α)`.

| Before | After |
|---|---|
| `⊢ P (xs ++ [])` | `⊢ P xs` |

**R15 · `unfold f`** changes the **goal**: the name of a non-recursive function is replaced by its body. With `at h`
it changes `h`. Placeholders: `(P : Option (List Nat) → Prop) (xs : List Nat)`.

| Before | After |
|---|---|
| `⊢ P (dblAll xs)` | `⊢ P (match dbl xs (xs.length + 1) with \| some (y :: ys) => some (y :: ys) \| x => none)` |

### Worked combination

**W1: a call with enough fuel succeeds.** The fact is `∀ k, xs.length < k → dbl xs k = some (xs.map (2 * ·))`, by
induction on the list `xs` with the fuel `k` under `∀`. The guide has the whole proof, and then the `cons` step on
its own. There, R8 turns `hk` into `xs.length + 1 < k + 1`, R7 unfolds the call, R10 replaces the inner call, and
`rfl` computes the rest:

```lean-goal
⊢ dbl (x :: xs) (k + 1) = some (List.map (fun x => 2 * x) (x :: xs))
⊢ (do let ys ← dbl xs k pure (2 * x :: ys)) = some (List.map (fun x => 2 * x) (x :: xs))
⊢ (do let ys ← some (List.map (fun x => 2 * x) xs) pure (2 * x :: ys)) = some (List.map (fun x => 2 * x) (x :: xs))
```

`dbl` needs no more than this. `parseF` makes two calls, and the second one starts where the first one stopped; that
is what your own statement has to add.

---

## Part 2 · `parse_sound`

Statement: if `parse ts = some e`, then `ts = print e`. The parser accepts nothing but printed trees, so it never
skips or invents a token.

The tree is an output now, so there is no tree to do induction on. The recursion of `parseF` is on the fuel, and the
proof follows it: from "the call succeeded" you work back to "each inner call succeeded".

### Induction on the fuel, and the input list

**R2 · `induction k with | zero => … | succ k ih => …`** changes the **goal list and the context**: a goal for `0`,
and a goal for `k + 1` with the statement for `k` as `ih`. The rule for `∀` is the one of R1. Placeholders:
`{α : Type} (P : Nat → α → Prop) (k : Nat)`.

| Before | After |
|---|---|
| `k : Nat ⊢ ∀ (x : α), P k x` | `⊢ ∀ (x : α), P 0 x`, `ih : ∀ (x : α), P k x ⊢ ∀ (x : α), P (k + 1) x` |

**R5 · `cases xs with | nil => … | cons x xs => …`** changes the **goal list and the context**: the list is empty, or
it has a first element `x`. Use `cases t with …` in the same way for a value `t` of any inductive type, such as a
token. Placeholders: `{α : Type} (P : List α → Prop) (xs : List α)`.

| Before | After |
|---|---|
| `xs : List α ⊢ P xs` | `⊢ P []`, `x : α, xs : List α ⊢ P (x :: xs)` |

When two cases have the same proof, write both patterns before one `=>`: `| nil | cons x xs => …`. Lean runs the
proof once in each case. This works for `induction` too; use the same names in both patterns.

### Reading information out of a hypothesis

**R16 · `cases h`** on an equation between two `Option` values. `some … = some …` changes the **goal and the
context**: matching parts are equal, and one name replaces the other everywhere. `none = some …` is impossible, so
it **closes** the goal. Placeholders: `{α β : Type} (P : α → β → Prop) (a c : α) (b d : β)`.

| Before | After |
|---|---|
| `h : some (a, b) = some (c, d) ⊢ P c d` | `⊢ P a b` |
| `h : none = some b ⊢ G` | no goals |

**R17 · `simp [Option.bind_eq_some_iff] at h`** changes the **context**. The lemma says that `x.bind f` is `some c`
exactly when `x` is some `some a` and `f a = some c`. So a `do` block that returned `some` gives one `∃` per step.
When a step returns a pair, `simp` gives two variables, one for each part. Placeholders: `{α β γ : Type}
(x : Option (α × β)) (g : β → Option γ) (c : γ)`. Before, `h` is `(do let p ← x; g p.snd) = some c`.

| Before | After |
|---|---|
| `⊢ G` | `h : ∃ a b, x = some (a, b) ∧ g b = some c ⊢ G` |

A part that the block returns unchanged gets **no** variable: `simp` already knows its value from the result. Below,
the block is `(do let p ← x; return (g p.fst, p.snd)) = some (c, d)`, now with `(g : α → γ) (d : β)`. The second part
of the pair must be `d`, so only `a` is left. Read the `∃`s in the infoview before you write the names in R18.

| Before | After |
|---|---|
| `⊢ G` | `h : ∃ a, x = some (a, d) ∧ g a = c ⊢ G` |

**R18 · `obtain ⟨a, ha, rfl⟩ := h`** changes the **context**: it names the parts of `∃` and `∧`, from left to right.
Where a part is an equation between a variable and a term, `rfl` in its place replaces the variable everywhere.
Placeholders: `{α β : Type} (P : β → Prop) (Q : α → Prop) (g : α → β) (c : β)`.

| Before | After |
|---|---|
| `h : ∃ a, Q a ∧ g a = c ⊢ P c` | `a : α, ha : Q a ⊢ P (g a)` |

**R19 · `rw [h _ hy]`** changes the **goal**. Here `h : ∀ (z : β), Q z → x = g z` is an implication that ends in an
equation. `hy : Q y` proves the premise, and Lean reads the `_` off `hy`. An induction hypothesis with several `∀`
needs one `_` for each. Placeholders: `{α β : Type} (P : α → Prop) (Q : β → Prop) (g : β → α) (x : α) (y : β)`.

| Before | After |
|---|---|
| `hy : Q y ⊢ P x` | `hy : Q y ⊢ P (g y)` |

**R20 · `split at h`** changes the **goal list and the context**: one goal per branch of the `match` in `h`, with an
equation that says which branch was taken. Lean's own names carry a `✝`; `rename_i a ha` renames the last two of
them, in order. Placeholders: `{α : Type} (f : Nat → Option α) (k : Nat) (g : α → Option α) (c : α)`. Before, `h` is
`(match f k with | some a => g a | none => none) = some c`.

| Before | After |
|---|---|
| `⊢ G` | `heq✝ : f k = some a✝, h : g a✝ = some c ⊢ G` |
| | `heq✝ : f k = none, h : none = some c ⊢ G` |

### Worked combinations

**W2: what a successful call tells you.** The fact is `∀ xs ys, dbl xs k = some ys → ys.length = xs.length`, by
induction on the fuel `k`, with the input and the output under `∀`. In the `cons` step, R17 and R18 take the call
apart, and R19 uses `ih` on the inner call:

| Step | State after it |
|---|---|
| start | `h : dbl (x :: xs) (k + 1) = some ys ⊢ ys.length = (x :: xs).length` |
| `simp [dbl, Option.bind_eq_some_iff] at h` | `h : ∃ a, dbl xs k = some a ∧ 2 * x :: a = ys ⊢ ys.length = (x :: xs).length` |
| `obtain ⟨zs, hz, rfl⟩ := h` | `hz : dbl xs k = some zs ⊢ (2 * x :: zs).length = (x :: xs).length` |
| `rw [List.length_cons, List.length_cons]` | `hz : dbl xs k = some zs ⊢ zs.length + 1 = xs.length + 1` |
| `rw [ih _ _ hz]` | no goals |

**W3: a `match` around a call.** From `dblAll xs = some ys`, show that `ys` is not empty. R15 at `h` shows the
`match`, R20 splits it, and R16 finishes each branch:

| Step | State after it |
|---|---|
| start | `h : dblAll xs = some ys ⊢ ys ≠ []` |
| `unfold dblAll at h`, `split at h`, first goal | `heq✝ : dbl xs (xs.length + 1) = some (y✝ :: ys✝), h : some (y✝ :: ys✝) = some ys ⊢ ys ≠ []` |
| second goal | `h : none = some ys ⊢ ys ≠ []` |

---

## Traps

- Induction directly on `parse (print e) = some e` is a dead end. The hypothesis is `parse (print a) = some a`, and
  `rw [iha]` fails with "Did not find an occurrence of the pattern `parse (print a)`": the goal contains
  `parseF … (print a ++ print b)`.
- `intro f r hf` before `induction e` is a dead end too. Then `iha` holds only for that one `f` and that one input,
  and the calls inside `plus` use others. Introduce them inside each case.
- If the general fact starts with `∀ (e : Expr)`, write `intro e` before `induction e`. Without it, Lean does
  induction on the `e` of the theorem, and the goal still begins with `∀ (e : Expr)`.
- `parseF f (…)` does not unfold while the fuel is a variable `f`: `simp only [parseF]` fails with "`simp` made no
  progress". Next to other lemmas it only warns "This simp argument is unused". Split the fuel first (R4).
- `rw [iha f _ (by omega)]` fails with "Did not find an occurrence of the pattern `parseF f (print a ++ ?m)`" when
  the input still reads `print a ++ print b ++ r`. That means `(print a ++ print b) ++ r`. Regroup first (R9).
- The same error comes from `rw [ihb …]` right after `rw [iha …]`. The second call still reads
  `parseF f __x.snd`. Remove the `some` first (R11).
- `omega` does not look inside `(print (a.plus b)).length`: "omega could not prove the goal". Unfold `print` and use
  R8 in the hypothesis first.
- After `have h := key …` with an empty leftover, `h` contains `print e ++ []`. `rw [h]` does not match `print e`
  until you use R14 at `h`.
- `cases h` on an equation whose left side is still a `do` block fails with "Dependent elimination failed: Failed to
  solve equation". Take the block apart with R17 first.
- To test a guess for a general statement, run the function: `#eval parseF 3 [.num 1, .num 2]` shows the tree and the
  leftover.

- In `plus`, `obtain ⟨a, ts₁, ha, b, ts₂, hb, h⟩ := h` has one name too many: the second call's leftover is returned
  unchanged, so it gets no variable (R17). Lean accepts the `obtain` line, and the next one fails with
  "Unknown identifier `hb`".

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove a general fact first | `have key : ∀ …, … := by …` | TACTIC_STATES |
| induction on a tree / on the fuel | `induction e with …` / `induction f with …` | R1, R2 |
| `∀` and premises → context | `intro f r hf` | R3 |
| split the fuel / a list or token | `cases f with …` / `cases ts with …` | R4, R5 |
| one proof for two cases | `\| c₁ … \| c₂ … => …` | R5 |
| impossible hypothesis | `simp [names] at h` | R6 |
| unfold one recursive step | `simp only [f]` | R7 |
| lengths → sums | `simp only [List.length_cons, List.length_append] at h` | R8 |
| regroup `++` to the right | `simp only [List.cons_append, List.append_assoc]` | R9 |
| replace a call by its result | `rw [ih k _ (by omega)]` | R10 |
| `do let a ← some v …` → go on with `v` | `simp only [Option.bind_eq_bind, Option.bind_some]` | R11 |
| linear facts about lengths | `omega` | R12 |
| general fact at chosen values | `have h := key a b (Nat.le_refl _)` | R13 |
| `xs ++ []` → `xs` | `rw [List.append_nil]` | R14 |
| open a wrapper | `unfold f` / `unfold f at h` | R15 |
| `some … = some …`, `none = some …` | `cases h` | R16 |
| a successful `do` block → its steps | `simp [Option.bind_eq_some_iff] at h` | R17 |
| name the parts | `obtain ⟨a, r, ha, rfl⟩ := h` | R18 |
| rewrite with an implication | `rw [ih _ _ hy]` | R19 |
| branches of a `match` in `h` | `split at h`, then `rename_i a ha` | R20 |
