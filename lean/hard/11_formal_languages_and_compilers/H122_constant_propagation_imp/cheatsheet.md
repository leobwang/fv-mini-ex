# H122 · Constant propagation for IMP with loops: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M202 (constant propagation through straight-line code) is the
warm-up: milestones 1 and 2 reuse its ideas. H021 introduces IMP and its big-step semantics. The parts you need
are repeated here. **New here:** *big-step semantics*, a relation between a command, a start state and an
end state that is defined by rules; induction on such a run; and a pass that has to treat loops, for which it
erases (*kills*) the entries that a round may change. Core Lean only, no Mathlib.

**What the pass does to a loop.** Suppose the table knows `x0 = 2` and `x1 = 0` before
`while x1 ≤ x0 + 3 do x1 := x1 + x0`.

| Step | Result | Why |
|---|---|---|
| `assigned c` | `[1]` | the body assigns only `x1` |
| `kill [1] env` | knows `x0 = 2` | `x1 = 0` holds before the first round only |
| new guard and body, with this table | `while x1 ≤ 5 do x1 := x1 + 2` | `x0` is 2 in every round |
| table after the loop | knows `x0 = 2` | the same table; it says nothing about `x1` |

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
`Climb n m`, "from `n` you can get to `m` by adding even numbers", a relation with the three rules `stay`, `hop`
and `join`; `runSum b t`, a pair: the tree `t` with running sums at its leaves, and the last sum.

## Reading the goals

| You see | It means |
|---|---|
| `State` | `Nat → Int`: the variable number `x` holds `s x` |
| `aeval s a`, `beval s b` | the value of the expression `a`, of the condition `b`, in the state `s` |
| `decide p` | the `Bool` that is `true` when `p` holds and `false` when not |
| `!u`, `u && v` | "not" and "and" on `Bool` |
| `update s x v` | the state `s` with `x` now holding `v` |
| `BigStep c s t` | the command `c`, started in `s`, ends in `t` |
| `c1.seq c2`, `Com.ite b c1 c2`, `Com.while b c` | `c1; c2`, `if b then c1 else c2`, `while b do c` |
| `env x = some n`, `env x = none` | the table says that `x` holds `n`; the table says nothing about `x` |
| `Agree env s` | every entry of the table `env` is right in the state `s` |
| `simpA env a`, `simpB env b` | the simplified expression and condition |
| `constOf e` | `some n` if `e` is the constant `n`, otherwise `none` |
| `setEnv env x o` | the table `env` with the entry of `x` replaced by `o`; `o = none` erases it |
| `assigned c` | the list of variables that `c` assigns somewhere |
| `kill xs env` | the table `env` without the entries of the variables in `xs` |
| `join e1 e2` | the entries on which both tables agree |
| `(cpc env c).fst`, `(cpc env c).snd` | the new command and the new table; you can type `.1` and `.2` |
| `¬x ∈ xs` | how Lean prints `x ∉ xs` here |
| `n✝`, `s'✝`, `a✝` | names made by Lean, which you cannot type (R4, R17) |

---

## Part 1 · `simp_sound` (milestone 1)

Statement: if the table is right about `s`, then simplifying changes neither the value of an expression nor the
truth value of a condition in `s`.

**R1 · `induction t with | leaf n => … | node l r ihl ihr => …`** changes the **goal list**: one goal per
constructor, and an induction hypothesis for every argument that is itself a `Tree`. For `AExp` the cases are
`num n`, `var x`, `plus a b iha ihb`, `times a b iha ihb`. For `BExp` they are `tt`, `ff`, `le a b`, `not b ih`,
`and b1 b2 ih1 ih2`; `le` has no induction hypothesis, because its arguments are `AExp`s. Placeholders:
`(P : Tree → Prop) (t : Tree)`.

| Before | After |
|---|---|
| `t : Tree ⊢ P t` | `n : Nat ⊢ P (Tree.leaf n)`, `l r : Tree, ihl : P l, ihr : P r ⊢ P (l.node r)` |

**R2 · `rfl`** **closes** an equation whose two sides compute to the same term. The definitions are unfolded on
constructors by themselves. Placeholders: `(m n : Nat)`.

| Before | After |
|---|---|
| `⊢ tot ((Tree.leaf m).node (Tree.leaf n)) = tot (Tree.leaf m) + tot (Tree.leaf n)` | no goals |

**R3 · `simp only [f]`** changes the **goal**: `f` applied to a constructor becomes the right side of `f`'s
equation. With `at h ⊢` it works in the hypothesis `h` and in the goal (`⊢`, typed `\|-`), and you can add an
equation to rewrite with, as in `simp only [tot, ha (tot l)] at h ⊢`. Placeholders: `(l r : Tree)`, and in the second row
`(ha : ∀ m n : Nat, m + n = n + m)`.

| Step | Before | After |
|---|---|---|
| `simp only [tot]` | `⊢ P (tot (l.node r))` | `⊢ P (tot l + tot r)` |
| the same with `ha (tot l)`, in `h` and in the goal | `h : P (tot (l.node r)) ⊢ Q (tot (l.node r))` | `h : P (tot r + tot l) ⊢ Q (tot r + tot l)` |

**R4 · `split`** changes the **goal list and the context**: a `match` in the goal gives one goal per arm, and
each goal gains the equation that says which arm was taken. Start the goal with `· next n hn => …` to name the
new variables and hypotheses, oldest first. Placeholders: `(g : Nat → Option Nat) (k d : Nat) (f : Nat → Nat)`.

| Before | After |
|---|---|
| `⊢ P (match g k with \| some n => f n \| none => d)` | `n✝ : Nat, heq✝ : g k = some n✝ ⊢ P (f n✝)`, `heq✝ : g k = none ⊢ P d` |

**R5 · `exact h k hk`** **closes** the goal with a fact of the form `∀ k, Q k → …`. Such a fact is a function: give
it the variable, then a proof of the premise. `Agree env s` is such a fact, with a variable, a number and an
entry. If the equation comes out the wrong way round, add `.symm`. Placeholders:
`(Q : Nat → Prop) (f g : Nat → Nat)`.

| Before | After |
|---|---|
| `h : ∀ (k : Nat), Q k → f k = g k, hk : Q k ⊢ g k = f k` | no goals |

**R6 · `rw [← h]`** changes the **goal**: the right side of the equation `h` is replaced by its left side. Use it
when the goal holds the simple form and you need the complicated one. For a fact `h : ∀ k, …` write
`rw [← h k]`. Placeholders: `(l : Tree)`.

| Before | After |
|---|---|
| `h : tot (mirror l) = tot l ⊢ P (tot l)` | `⊢ P (tot (mirror l))` |

**R7 · `split` with two arguments and a catch-all arm** changes the **goal list and the context**. The first arm
gives one equation per argument: `· next m n hm hn => …`. The catch-all arm says only that the first arm does
not apply. Placeholders: `(g : Nat → Option Nat) (j k d : Nat) (f : Nat → Nat → Nat)`.

| Before | After |
|---|---|
| `⊢ P (match g j, g k with \| some m, some n => f m n \| x, x_1 => d)` | `heq✝¹ : g j = some m✝, heq✝ : g k = some n✝ ⊢ P (f m✝ n✝)`, `x✝ : ∀ (m n : Nat), g j = some m → g k = some n → False ⊢ P d` |

**R8 · `split`** on an `if` changes the **goal list and the context**: one goal with the condition, one with its
negation. Name it with `· next h => …`. Placeholders: `{α : Type} (m n : Nat) (a b : α) (P : α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (if m < n then a else b)` | `h✝ : m < n ⊢ P a`, `h✝ : ¬m < n ⊢ P b` |

**R9 · `decide_eq_true`, `decide_eq_false`** **close** an equation about `decide`. The lemmas are
`decide_eq_true : p → decide p = true` and `decide_eq_false : ¬p → decide p = false`. If `decide` stands on the
right, add `.symm`: `exact (decide_eq_true h).symm`. Placeholders: `(m n : Nat)`.

| Before | After |
|---|---|
| `h : m < n ⊢ true = decide (m < n)` | no goals |
| `h : ¬m < n ⊢ false = decide (m < n)` | no goals |

`exact` compares up to computation, so the constant may also be a function applied to a constructor. In
`simp_sound`, case `le`, the left side is `beval s BExp.tt` or `beval s BExp.ff`, and
`exact (decide_eq_true h).symm` or `exact (decide_eq_false h).symm` closes the goal as it is. To see `true` or `false`
first, use `simp only [beval]` (R3).

### Worked combination (W1, on objects that are not the exercise's)

**W1: rewrite the right side towards the left.** `tot (mirror t) = tot t` by R1. In the `node` case (shown again
on its own in the guide), R3 unfolds both sides, and then R6 is used with both induction hypotheses:

```lean-goal
⊢ tot (mirror r) + tot (mirror l) = tot l + tot r
⊢ tot (mirror r) + tot (mirror l) = tot (mirror l) + tot (mirror r)
```

---

## Part 2 · `agree_set` (milestone 2)

Statement: after `x := a` the table of `cpc` is right about the new state.

**R10 · `intro j`** changes the **goal and the context**. The goal is a name whose definition is a `∀`; `intro`
looks through the definition by itself. It can introduce the premises in the same step: `intro y n hy`.
Placeholders: `(f : Nat → Nat) (b : Nat)`.

| Before | After |
|---|---|
| `⊢ AllLe f b` | `j : Nat ⊢ f j ≤ b` |

**R11 · `by_cases hjk : j = k`** changes the **goal list**: the same goal twice, once with `hjk : j = k` and once
with `hjk : ¬j = k`. It works for membership in a list too: `by_cases hk : k ∈ l`. Placeholders:
`(P : Nat → Nat → Prop) (j k : Nat)`.

| Before | After |
|---|---|
| `⊢ P j k` | `hjk : j = k ⊢ P j k`, `hjk : ¬j = k ⊢ P j k` |

**R12 · `simp only [f, if_pos h] at hv ⊢`** changes the **context and the goal**: it unfolds `f` in the hypothesis
`hv` and in the goal, then keeps the `then` branch. The lemma is `if_pos : c → (if c then t else e) = t`.
Placeholders: `(f : Nat → Nat) (j k v : Nat) (hjk : j = k)`.

| Before | After |
|---|---|
| `hv : bump f k j = v ⊢ P (bump f k j)` | `hv : f j + 1 = v ⊢ P (f j + 1)` |

**R13 · `simp only [f, if_neg h] at hv ⊢`** changes the **context and the goal** in the same way and keeps the
`else` branch. The lemma is `if_neg : ¬c → (if c then t else e) = e`. Placeholders: as in R12, with
`(hjk : ¬j = k)`.

| Before | After |
|---|---|
| `hv : bump f k j = v ⊢ P (bump f k j)` | `hv : f j = v ⊢ P (f j)` |

**R14 · `unfold f at h`, then `split at h`** change the **context**, then the **goal list**. `unfold` shows the
`match` inside `f`, although the argument is not a constructor. `split at h` gives one goal per arm, in which `h`
holds the result of that arm. Placeholders: `(g : Nat → Option Nat) (j k v : Nat)`.

| Before | After `unfold addO at h` | After `split at h` |
|---|---|---|
| `h : addO (g j) (g k) = some v ⊢ G` | `h : (match g j, g k with \| some m, some n => some (m + n) \| x, x_1 => none) = some v`, goal `⊢ G` | `heq✝¹ : g j = some m✝, heq✝ : g k = some n✝, h : some (m✝ + n✝) = some v ⊢ G`, `h : none = some v ⊢ G` |

**R15 · `exact Option.some.inj h`** **closes** `a = b`. The lemma is `Option.some.inj : some a = some b → a = b`.
Placeholders: `(a b : Nat)`.

| Before | After |
|---|---|
| `h : some a = some b ⊢ a = b` | no goals |

**R16 · `contradiction`** **closes** any goal when a hypothesis is impossible, here because `none` and `some v` are
different constructors. Placeholders: `(v : Nat)`.

| Before | After |
|---|---|
| `h : none = some v ⊢ G` | no goals |

### Worked combinations (W2 and W3, on objects that are not the exercise's)

**W2: one changed point.** If all values of `f` are at most `b`, then all values of `bump f k` are at most
`b + 1`. R10 takes one point `j` and R11 asks whether it is the changed one. Then R12 and R13 evaluate `bump`:

```lean-goal
⊢ bump f k j ≤ b + 1
⊢ f j + 1 ≤ b + 1
⊢ f j ≤ b + 1
```

**W3: what a result says about the arguments.** From `h : addO (g j) (g k) = some v` it follows that both
arguments are present and add up to `v`: R14, then R15 in the first arm and R16 in the second.

---

## Part 3 · `frame` (milestone 3)

Statement: if `c` runs from `s` to `t`, then every variable that is not in `assigned c` has the same value in `s`
and in `t`.

**R17 · `induction h with | stay => … | @hop n d m hd h ih => … | …`** for `h : Climb a b` changes the **goal
list**: one goal per rule, with an induction hypothesis for every premise that is itself a `Climb`. After a plain
rule name (`| hop hd h ih => …`) you name the premises and the hypotheses; the variables of the rule get names
like `n✝`. Write `@` before the rule to name its variables too, all of them, in the order of the definition.
For the unnamed rest use `_`. Placeholders: `(P : Nat → Nat → Prop) {a b : Nat}`.

| Before | Case hop | Case join |
|---|---|---|
| `h : Climb a b ⊢ P a b` | `hd : d % 2 = 0, h : Climb (n + d) m, ih : P (n + d) m ⊢ P n m` | `h1 : Climb n m, h2 : Climb m k, ih1 : P n m, ih2 : P m k ⊢ P n k` |

**R18 · `simp only [List.mem_append, not_or] at h`** changes the **context**: "not in the joined list" becomes two
facts, `h.1` and `h.2`. The lemmas are `List.mem_append : a ∈ s ++ t ↔ a ∈ s ∨ a ∈ t` and
`not_or : ¬(p ∨ q) ↔ ¬p ∧ ¬q`. If the list is hidden in a definition `f`, add `f` in front. Placeholders:
`(k : Nat) (l₁ l₂ : List Nat)`.

| Before | After |
|---|---|
| `h : ¬k ∈ l₁ ++ l₂ ⊢ G` | `h : ¬k ∈ l₁ ∧ ¬k ∈ l₂ ⊢ G` |

**R19 · `simp only [List.mem_singleton] at h`** changes the **context**: membership in a list with one element
becomes an equation, here below a `¬`. The lemma is `List.mem_singleton : a ∈ [b] ↔ a = b`. Placeholders:
`(j k : Nat)`.

| Before | After |
|---|---|
| `h : ¬k ∈ [j] ⊢ G` | `h : ¬k = j ⊢ G` |

**R20 · `rw [h k hk]`** changes the **goal**, with an equation that has a premise: `h k hk` is the equation for
this `k`. Two such steps in a row: `rw [h2 k hk2, h1 k hk1]`. Placeholders:
`(Q : Nat → Prop) (f g : Nat → Nat) (k : Nat)`.

| Before | After |
|---|---|
| `h : ∀ (k : Nat), Q k → f k = g k, hk : Q k ⊢ P (f k)` | `⊢ P (g k)` |

### Worked combination (W4, on objects that are not the exercise's)

**W4: a fact about every `Climb`.** `Climb a b → a ≤ b` by R17. `stay` is `n ≤ n`. In `hop` the hypothesis says
`n + d ≤ m`. In `join` the two hypotheses are put one after the other.

---

## Part 4 · `agree_kill` (milestone 4)

Statement: if `env` is right about `s`, and `t` has the same values as `s` outside the list `xs`, then `kill xs env`
is right about `t`. It uses only entries from above: R10 to open `Agree`, R11 with `x ∈ xs`, then R12 and
R16 in one case, and R13, R20 and R5 in the other. With `t := s` the second hypothesis is
`fun _ _ => rfl`.

---

## Part 5 · `agree_join` (milestone 5)

Statement: if one of the two tables is right about `s`, no matter which, then `join e1 e2` is right about `s`.

**R21 · `cases h with | inl a => … | inr b => …`** for `h : A ∨ B` changes the **goal list**: the same goal twice,
once with a proof of `A` and once with a proof of `B`. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B ⊢ G` | `a : A ⊢ G`, `b : B ⊢ G` |

**R22 · `rw [h] at hv`** changes the **context**: the left side of `h` is replaced by its right side in the
hypothesis `hv`. Placeholders: `(f g : Nat → Option Nat) (k v : Nat)`.

| Before | After |
|---|---|
| `h : f k = g k, hv : f k = some v ⊢ G` | `hv : g k = some v ⊢ G` |

---

## Part 6 · `cpc_sound`

Statement: if `c` runs from `s` to `t` and the table `env` is right about `s`, then the command `(cpc env c).1` runs
from `s` to `t` too, and the table `(cpc env c).2` is right about `t`. A command that runs forever has no `t`, so the
theorem says nothing about it.

**R23 · `funext k`** changes the **goal**: two functions are equal if they have the same value at every `k`. Tables
are functions, so this proves that two tables are equal. Placeholders: `{α β : Type} (f g : α → β)`.

| Before | After |
|---|---|
| `⊢ f = g` | `k : α ⊢ f k = g k` |

**R24 · `induction h generalizing b with …`** for `h : Climb x y` changes the **goal list** as R17 does. `b`, and every
hypothesis about `b`, goes into the induction hypotheses, so each of them can be used at any `b` for which the
hypothesis about `b` holds. Placeholders: `(P Q : Nat → Nat → Prop) {x y : Nat} (b : Nat)`.

| Before | Case hop | Case join |
|---|---|---|
| `h : Climb x y, hb : Q b x ⊢ P b y` | `ih : ∀ (b : Nat), Q b (n + d) → P b m, b : Nat, hb : Q b n ⊢ P b m` | `ih1 : ∀ (b : Nat), Q b n → P b m, ih2 : ∀ (b : Nat), Q b m → P b k, b : Nat, hb : Q b n ⊢ P b k` |

**R25 · `rw [h.2]`** changes the **goal**, with one half of an `∧` whose halves are `∀` facts. Lean finds `k`. For the
first half write `h.1`, or `h.1 k` to say which `k`. Right to left it is `rw [← h.1 k]`. Placeholders:
`(e f g : Nat → Nat) (k : Nat)`.

| Before | After |
|---|---|
| `h : (∀ (k : Nat), e k = k) ∧ ∀ (k : Nat), f k = g k ⊢ P (f k)` | `⊢ P (g k)` |

**R26 · `refine ⟨.hop ?_ h, hq⟩`** changes the **goal**: it builds a proof of `Climb n m ∧ Q`. The first half uses the
rule `hop`, and the premise you wrote as `?_` is the new goal. `.hop` is short for `Climb.hop`. If you have all
parts, use `exact` without `?_`. Placeholders: `(n d m : Nat) (Q : Prop)`.

| Before | After |
|---|---|
| `h : Climb (n + d) m, hq : Q ⊢ Climb n m ∧ Q` | `⊢ d % 2 = 0` |

**R27 · `have ⟨r, a⟩ := ih _ hb`** changes the **context**: it uses the hypothesis `ih` at one `b` and names the two
halves of the result. For `_` Lean finds the `b` from `hb`. Placeholders: `(P Q R : Nat → Prop) (c : Nat)`.

| Before | After |
|---|---|
| `ih : ∀ (b : Nat), Q b → P b ∧ R b, hb : Q (c + 1) ⊢ G` | `r : P (c + 1), a : R (c + 1) ⊢ G` |

**R28 · `.inl a`, `.inr b`** are proofs of `A ∨ B`, from `a : A` or from `b : B`. They can be written directly as the
argument of a lemma: `exact h (.inl a)`. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B → G, a : A ⊢ G` | no goals |

### Worked combinations (W5 and W6, on objects that are not the exercise's)

**W5: the same climb, started 10 higher.** If `Climb x y` and `b = x + 10`, then `Climb b (y + 10)`. The induction
is on the climb, for every `b` (R24). In `hop` the hypothesis is used at `b + d`, in `join` the second one
is used at `m + 10`. The new climb is built with the rule of the same name (R26).

**W6: a function that returns a pair.** `(runSum b t).2 = b + tot t`, by R1 generalizing `b`. On `node l r`, the
second component of the left result is the start value for the right one. In the `node` case (shown again on its
own in the guide), R3 unfolds, and then each hypothesis is used at another start value:

```lean-goal
⊢ (runSum (runSum b l).snd r).snd = b + (tot l + tot r)
⊢ (runSum b l).snd + tot r = b + (tot l + tot r)
⊢ b + tot l + tot r = b + (tot l + tot r)
```

---

## Traps

- `induction h with` without `generalizing env` is a dead end in `cpc_sound`. In the case `seq` the second hypothesis is
  `Agree env s' → …`, but the second command starts with the table `(cpc env c1).2`. Then `ih2 a1` fails with
  "Application type mismatch: The argument `a1` has type `Agree (cpc env c1✝).snd s'✝` but is expected to have
  type `Agree env s'✝`".
- Induction on the command `c` is not enough for loops, in `frame` and in `cpc_sound`. In the case `while` the hypothesis is
  about the body only, and the rest of the run is again the whole loop: `ih h2` fails, because `h2` has type
  `BigStep (Com.while b c) s'✝ t` and `BigStep c …` is expected. You would need a second induction, on the run, inside
  that case. Do the whole induction on the run (R17).
- A pass that simplifies the guard with the table from before the loop is wrong. After `x0 := 0` it turns
  `while x0 ≤ 3 do x0 := x0 + 1` into `while true do x0 := x0 + 1`, which never ends. That is why `cpc` erases the
  entries of `assigned c` first. In the proof, `ih2 env hA` fails for the same reason: `hA` has type `Agree env s`, but
  `Agree env s'` is expected, and that can be false.
- In `whileT`, the first hypothesis also gives a table that is right about `s'`: `(cpc (kill (assigned c) env) c).2`. With it
  the second hypothesis applies, but its run is about a loop simplified with that other table, and
  `.whileT` does not accept it as it stands ("Application type mismatch: The argument `r2`"). This is not a dead end, but
  you need one more induction. Prove that `cpc` changes the table only at variables of `assigned c`; then erasing them
  again gives `kill (assigned c) env` back. That route uses neither `frame` nor h1. The skeleton takes the other one:
  `kill (assigned c) env` itself at `s'` (step h1).
- For h1, `agree_kill hA (fun _ _ => rfl)` fails with "Type mismatch": `rfl` cannot prove `s' x = s x`. The two states are
  different; a milestone says where they are equal.
- Without your own lemma, `r2` is about `kill (assigned c) (kill (assigned c) env)`, and `.whileT` answers with
  "Application type mismatch: The argument `r2`". The two tables are equal, but not by computation: on the
  equation, `by rfl` fails with "The left-hand side `kill xs (kill xs env)` is not definitionally equal to the
  right-hand side `kill xs env`", and `rfl` as a term (`:= rfl`) with "Type mismatch". Use R23.
- The hole of `cpc_sound` has no `by`. Tactics written directly after `:=` fail with "Unknown identifier `induction`".
  Write `by` first.
- `rw` with that lemma before `cpc` is unfolded fails with "Did not find an occurrence of the pattern
  `kill ?xs (kill ?xs ?env)`". Unfold first, or do both in one `simp only`.
- `.iteT hb r` fails: `hb` is about `b`, and the new command has the guard `simpB env b`. Leave a hole for the guard
  (R26) and rewrite there (R25).
- In the case `assign`, `.assign` fails as long as the goal says `update s x (aeval s a)`: the rule gives the value of the
  *new* expression, `aeval s (simpA env a)`. If you rewrite before you split the `∧`, the rewriting also changes the
  half about the table, and milestone 2 no longer fits ("Type mismatch"). Split first.
- `have h0 := agree_kill hA (fun _ _ => rfl)` without a type fails with "don't know how to synthesize implicit argument
  `xs`". Write the statement: `have h0 : Agree (kill (assigned c) env) s := …`. For that you need the name `c`, so
  start the case with `| @whileF b c s hb` (R17).
- In `frame`, case `seq`, `rw [ih1 …]` first fails with "Did not find an occurrence of the pattern `s'✝ x`". The goal starts
  at the end state, so use `ih2` first. `ih2 x hx` with the unsplit `hx` is a type mismatch (R18).
- In `simp_sound`, case `le`, `rfl` does not close the arm with two constants: "The left-hand side
  `beval s (if m ≤ n then BExp.tt else BExp.ff)` is not definitionally equal to the right-hand side". Nothing is known
  about `m ≤ n` yet. Split the `if` (R8).
- In the cases `plus`, `times` and `le`, rewriting from left to right (`rw [hA a]`) fails with "Did not find an
  occurrence of the pattern `aeval s (simpA env a)`": the goal has a `match` there. Rewrite the right side (R6).
- In `agree_join`, second case, `exact h2 x n hx` is a type mismatch: `hx` is about `e1 x`. Use R22 first.
- **Banned:** `grind`, `try?` and `simp_all`. Each of them proves some of the helpers without showing why they hold:
  `induction h <;> grind [assigned, update]` closes `frame`, `simp_all [Agree, kill]` closes `agree_kill`, and
  `grind [Agree, join]` closes `agree_join`. None of the three closes `cpc_sound`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on an expression | `induction a with \| num n => … \| var x => … \| plus a b iha ihb => … \| times a b iha ihb => …` | R1 |
| both sides compute to the same | `rfl` | R2 |
| `f` on a constructor → its equation | `simp only [f]`, `simp only [f, lemma] at h` | R3 |
| `match` in the goal → one goal per arm | `split`, then `· next n hn => …` | R4, R7 |
| `if` in the goal → two goals | `split`, then `· next h => …` | R8 |
| use `h : ∀ k, Q k → …` | `exact h k hk`, `rw [h k hk]` | R5, R20 |
| right side of `h` → left side | `rw [← h]` | R6 |
| `true = decide p`, `false = decide p` | `(decide_eq_true h).symm`, `(decide_eq_false h).symm` | R9 |
| open a definition that is a `∀` | `intro y n hy` | R10 |
| is it the changed variable? was it erased? | `by_cases hyx : y = x`, `by_cases hxs : x ∈ xs` | R11 |
| unfold and take the `then` or the `else` branch | `simp only [f, if_pos h] at hy`, `simp only [f, if_neg h] at hy` | R12, R13 |
| `match` hidden in a hypothesis | `unfold f at h`, `split at h` | R14 |
| `some a = some b` → `a = b` | `Option.some.inj h` | R15 |
| `none = some v` in the context | `contradiction` | R16 |
| induction on a run | `induction h with \| skip => … \| @whileT b c s s' s'' hb hc h ih1 ih2 => …` | R17 |
| the same, for every table | `induction h generalizing env with …` | R24 |
| `x ∉ l₁ ++ l₂` → two facts | `simp only [f, List.mem_append, not_or] at hx` | R18 |
| `x ∉ [y]` → `¬x = y` | `simp only [f, List.mem_singleton] at hx` | R19 |
| use an `∨` | `cases h with \| inl h1 => … \| inr h2 => …` | R21 |
| rewrite in a hypothesis | `rw [he] at hx` | R22 |
| two tables are equal | `funext x` | R23 |
| rewrite with one half of an `∧` | `rw [h.2]`, `rw [← h.1 a]` | R25 |
| build a run, one premise left | `refine ⟨.iteT ?_ r, …⟩` | R26 |
| both halves of a hypothesis at another table | `have ⟨r, a⟩ := ih _ h` | R27 |
| prove an `∨` as an argument | `.inl a`, `.inr a` | R28 |
| see the state | infoview | |
