# H130 · Fence before every load makes TSO sequentially consistent: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `{ s with … }`, `inductive` and
`induction … with`. **New here:** two threads with store buffers and fences, an invariant that connects a buffer
with a position in a program, and a simulation in which one machine runs *late*. M214 is the version with one
thread; M212 shows a result that TSO has and SC does not have when there are no fences.

**The two machines.** Each thread of the TSO machine has a *store buffer*: a queue of stores that have run but are
not in memory yet, the oldest at the head. Its own loads look into it first. The other thread sees a store only
after the *drain*.

| Step of thread `t` on TSO | Guard | What it changes |
|---|---|---|
| `st t l v` | the next instruction is `st l v` | `(l, v)` enters `buf t` at the back; `pc t` goes up by 1 |
| `ld t r l` | the next instruction is `ld r l` | register `r` gets `rd mem (buf t) l`; `pc t` goes up by 1 |
| `fence t` | the next instruction is `fence`, and `buf t = []` | `pc t` goes up by 1 |
| `drain t l v rest` | `buf t = (l, v) :: rest` | `(l, v)` goes to memory; `pc t` stays |

Why fences matter: thread 0 runs `st 0 1; ld 0 1`, thread 1 runs `st 1 1; ld 0 0`, and memory is 0 everywhere.
On TSO both stores can wait in their buffers while both loads read 0. On SC the thread that loads last reads 1.
With a fence between the store and the load, each thread's own store is in memory before it loads.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`.
- "closes" means the tactic leaves no goal.
- Some entries use the guide's toys. `Cranks` is a pair of hand cranks: `half i` counts the half turns of crank `i`,
  and `colour` never changes. Its steps `Turn` are `push` (from an even count) and `pull` (from an odd count), and
  each adds one half turn. `Count` is a pair of counters `full` with one step, `Inc.one i`. `shown c` is the counters
  that the cranks `c` stand for: `full i` is `half i / 2`. `Below b c` says that every crank of `c` has made at most
  `b` half turns.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Function.update f t v` | the function `f`, except that its value at `t` is now `v` |
| `(prog t)[i]?` | the instruction at position `i`: `some …`, or `none` if the program is shorter |
| `(s.buf t)[k]? = some (l, v)` | position `k` of the buffer exists and holds the pair `(l, v)`; `k = 0` is the oldest |
| `{ pc := …, mem := …, buf := …, regs := … }.pc u` | the field `pc` of a written-out state, at thread `u`; `simp` evaluates it |
| `pre.concat e` | the list `pre ++ [e]` |
| `e.fst`, `e.snd` | the same as `e.1`, `e.2`: the location and the value of the pair `e` |
| `l_1`, `v_1`, `t_1` | names of bound variables; Lean added `_1` because `l`, `v`, `t` were taken |
| `b✝`, `c✝` | names Lean made up; you cannot type them. `b✝` is the state before the last step |
| `Relation.ReflTransGen r a c` | zero or more `r`-steps lead from `a` to `c` |

---

## Part 1 · `Inv` and `lag`

These two definitions are the main work, and they need no tactic. `Inv prog s` says what holds in every reachable
TSO state. `lag s` is the SC state that `s` stands for. Test your definitions on paper before you prove anything:

- `Inv` must hold at the start, where every buffer is empty and every `pc` is 0.
- A `st` step must not change `lag s`. A `drain` step must change it exactly as an SC `st` does.
- If all buffers are empty, `lag s` must have the `pc`, `mem` and `regs` of `s`.

`Nat` subtraction stops at 0: `2 - 3 = 0`. If your `lag` subtracts, `Inv` must say that the subtraction is exact.

---

## Part 2 · `fenced_empty`

Statement: if thread `t` is at a load, its program is fenced, and `Inv` holds, then its buffer is empty.

**R1 · `obtain ⟨j, hj, hq⟩ := h i hp`** changes the **context**. `h` says "for every `i` with `p i` there is a `j`
with …". You give it `i` and the proof `hp`, and get `j` and its facts. Placeholders: `(p q : Nat → Prop) (i : Nat)`.

| Before | After |
|---|---|
| `h : ∀ (i : ℕ), p i → ∃ j, i = j + 1 ∧ q j, hp : p i ⊢ G` | `j : ℕ, hj : i = j + 1, hq : q j ⊢ G` |

`Fenced` and `Inv` are definitions of this form, and you can apply `hf` and `hi` directly: `hf _ r l h`, `hi t`.

**R2 · `rcases List.eq_nil_or_concat xs with h | ⟨pre, e, h⟩`** changes the **goal list**: `xs` is empty, or it has
a last element `e`. Placeholders: `{α : Type} (xs : List α)`.

| Before | After |
|---|---|
| `⊢ G` | `h : xs = [] ⊢ G` |
| | `pre : List α, e : α, h : xs = pre.concat e ⊢ G` |

**R3 · `simp [h]`** changes the **goal**, or **closes** it: with `h : xs = …`, lengths of `xs` and lookups in `xs`
are evaluated. Placeholders: `{α : Type} (xs pre : List α) (e : α)`.

| Before | After |
|---|---|
| `h : xs = pre.concat e ⊢ P xs.length` | `⊢ P (pre.length + 1)` |
| `h : xs = pre.concat e ⊢ xs[pre.length]? = some e` | closed |

`simp [h] at hlen ⊢` does the same in the hypothesis `hlen` and in the goal. With `h : xs = []`, every lookup in
`xs` is `none`, so a claim about all pairs of an empty buffer closes too.

**R4 · `omega`** **closes** a goal of `+`, `-`, `=`, `≤` on `Nat`, using such facts from the context. Placeholders:
`(a n : Nat)`.

| Before | After |
|---|---|
| `h : n + 1 ≤ a ⊢ a - n = a - (n + 1) + 1` | closed |

Without `h` this is false (take `a = 0`), and `omega` fails. To prove an `∧` whose first part is arithmetic,
write `refine ⟨by omega, ?_⟩`.

**R5 · `cases h`** **closes** any goal if `h` equates two different constructors. Placeholders: `(a : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `h : some a = none ⊢ G` | closed |

---

## Part 3 · `inv_step`

Statement: if `Inv` holds before a TSO step and the programs are fenced, it holds after the step.

**R6 · `cases hs with | push i h => … | pull i h => …`** changes the **goal list**: one goal per rule of the step
relation. The new state is replaced by the state that the rule builds, and the guard `h` enters the context. Name
the rule's own arguments before `h`. In the exercise the cases are `st t l v h`, `ld t r l h`, `fence t h hb` and
`drain t l v rest h`. Placeholders: `(Q : Cranks → Prop) (c c' : Cranks)`.

| Before | After |
|---|---|
| `hs : Turn c c' ⊢ Q c'` | `i : Fin 2, h : c.half i % 2 = 0 ⊢ Q { half := Function.update c.half i (c.half i + 1), colour := c.colour }` |
| | `i : Fin 2, h : c.half i % 2 = 1 ⊢ Q { half := Function.update c.half i (c.half i + 1), colour := c.colour }` |

**R7 · `intro u`** changes the **goal and the context**: it opens a definition that starts with `∀`. Placeholders:
`(b : Nat) (c : Cranks)`, with `Below` from the toys.

| Before | After |
|---|---|
| `⊢ Below b c` | `u : Fin 2 ⊢ c.half u ≤ b` |

**R8 · `by_cases hu : u = i`** changes the **goal list**: the same goal twice. Placeholders: `(u i : Fin 2) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hu : u = i ⊢ G`, `hu : ¬u = i ⊢ G` |

**R9 · `subst hu`** changes the **goal and the context**: with `hu : u = i`, the variable `i` disappears, and `u`
stands in its place everywhere. Placeholders: `(f : Fin 2 → Nat) (u i : Fin 2)`.

| Before | After |
|---|---|
| `hu : u = i, h : f i = 0 ⊢ P (f i)` | `h : f u = 0 ⊢ P (f u)` |

**R10 · `simp`** changes the **goal**: it reads an updated function at the updated place. Placeholders:
`(f : Fin 2 → Nat) (u : Fin 2) (v : Nat)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f u v u)` | `⊢ P v` |

**R11 · `simp [hu]`** changes the **goal**: it reads an updated function at another place. Placeholders:
`(f : Fin 2 → Nat) (u i : Fin 2) (v : Nat)`.

| Before | After |
|---|---|
| `hu : ¬u = i ⊢ P (Function.update f i v u)` | `⊢ P (f u)` |

`simp` needs the fact in the direction "place read ≠ place written". That is why R8 says `u = i` and not `i = u`.

**R12 · `simpa [h] using e`** **closes** the goal if the goal and `e` are the same after `simp [h]`. Placeholders:
`(b : Nat) (f : Fin 2 → Nat) (u i : Fin 2) (v : Nat)`.

| Before | After |
|---|---|
| `hu : ¬u = i, e : f u ≤ b ⊢ Function.update f i v u ≤ b` | closed by `simpa [hu] using e` |

**R13 · `grind`** **closes** goals that follow from the context by case splits, arithmetic and basic facts about
lists. Here it has to find out that position `k` of `xs ++ [x]` is a position of `xs`, or the last one. Placeholders:
`(xs : List Nat) (x k y : Nat) (f : Nat → Nat)`.

| Before | After |
|---|---|
| `h : ∀ (k y : ℕ), xs[k]? = some y → f k = y, hx : f xs.length = x, hk : (xs ++ [x])[k]? = some y ⊢ f k = y` | closed |

`grind` uses `h` only for positions that it meets in the context. If it needs `h` at another position, such as
`k + 1`, add that instance yourself with `have`.

**W1** proves with R6–R11 and R4 that one step keeps `Below`, with a bound that grows by 1. The case `u = i`, after
`subst`, and then after `simp`:

```lean-goal
⊢ { half := Function.update c.half u (c.half u + 1), colour := c.colour }.half u ≤ b + 1
⊢ c.half u ≤ b
```

---

## Part 4 · `sim_step`

Statement: if `Inv` holds in `s` and the programs are fenced, then for each TSO step from `s` to `s'` there is an SC run
of zero or more steps from `lag s` to `lag s'`. A step that is matched by zero steps is called a *stutter*.

**R14 · `convert e using 1`** changes the **goal**: `e` proves almost the goal, and what remains is the equation
between the parts that differ, the goal's side first. Placeholders:
`{α : Type} (R : α → α → Prop) (a b b' : α)`.

| Before | After |
|---|---|
| `e : R a b' ⊢ R a b` | `⊢ b = b'` |

`using 1` tells Lean to compare the arguments of `R` and to stop there.

**R15 · `Relation.ReflTransGen.refl`** **closes** a run of zero steps. Where the goal is a run already, `.refl` is
enough. The two states must be equal by computation. Placeholders: `(n : Nat)`.

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen Inc { full := fun x => n, colour := 3 } { full := fun x => n - 0, colour := 1 + 2 }` | closed by `exact .refl` |

**R16 · `Relation.ReflTransGen.single h`** is a run of one step, and **`hr.trans hr'`** puts two runs in a row.
Placeholders: `{α : Type} (r : α → α → Prop) (a b c : α)`.

| Before | After |
|---|---|
| `h : r a b ⊢ Relation.ReflTransGen r a b` | closed by `exact Relation.ReflTransGen.single h` |
| `hr : Relation.ReflTransGen r a b ⊢ Relation.ReflTransGen r a c` | `⊢ Relation.ReflTransGen r b c` (after `refine hr.trans ?_`) |

**R17 · `simp only [d, S.mk.injEq, and_true]`** changes the **goal**: it unfolds `d`, and an equation of two states
becomes one equation per field, joined by `∧`. `S.mk.injEq` exists for every structure `S`. A field that agrees
already becomes `True`. `and_true` removes it at the end, and `true_and` removes it at the front or in the middle: `∧`
nests to the right, so `A ∧ True ∧ B` is `A ∧ (True ∧ B)`. Placeholders: `(c : Cranks) (f : Fin 2 → Nat) (A B : Prop)`,
with `shown` from the toys.

| Before | After |
|---|---|
| `⊢ shown c = { full := f, colour := c.colour }` | `⊢ (fun i => c.half i / 2) = f` |
| `⊢ A ∧ True ∧ B` | `⊢ A ∧ B` (with `true_and`; `and_true` changes nothing here) |

In the exercise the fields come in the order `pc`, `mem`, `regs`. In `ld` only `mem` is trivial, and it is in the middle.

**R18 · `funext u`** changes the **goal and the context**: two functions are equal if they agree at every `u`.
Placeholders: `(f k : Fin 2 → Nat)`.

| Before | After |
|---|---|
| `⊢ f = k` | `u : Fin 2 ⊢ f u = k u` |

**W2** matches the steps of the cranks with steps of the counters. `push` is a stutter. After R14 with zero steps,
after R17, and after R18:

```lean-goal
⊢ shown { half := Function.update c.half i (c.half i + 1), colour := c.colour } = shown c
⊢ (fun i_1 => Function.update c.half i (c.half i + 1) i_1 / 2) = fun i => c.half i / 2
⊢ Function.update c.half i (c.half i + 1) u / 2 = c.half u / 2
```

`pull` is one step. After R14 with `Relation.ReflTransGen.single (Inc.one i)`, after R17, and after R18:

```lean-goal
⊢ shown { half := Function.update c.half i (c.half i + 1), colour := c.colour } = { full := Function.update (shown c).full i ((shown c).full i + 1), colour := (shown c).colour }
⊢ (fun i_1 => Function.update c.half i (c.half i + 1) i_1 / 2) = Function.update (fun i => c.half i / 2) i (c.half i / 2 + 1)
⊢ Function.update c.half i (c.half i + 1) u / 2 = Function.update (fun i => c.half i / 2) i (c.half i / 2 + 1) u
```

Then R8 splits on `u = i`. The case `u = i` is R9, R10 and arithmetic (R4), and the other case is R11.

---

## Part 5 · `fenced_tso_sc`

Statement: take fenced programs, a start memory `m`, and a state `s` that the TSO machine can reach and in which both
buffers are empty. Then the SC machine can reach the state with the same `pc`, `mem` and `regs`.

**R19 · `clear _h`, then `induction hrun with | refl => … | tail _ hs ih => …`.** `clear` changes the **context**: a
hypothesis is gone. `induction` changes the **goal list**: `refl` is the run of zero steps, so its goal is about the
start `a`. `tail` is a run to some `b✝` and then one step `hs`. Its goal is about `c✝`, and `ih` is the same statement
for `b✝`. Placeholders: `{α : Type} (r : α → α → Prop) (Q D : α → Prop) (a c : α)`.

| Before | After |
|---|---|
| `hrun : Relation.ReflTransGen r a c, _h : D c ⊢ Q c` | `hrun : Relation.ReflTransGen r a c ⊢ Q c` (after `clear _h`) |
| `hrun : Relation.ReflTransGen r a c ⊢ Q c` | `⊢ Q a` (case `refl`) |
| | `hs : r b✝ c✝, ih : Q b✝ ⊢ Q c✝` (case `tail`) |

If a hypothesis `h : D c` about the last state is still there, `ih` gets it as a condition:

| Before | After, case `tail` |
|---|---|
| `hrun : Relation.ReflTransGen r a c, h : D c ⊢ Q c` | `ih : D b✝ → Q b✝, h : D c✝ ⊢ Q c✝` |

In the exercise `D` is "all buffers are empty". That is false in the middle of a run, so such an `ih` is useless.

**W3** carries an invariant `I` and a run of the other machine along together. The step fact needs `I` before the step.
Case `tail`: `ih` taken apart, then R16:

```lean-goal
⊢ I c ∧ Relation.ReflTransGen q (f a) (f c)
⊢ Relation.ReflTransGen q (f a) (f c)
⊢ Relation.ReflTransGen q (f b) (f c)
```

## Traps

- **Writing the buffers out does not work.** For one thread (M214) the SC memory is the TSO memory with the buffer
  written out. With two threads, a load of thread 1 reads memory without the buffer of thread 0. In `ld`, you
  would have to prove that `s.mem l` equals the memory with the other thread's buffer written out, and that is false.
- Without role a in `Inv`, `omega` fails in `fenced_empty` and in case `drain` of `sim_step` with "omega could not
  prove the goal": `Nat` subtraction stops at 0.
- In `drain` of `sim_step`, `simp [h]` in the goal alone is not enough. `omega` then fails, because the length in
  `hlen` is still `(s.buf u).length`. Write `simp [h] at hlen ⊢`.
- In `drain` of `inv_step`, `grind` fails without the instance of role b at position `k + 1`.
- After `intro u` in `inv_step`, the goal prints the whole new state several times. Do not read it: split on `u = t`
  and simplify first. `omega` before `simp` fails, because it does not look into `Function.update`.
- In `ld` of `sim_step`, `simpa [lag] using h` without the fact that the buffer is empty fails with "Type mismatch:
  After simplification, term `h`". The SC machine would be at an older instruction.
- `exact Relation.ReflTransGen.single …` in place of `convert` fails with "Application type mismatch": the end states
  are equal, but not by computation.
- `convert` without `using 1` goes too far. It compares the states field by field and leaves false goals such as
  `Function.update s.pc t (s.pc t + 1) = s.pc`.
- If you do not `clear hdone` before the induction, `obtain ⟨hi, hr⟩ := ih` fails with "Tactic `rcases` failed" and
  "is not an inductive datatype": `ih` starts with `(∀ (t : Fin 2), b✝.buf t = []) →`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use `Fenced` at a load | `obtain ⟨j, hj, hfence⟩ := hf _ r l h` | R1 |
| the two parts of `Inv` for a thread | `obtain ⟨hlen, hwin⟩ := hi t` | R1 |
| is the buffer empty, or what is its newest pair? | `rcases List.eq_nil_or_concat (s.buf t) with hb \| ⟨pre, e, hb⟩` | R2 |
| lengths and lookups in a known buffer | `simp [hb]`; for a hypothesis and the goal together, see the form under R3 | R3 |
| arithmetic on positions | `omega` | R4 |
| `some .fence = some (.st …)` | `cases hlast` | R5 |
| one goal per kind of step | `cases hs with \| st t l v h => … \| ld t r l h => … \| fence t h hb => … \| drain t l v rest h => …` | R6 |
| fix a thread | `intro u`; for functions `funext u` | R7, R18 |
| did this thread take the step? | `by_cases hu : u = t` | R8 |
| yes | `subst hu`, then `simp` | R9, R10 |
| no | `simp [hu]`, or `simpa [hu] using hi u` | R11, R12 |
| lookups in `buf ++ [(l, v)]` | `grind` | R13 |
| give a run, prove the end states equal later | `convert … using 1` | R14 |
| zero steps, one step, two runs in a row | `.refl`, `.single h`, `hr.trans hr'` | R15, R16 |
| equation of states → equation of `pc` | `simp only [lag, SC.mk.injEq, and_true]` (in `ld`: `true_and`, because the trivial field `mem` is in the middle) | R17 |
| a fact about every run | `clear hdone`, then `induction hrun with \| refl => … \| tail _ hs ih => …` | R19 |
| see the state | infoview | |
