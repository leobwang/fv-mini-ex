# M360 · TLB shootdown keeps every CPU coherent: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `structure`, `{ s with … }`, `inductive`, `Option`.
**New here:** a kernel as an inductive step relation, an invariant proved over all runs
(`Relation.ReflTransGen`), Mathlib's `Function.update`, and a run given as one term.

**The model.** A *TLB* (translation lookaside buffer) is a CPU's private cache of page-table entries. The CPU uses a
cached entry without checking the page table, so the kernel must remove stale entries itself. The guards are the
hypotheses of the constructors.

| Step | Guard | What changes |
|---|---|---|
| `map v f` | page `v` is unmapped (`h`), no page has frame `f` (`hf`) | `pt v` becomes `some f` |
| `fill c v f` | `pt v = some f` (`h`) | `tlb c v` becomes `some f` |
| `unmap v` | none | `pt v` and `tlb c v`, for both CPUs `c`, become `none` |
| `unmapLocal c v` (buggy kernel) | none | `pt v` and `tlb c v`, for this one `c`, become `none` |

The guard `hf` is the kernel's rule for a free frame: it looks at the page table only. The kernel cannot read the TLBs,
so if one of them is stale, the kernel gives away a frame that is still in use.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`.
- `{α : Type}` is any type and `r : α → α → Prop` any step relation on it.
- Entries that need a machine use the guide's toy, a score board. Its state `Game` has the fields
  `score : Nat → Nat` (one score per player) and `total : Nat` (points played), and `start` has only zeros. `Play` has two
  steps: `point p` (player `p` wins a point) and `join p k` (player `p` enters with score `k`; guard `k ≤ total`).
  The invariant is `Ok g`, which is `∀ p, g.score p ≤ g.total`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `s.pt v = some f` | the page table gives page `v` the frame `f` |
| `s.tlb c v = some f` | CPU `c` has cached that page `v` has frame `f` |
| `Function.update f a v` | the function `f`, except that it returns `v` at `a` |
| `Function.update s.tlb c (Function.update (s.tlb c) v (some f))` | the TLBs, changed on CPU `c` only, and there at page `v` only |
| `{ pt := …, tlb := … }.pt` | a field of a state literal; `simp` reads it |
| `fun x => none` | an empty table |
| `Relation.ReflTransGen Step init s` | a run: zero or more steps lead from `init` to `s`. So `s` is reachable |
| `b✝`, `c✝` | names Lean made up, here for the states before and after the last step of a run |

---

## Part 1 · `inv_step`

Statement: if `Inv s` and `Step s t`, then `Inv t`. One step of the correct kernel keeps both parts of the invariant:
`Coherent` (each cached entry agrees with the page table) and `Exclusive` (no frame is mapped at two pages).

**R1 · `obtain ⟨h₁, h₂⟩ := h`** changes the **context**: `h : A ∧ B` becomes its two parts. It looks through a defined
name. Placeholders: `(A B G : Prop)`, and `Both A B` defined in the guide as `A ∧ B`.

| Before | After |
|---|---|
| `h : Both A B ⊢ G` | `h₁ : A, h₂ : B ⊢ G` |

**R2 · `cases h with | point p => … | join p k hk => …`** changes the **goal list and the context**: a step
`h : Play g t` gives one goal per constructor. `t` is replaced by the new state, and the guard becomes a hypothesis.
You choose the names, in the order of the constructor's arguments. Placeholders: `(g t : Game) (P : Game → Prop)`. The
table shows plain `cases h`, which leaves the names marked `✝`.

| Before | After |
|---|---|
| `h : Play g t ⊢ P t` | `p✝ : Nat ⊢ P { score := Function.update g.score p✝ (g.score p✝ + 1), total := g.total + 1 }` |
| | `p✝ k✝ : Nat, h✝ : k✝ ≤ g.total ⊢ P { score := Function.update g.score p✝ k✝, total := g.total }` |

**R3 · `constructor`** changes the **goal list**: `A ∧ B` becomes `A` and `B`. It looks through a defined name too.
Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ Both A B` | `⊢ A`, `⊢ B` |

**R4 · `intro x`** changes the **goal and the context**: `∀ x, …` becomes the statement about a new `x`, also when the `∀`
is behind a defined name. One `intro` takes several names, and an assumption `A →` needs one as well. Placeholders:
`(g : Game)`.

| Before | After |
|---|---|
| `⊢ Ok g` | `p : Nat ⊢ g.score p ≤ g.total` |

**R5 · `simp only [Function.update_apply] at *`** changes the **goal and the context**: reading an updated function at `x`
becomes an `if` that asks whether `x` is the updated place. `at *` means the goal and every hypothesis. `simp only`
also reads the fields of a state literal. Placeholders: `(f : Nat → Nat) (a v x y : Nat)`.

| Before | After |
|---|---|
| `h : y = Function.update f a v x ⊢ P (Function.update f a v x)` | `h : y = if x = a then v else f x ⊢ P (if x = a then v else f x)` |

When one update sits inside another, only the outer one becomes an `if`. The `if` is then a function applied to `x`, and
the inner `Function.update` stays. This is expected: `grind` (R6) can go on from there. Placeholders:
`(f : Nat → Nat → Nat) (a b v x y : Nat)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f a (Function.update (f a) v y) b x)` | `⊢ P ((if b = a then Function.update (f a) v y else f b) x)` |

**R6 · `grind [D]`** **closes** the goal, or fails. It splits every `if`, applies the hypotheses, and follows equations between
them. `D` is a definition it may unfold, such as the one behind a hypothesis `h : Ok g`. Placeholders:
`(g : Game) (p q k : Nat)`; the example closes this goal:

| Before |
|---|
| `h : Ok g, hk : k ≤ g.total ⊢ (if q = p then k else g.score q) ≤ g.total` |

**W1: a step keeps the invariant.** The claim is `Ok t`, given `hg : Ok g` and `h : Play g t`:

```lean-goal
⊢ Ok t
```

R2 gives two cases. In each, `intro q` (R4), R5, and `grind [Ok]` (R6). For `join`, the case `q = p` needs the guard,
and the case `q ≠ p` needs `hg`.

---

## Part 2 · `reachable_safe`

Statement: in every state `s` that the correct kernel can reach, `Coherent s` holds, and if a CPU has cached frame `f` for
page `v` while the page table gives `f` to page `w`, then `v = w`. So no CPU reaches another page's frame through its TLB.

**R7 · `induction h with | refl => … | tail _ hst ih => …`** changes the **goal list and the context**, for a run
`h : Relation.ReflTransGen r a b`. The claim about `b` must be shown at the start `a`, and shown again after one more step:
`hst` is that step, and `ih` is the claim before it. The `_` stands for the run up to there. Placeholders:
`{α : Type} (r : α → α → Prop) (a b : α) (P : α → Prop)`. The table shows plain `induction h`, without names.

| Before | After |
|---|---|
| `h : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` |
| | `a✝ : r b✝ c✝, a_ih✝ : P b✝ ⊢ P c✝` |

**R8 · `simp [D] at h`** simplifies `h`, and **closes** the goal if `h` becomes false. `none = some n` is false. `D` is the
definition that says the entry is `none`. Placeholders: `(x n : Nat) (G : Prop)`, and `nobody` defined in the guide as
`fun _ => none`; the example closes this goal:

| Before |
|---|
| `h : nobody x = some n ⊢ G` |

**W2: the invariant holds after every run.** From `h : Relation.ReflTransGen Play start g`, R7 gives two goals. `refl` is a fact about
`start`; `tail` is W1, as `ok_play ih hst`.

```lean-goal
⊢ Ok g
```

---

## Part 3 · `local_leaks`

Statement: for any two different pages `v`, `w` and any frame `f`, the buggy kernel can reach a state where CPU 1 still has
`f` cached for `v`, the page table has no entry for `v`, and `f` belongs to `w`. One run is enough, so there is no
induction here.

**R9 · `refine ⟨_, e, ?_⟩`** changes the **goal list**: `∃ x, Q x ∧ R x` becomes the claim `R` about the witness. The type of
`e : Q a` tells Lean that the witness is `a`, so `_` is enough. Write one `?_` per remaining claim. Placeholders:
`{α : Type} (Q R : α → Prop) (a : α)`.

| Before | After |
|---|---|
| `e : Q a ⊢ ∃ x, Q x ∧ R x` | `⊢ R a` |

**R10 · `.head step run`, `.single step`** build a run. `.head` puts one step in front of a run:
`Relation.ReflTransGen.head : r a b → Relation.ReflTransGen r b c → Relation.ReflTransGen r a c`. `.single` is a run of one step.
Each `?_` inside becomes a goal. Placeholders: `{α : Type} (r : α → α → Prop) (a b c : α)`; the step is
`refine .head (b := b) ?_ (.single ?_)`.

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen r a c` | `⊢ r a b`, `⊢ r b c` |

When a step is a constructor with its data, such as `.point p`, Lean computes the state after it. Then only the guards
remain, and you need no `(b := b)`. For `refine ⟨_, .head (.point p) (.single (.join q 1 ?_))⟩`:

| Before | After |
|---|---|
| `⊢ ∃ t, Relation.ReflTransGen Play g t` | `⊢ 1 ≤ { score := Function.update g.score p (g.score p + 1), total := g.total + 1 }.total` |

**R11 · `simp [h]`** for `h : a ≠ b` changes the **goal**: a read at `a` skips an update at `b`. `h` settles the question `a = b`.
If the goal asks `b = a`, use `h.symm`. `simp` also evaluates a read at the updated place itself. Placeholders:
`(f : Nat → Nat) (a b v : Nat)`.

| Before | After | With |
|---|---|---|
| `⊢ P (Function.update f b v a)` | `⊢ P (f a)` | `simp [h]` |
| `⊢ P (Function.update f a v b)` | `⊢ P (f b)` | `simp [h.symm]` |

**R12 · `all_goals t`** changes the **goal list**: it runs `t` on every goal. In the guide, `all_goals simp [h]` closes both of these
goals. Placeholders: `(a b : Nat)`.

| Before |
|---|
| `h : a = b ⊢ b = a` |
| `h : a = b ⊢ a + 1 = b + 1` |

**W3: a run for any two players `p ≠ q`.** The claim is that some game reaches score 1 for both, with one point played:

```lean-goal
⊢ ∃ g, Relation.ReflTransGen Play start g ∧ g.score p = 1 ∧ g.score q = 1 ∧ g.total = 1
```

R9 and R10 give the run `point p`, `join q 1`. Four goals are left: the guard of `join`, then the three claims. The guard is

```lean-goal
⊢ 1 ≤ { score := Function.update start.score p (start.score p + 1), total := start.total + 1 }.total
```

`all_goals simp [start, h]` closes all four (R11, R12).

---

## Traps

- `cases h <;> grind [Inv, Coherent, Exclusive]` fails on `inv_step`. Do R3, R4 and R5 first. R5 matters most for `fill`,
  where one update sits inside another: there `grind [Coherent]` fails without it.
- After R5 in the first goal of `fill`, `hx` still contains a `Function.update`. R5 did not fail: see its second table.
- Induction directly on the claim of `reachable_safe` gets stuck. The claim is true but not kept by every step from
  every state: with empty TLBs and one frame `f` at two pages `v` and `w`, it holds, and `fill` on `v` breaks it. `Inv` rules
  that state out through `Exclusive`.
- `simp at h` without the name `init` (R8) reports "`simp` made no progress": it does not unfold your definitions.
- In R9, write `_` for the witness, not `?_`. With `?_`, Lean does not fill it in from the run, and the steps
  fail with "Application type mismatch".
- In `local_leaks`, most goals after the `refine` are 25 to 60 lines long. That is not a mistake: each state is written
  out inside the next one. You need not read them; `simp` with the right names (R11) evaluates them.
- `simp` ending in `⊢ False` in `local_leaks` means that the run is wrong: a guard does not hold, or a claim is false of
  the final state. If `Function.update … w (some f) v = none` is left instead, `simp` was not told that `v ≠ w` (R11).
- The final state of `local_leaks` is not `Coherent`. By `reachable_safe`, the correct kernel cannot reach it.
- What is not proved: the shootdown is one atomic step here. In a real kernel the other CPUs clear their entry a little
  later, when the interrupt arrives, and the frame must not be reused before all of them have answered. The
  theorems say nothing about that window.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take `A ∧ B` apart | `obtain ⟨h₁, h₂⟩ := h` | R1 |
| one case per action | `cases h with \| point p => … \| …` | R2 |
| prove `A ∧ B`, also behind a name | `constructor` | R3 |
| name what `∀` and `→` give | `intro x hx` | R4 |
| reads of an update → `if` | `simp only [Function.update_apply] at *` | R5 |
| close by splitting `if`s | `grind [D]` | R6 |
| a fact about every reachable state | `induction h with \| refl => … \| tail _ hst ih => …` | R7 |
| a hypothesis `none = some …` | `simp [D] at h` | R8 |
| a witness Lean can work out | `refine ⟨_, e, ?_⟩` | R9 |
| a run | `.head step (.head step (.single step))` | R10 |
| read past an update | `simp [h]` with `h : a ≠ b` | R11 |
| the same tactic on every goal | `all_goals t` | R12 |
