# M393 · STRIPS planning: plans run, and the delete relaxation over-approximates: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `Option`, `List`, `structure` and `induction`.
**New here:** the STRIPS planning model, finite sets (`Finset`) with `⊆`, `∪` and `\`, and runs that can fail,
written with `List.foldlM` in `Option`.

**The model.** A *fluent* is a yes/no fact that actions can change, such as "the gripper is empty". A state is
the finite set of the fluents that are true. A planner looks for a list of actions that leads from the start to
a state containing the goal. The *delete relaxation* ignores what actions make false. Relaxed states only grow,
so the relaxed task is easier, and planners use it as a quick test. This exercise proves the test safe: if even
the relaxed task has no solution, the real one has none.

The converse fails: a task can have a relaxed solution and no real one. Take the robot of `gripper_runs` and the
goal `{atA, atB}`, being at both places at once. The third run is a relaxed plan that ends with both true. No real
plan over `pick`, `moveAB` and `place` gets there from `start`, because `moveAB`, the only action that adds
`atB`, deletes `atA`, and no action adds `atA` back.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal. An entry that changes only the context has the goal `G`, which stands for any goal.
- Placeholders are written as Lean binders. `{σ : Type}` is the type of states and `{α : Type}` the type of list
  elements; in the exercise they are `Finset F` and `Act F`. `[DecidableEq ι]` says that Lean can decide `x = y`
  in `ι`; `∪` and `\` need it. The exercise provides it for `F`.
- Some entries use the guide's cash machine. `take k n` takes `k` coins out of `n` and is `none` if there are
  too few. `takeAll ks n` takes several amounts in order.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `s ⊆ s'` | every fluent in `s` is also in `s'` |
| `s \ a.del ∪ a.add` | `(s \ a.del) ∪ a.add`: take away `a.del`, then add `a.add` |
| `apply a s = some u` | action `a` can run in `s` and gives the state `u` |
| `runPlan plan s = none` | some action of `plan` cannot run when its turn comes |
| `List.foldlM (fun s a => apply a s) s plan` | the body of `runPlan plan s` |
| `do let init ← x; k init`, `x.bind k` | if `x` is `some u`, go on with `k u`; if `x` is `none`, the result is `none` |
| `pure s` | in `Option`, another way to write `some s` |
| `List.map relax plan` | `plan.map relax`: every action of `plan`, relaxed |
| `(relax a).pre`, `(relax a).del` | `a.pre` and `∅`, by definition |
| `¬Solves plan s goal` | `Solves plan s goal → False` |
| `s'`, `t'`, `u'` | ordinary names. The primed states belong to the relaxed run |

---

## Part 1 · `relax_sound`

Statement: if `plan` runs from `s` to `t` and `s ⊆ s'`, then the relaxed plan runs from `s'` to some `t'` with
`t ⊆ t'`. It compares two runs, and `⊆` between their states is kept by every action.

### Runs of a list

**R1 · `induction xs generalizing s with | nil => … | cons a xs ih => …`** changes the **goal list**: one goal
for the empty list, one for `a :: xs`. With `generalizing s`, `ih` holds for every `s`. In the exercise two
states change along the run, so write `generalizing s s'`. The hypotheses about them (`h`, `hs`) then become
premises of `ih`. (The guide uses `rename_i` to name `a`, `xs` and `ih` afterwards; the `with` form names them
for you.) Placeholders: `{α σ : Type} (P : List α → σ → Prop)`.

| Before | After: `nil` | After: `cons` |
|---|---|---|
| `⊢ P xs s` | `⊢ P [] s` | `ih : ∀ (s : σ), P xs s ⊢ P (a :: xs) s` |

**R2 · `rw [List.foldlM_nil, Option.pure_def] at h`** changes the **context**: a run of the empty list ends
where it starts. In the exercise the run is called `runPlan`, so put that name first in the list: `rw [runPlan, …] at h`
opens it. Placeholders: `{α σ : Type} (f : σ → α → Option σ) (s t : σ)`.

| Before | After `rw [List.foldlM_nil] at h` | After `rw [Option.pure_def] at h` |
|---|---|---|
| `h : List.foldlM f s [] = some t ⊢ G` | `h : pure s = some t ⊢ G` | `h : some s = some t ⊢ G` |

**R3 · `obtain rfl := Option.some.inj h`** changes the **context and the goal**. `Option.some.inj h` proves
`x = y` from `h : some x = some y`. The pattern `rfl` then replaces the variable `y` by `x` everywhere.
Placeholders: `{σ : Type} (P : σ → Prop) (x y : σ)`; `y` must be a variable, `x` may be any expression.

| Before | After |
|---|---|
| `h : some x = some y ⊢ P y` | `h : some x = some x ⊢ P x` |

**R4 · `exact ⟨v, rfl, hv⟩`** **closes** a goal `∃ y, e = some y ∧ Q y` when `e` computes to `some v`: `v` is
the witness, `rfl` runs `e`, and `hv` proves the rest. Placeholders: `(Q : ℕ → Prop) (n : ℕ) (hv : Q n)`.

| Before | After |
|---|---|
| `⊢ ∃ m, takeAll [] n = some m ∧ Q m` | no goals |

**R5 · `rw [List.foldlM_cons, Option.bind_eq_bind] at h`** changes the **context**: a run of `a :: xs` is the
step `a`, then the run of `xs` from the new state. The second lemma only turns `do` notation into `.bind`, the
form R6 needs. In the exercise, open `runPlan` first. Placeholders:
`{α σ : Type} (f : σ → α → Option σ) (a : α) (xs : List α) (s t : σ)`.

| Before | After |
|---|---|
| `h : List.foldlM f s (a :: xs) = some t ⊢ G` | `h : ((f s a).bind fun init => List.foldlM f init xs) = some t ⊢ G` |

**R6 · `rw [Option.bind_eq_some_iff] at h`, then `obtain ⟨u, hu, hrest⟩ := h`** changes the **context**. The
lemma is `x.bind k = some t ↔ ∃ a, x = some a ∧ k a = some t`: if two steps together succeed, the first one
succeeded with some value. `obtain` names it `u`. Placeholders:
`{σ τ : Type} (x : Option σ) (k : σ → Option τ) (t : τ)`.

| Before | After `rw` | After `obtain` |
|---|---|---|
| `h : x.bind k = some t ⊢ G` | `h : ∃ a, x = some a ∧ k a = some t ⊢ G` | `hu : x = some u, hrest : k u = some t ⊢ G` |

### One step with an `if`

**R7 · `split_ifs at h with hc`** changes the **goal list**: one goal per branch of the `if`, with the condition
`hc` in the context. Here the second branch says `none = some y`, which is impossible, so the tactic closes it
and one goal is left. The `if` must be visible: `unfold` the function first (W1). Placeholders:
`{σ : Type} (c : Prop) [Decidable c] (x y : σ)`.

| Before | After |
|---|---|
| `h : (if c then some x else none) = some y ⊢ G` | `hc : c, h : some x = some y ⊢ G` |

**R8 · `refine ⟨_, if_pos hc, ?_⟩`** changes the **goal**. `if_pos hc` proves `(if c then x else y) = x` from
`hc : c`. Its right side also tells Lean the witness, so you can write `_` for it. `refine` sees through the
definition around the `if` (`take` here, `apply` in the exercise). It also sees that `(relax a).pre` is `a.pre`.
Placeholders: `(Q : ℕ → Prop) (k n : ℕ) (hk : k ≤ n)`.

| Before | After `refine ⟨_, if_pos hk, ?_⟩` |
|---|---|
| `⊢ ∃ m, take k n = some m ∧ Q m` | `⊢ Q (n - k)` |

### Finite sets

**R9 · `h₁.trans h₂`** and **`Finset.Subset.rfl`** are terms that prove inclusions; `exact` with one of them
**closes** the goal. The first chains `h₁ : A ⊆ B` and `h₂ : B ⊆ C`. The second says that a set is included in
itself. Placeholders: `{ι : Type} (A B C : Finset ι)`.

| Before | Close it with |
|---|---|
| `h₁ : A ⊆ B, h₂ : B ⊆ C ⊢ A ⊆ C` | `exact h₁.trans h₂` |
| `⊢ A ⊆ A` | `exact Finset.Subset.rfl` |

**R10 · `simp only [keepAll, Finset.sdiff_empty]`** changes the **goal**: naming a definition opens it, and
`Finset.sdiff_empty : B \ ∅ = B` removes the empty difference. In the guide, `keepAll c` is the filter `c` with
its field `drop` set to `∅`; in the exercise the definition is `relax`. Placeholders:
`{ι : Type} [DecidableEq ι] (B : Finset ι) (c : Filter ι)`.

| Before | After `simp only [keepAll]` | After `simp only [Finset.sdiff_empty]` |
|---|---|---|
| `⊢ P (B \ (keepAll c).drop)` | `⊢ P (B \ ∅)` | `⊢ P B` |

**R11 · `refine Finset.union_subset_union_left ?_`** changes the **goal**: both unions have the same right part,
so it is enough to compare the left parts. The lemma is `A ⊆ B → A ∪ C ⊆ B ∪ C`. Then
`Finset.sdiff_subset : A \ D ⊆ A` says that taking elements away makes a set smaller. If the larger set is not
`A` itself, chain with R9: `Finset.sdiff_subset.trans h`. Placeholders:
`{ι : Type} [DecidableEq ι] (A D C : Finset ι)`.

| Before | After |
|---|---|
| `⊢ A \ D ∪ C ⊆ A ∪ C` | `⊢ A \ D ⊆ A` |

### Running the goal forward

**R12 · `rw [List.map_cons]`, then `rw [List.foldlM_cons, hu, Option.bind_eq_bind, Option.bind_some]`** changes
the **goal**. `List.map_cons` brings the mapped list into the form `_ :: _`. Then the run is split as in R5, `hu`
puts in the result of the first step, and `Option.bind_some` goes on with that value. In the exercise, write
`runPlan` between `List.map_cons` and `List.foldlM_cons`, and use your `hu'`. Placeholders:
`{α β σ : Type} (f : σ → β → Option σ) (r : α → β) (a : α) (xs : List α) (s u : σ) (hu : f s (r a) = some u)`.

| Before | After `rw [List.map_cons]` | After the second `rw` |
|---|---|---|
| `⊢ P (List.foldlM f s (List.map r (a :: xs)))` | `⊢ P (List.foldlM f s (r a :: List.map r xs))` | `⊢ P (List.foldlM f u (List.map r xs))` |

### Worked combinations (W1–W3, on the cash machine)

**W1.** From `h : take k n = some m`, prove `m ≤ n`. `unfold take at h` shows the `if`, then R7 and R3. The goal
goes through these states; `Nat.sub_le` closes the last:

```lean-goal
⊢ m ≤ n
⊢ n - k ≤ n
```

**W2.** The `k :: ks` case for a whole run, from `h : takeAll (k :: ks) n = some m`. Open the run with
`takeAll`, R5 and R6. Then `hu` is about one step (W1), and `ih u hrest` is about the rest. `ih` asks for
`takeAll ks u = some m`, and `hrest` is that statement with `takeAll` opened; `ih u hrest` accepts it.

| Before `obtain` | After `obtain ⟨u, hu, hrest⟩ := h` |
|---|---|
| `h : ∃ a, take k n = some a ∧ List.foldlM (fun n k => take k n) a ks = some m ⊢ m ≤ n` | `hu : take k n = some u, hrest : List.foldlM (fun n k => take k n) u ks = some m ⊢ m ≤ n` |

**W3.** The whole induction. R1 with `generalizing n` gives two goals. For `[]`:
`rw [takeAll, List.foldlM_nil, Option.pure_def] at h`, then R3. For `k :: ks`: W2.

---

## Part 2 · `no_plan_of_no_relaxed_plan`

Statement: let `acts` be the actions of the robot. If no relaxed plan over `acts` solves the task, then no real
plan over `acts` solves it. A real solution would give a relaxed one by Part 1, and `goal ⊆ t ⊆ t'`.

**R13 · `rintro x hx ⟨t, h₁, h₂⟩`** changes the **goal and the context**. `rintro` is `intro` with patterns.
`¬ Q` is `Q → False`, so the third pattern takes the assumed `∃` apart and the goal becomes `False`. It also works
when the `∃` is behind a definition, as in `¬ Solves plan s goal`. Placeholders:
`{α β : Type} (A : α → Prop) (B C : α → β → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (x : α), A x → ¬∃ t, B x t ∧ C x t` | `hx : A x, h₁ : B x t, h₂ : C x t ⊢ False` |

Then use Part 1 like a lemma: `obtain ⟨t', ht', htt'⟩ := relax_sound …`, with `s` for both states and
`Finset.Subset.rfl` (R9) for `s ⊆ s`. The assumption `hrel plan hacts` is a negation, that is, a function to
`False`. Give it a proof of `Solves (plan.map relax) s goal`, written `⟨state, run, inclusion⟩`.

---

## Part 3 · `gripper_runs`

Statement: from `start`, the plan pick, move, place delivers the object. If the robot moves first, `pick` cannot
run. The relaxed copy of that wrong order does run. Predict the three results on paper, then let Lean check them.

**R14 · `decide`** **closes** the goal. It evaluates a decidable statement without variables and succeeds if the
result is true. Equations between `Option`s of finite sets are decidable when `=` on the elements is, and
`Fluent` is declared with `deriving DecidableEq`. A conjunction of such equations is decidable too.

| Before | After |
|---|---|
| `⊢ takeAll [3, 4] 10 = some 3 ∧ takeAll [8, 4] 10 = none` | no goals |

---

## Traps

- With `induction plan generalizing s` alone, `s'` stays fixed in `ih`. But the relaxed state changes too, from
  `s'` to `u'`, and `ih` cannot be used there. With no `generalizing` at all, `s` is stuck as well.
- `relax_sound` with `s' = s` fixed from the start cannot be proved by induction: after one action the two
  states differ. That is why the statement has `s ⊆ s'`.
- After R5, `h` and `hrest` contain `List.foldlM …`, while `ih` says `runPlan …`. They are equal by definition:
  `exact` and function application accept one for the other, but `rw` does not.
- `rw [runPlan]` in the goal does not reach inside `apply`. Open `apply` only in `hu`; R8 needs no `unfold`.
- `s \ a.del ∪ a.add` adds last. A fluent in both `a.del` and `a.add` is true afterwards.
- Without the condition `∀ a ∈ plan, a ∈ acts`, the second theorem would say nothing useful: its assumption would
  range over all possible actions, and an action with no preconditions that adds the whole goal always solves the
  task.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction with changing states | `induction plan generalizing s s' with …` | R1 |
| the run of `[]` in `h` | `rw [runPlan, List.foldlM_nil, Option.pure_def] at h` | R2 |
| `some x = some y` → replace `y` | `obtain rfl := Option.some.inj h` | R3 |
| `∃ y, e = some y ∧ …`, `e` computes | `exact ⟨v, rfl, hv⟩` | R4 |
| split the run of `a :: plan` in `h` | `rw [runPlan, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h` | R5, R6 |
| name the middle state | `obtain ⟨u, hu, hrest⟩ := h` | R6 |
| open an `if` in `h` | `unfold f at h`, then `split_ifs at h with hc` | R7 |
| `∃ y, (if c …) = some y ∧ …` | `refine ⟨_, if_pos hc, ?_⟩` | R8 |
| chain inclusions / `s ⊆ s` | `h₁.trans h₂` / `Finset.Subset.rfl` | R9 |
| `B \ ∅ → B` | `simp only [d, Finset.sdiff_empty]` | R10 |
| `A \ D ∪ C ⊆ B ∪ C` from `h : A ⊆ B` | `exact Finset.union_subset_union_left (Finset.sdiff_subset.trans h)` | R11, R9 |
| run a known first step in the goal | `rw [List.map_cons, runPlan, List.foldlM_cons, hu', Option.bind_eq_bind, Option.bind_some]` | R12 |
| assume and take apart `¬ ∃ …` | `rintro x hx ⟨t, h₁, h₂⟩` | R13 |
| concrete runs | `decide` | R14 |
| see the state | infoview | |
