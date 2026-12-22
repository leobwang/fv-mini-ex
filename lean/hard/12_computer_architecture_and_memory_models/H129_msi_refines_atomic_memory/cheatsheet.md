# H129 · Snooping MSI coherence refines an atomic memory: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `structure`, `inductive`, `induction` and `cases`.
M211 (directory MSI) is the warm-up: the same three states, but without data. What you need is repeated here.
**New here:** steps with labels, the trace of a run, trace inclusion between two machines, and forward
simulation. There are no library lemmas to look up: the problem imports nothing.

**The protocol.** The guard says when a step may happen. "Owner" is short for a cache in `M`.

| Step | Label | Guard | New state |
|---|---|---|---|
| `getS_owner i j` | `none` | `i` in `I`, `j` in `M` | `i` and `j` in `S`; `i` and the memory get `dat j` |
| `getS_mem i` | `none` | `i` in `I`, no owner | `i` in `S` with the memory's value |
| `getM_owner i j` | `none` | `i` not in `M`, `j` in `M` | `i` in `M` with `dat j`, all others in `I`; the memory is unchanged |
| `getM_mem i` | `none` | no owner | `i` in `M` with the memory's value, all others in `I` |
| `evict i` | `none` | none | `i` in `I`; if `i` was in `M`, the memory gets `dat i` |
| `load i` | `ld i (dat i)` | `i` not in `I` | unchanged |
| `store i v` | `st i v` | `i` in `M` | `dat i` is `v`; the memory is unchanged |

**The idea of the proof.** Machine C (the caches) *refines* machine A (the atomic memory) when every trace of C is
a trace of A. A *forward simulation* proves this step by step. Choose a relation between the states of the two
machines (here `Inv v s`). Show that it holds at the start, and that A can answer every step of C with a step that has
the same label, so that the relation holds again. Induction on the run does the rest.

## How to read an entry

Each entry is one tactic or one proof pattern. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P`, `A`, `B`, `Q` are any predicates, and `G : Prop` is a goal that the step does not touch.
- "no goals" means the tactic closes the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide works on its own machines. Two jars hold coins, and only the left jar is open. The simpler machine knows
only the total.

| Toy | Exercise |
|---|---|
| `Jars` with `l`, `r`; the total `t : Nat` | `Sys n`; the atomic value `v : Nat` |
| `Act`: `put k`, `take`, `count k` | `Ev n`: `ld i v`, `st i v` |
| `JStep`, with the silent step `swap` | `MStep`, with five silent steps |
| `TStep`: `idle`, `put`, `take`, `count` | `AStep`: `idle`, `load`, `store` |
| `Log`: `start`, `more` | `Trace`: `nil`, `snoc` |
| `Match t s` | `Inv v s` |
| `Row n` with `lamp`, `meter`; the step `light i` | `Sys n` with `st`, `dat`, `mem`; `getM i d` and the others |

## Reading the goals

| You see | It means |
|---|---|
| `s.st i = MSI.M` | cache `i` is in state `M`. You may write `.M` when Lean knows the type |
| `(getM i d s).st k` | the state of cache `k` after that step, not evaluated yet (R7 evaluates it) |
| `Option (Ev n)` | a label: `none` (nothing to see) or `some e` (the event `e`) |
| `MStep s e s'` | one step of the caches with label `e` leads from `s` to `s'` |
| `Trace AStep 0 tr v` | some run of the atomic memory leads from the value 0 to `v`, and its events are `tr` |
| `tr ++ e.toList` | the events so far, then the event of the last step, if it has one |
| `none.toList`, `(some a).toList` | `[]`, `[a]` |
| `{ l := 0, r := 0 }` | the state written `⟨0, 0⟩` |
| `i_1`, `j_1` | bound variables that Lean renamed, because `i` and `j` are already in use |
| `s✝`, `tr✝`, `e✝` | in an induction: the state, trace and label before or at the last step. `✝` marks a name you cannot write |

---

## Part 1 · `Inv`, `inv_init` and `step_sim` (milestones 1 to 3)

Statement of `step_sim`: if `Inv v s` holds and the caches step from `s` to `s'` with label `e`, then the atomic memory
can step from `v` to some `v'` with the same label, and `Inv v' s'` holds.

`Inv` is yours to find; the SKELETON names the role of its three clauses. A useful test on paper: go through the table
of steps above and ask, for each one, which clause you used and whether all clauses hold again.

### Taking facts apart, and one goal per step

**R1 · `obtain ⟨x, hA, hB⟩ := h`** changes the **context**: an existence statement becomes a witness and one fact per
part. For a plain `∧` leave out the first name: `obtain ⟨h1, h2, h3⟩ := hv`. It looks through a defined name such as
`Inv`, so no `unfold` is needed. Placeholders: `(A B : Nat → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `h : ∃ x, A x ∧ B x ⊢ G` | `x : Nat, hA : A x, hB : B x ⊢ G` |

**R2 · `cases hs with | swap => … | put k => …`** changes the **goal list**: one goal per constructor of the step
relation. Label and new state are replaced by what the step says, and the guard enters the context. Placeholders:
`(s s' : Jars) (o : Option Act) (P : Option Act → Jars → Prop)`.

| Before | After |
|---|---|
| `hs : JStep s o s' ⊢ P o s'` | `⊢ P none (swap s)` |
| | `k : Nat ⊢ P (some (Act.put k)) (fill k s)` |
| | `h : s.l ≠ 0 ⊢ P (some Act.take) (grab s)` |
| | `⊢ P (some (Act.count (s.l + s.r))) s` |

### The simulating step

**R3 · `refine ⟨t, .idle, ?_, ?_⟩`** changes the **goal list**: you give the new value and the step of the simpler
machine, and one goal per clause is left. `Inv` has three clauses, so there you need three `?_`. If you have all the
proofs, write `exact ⟨t, .idle, h1, h2⟩`. Placeholders: `(t : Nat) (s' : Jars) (A B : Nat → Jars → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ t', TStep t none t' ∧ A t' s' ∧ B t' s'` | `⊢ A t s'`, `⊢ B t s'` |

**R4 · `grind [f]`** **closes** a goal that follows from the context and the definition of `f`. It uses hypotheses
that start with `∀` and splits each `if`. After R3, `… <;> grind [f]` runs it on every goal. Placeholders:
`{n : Nat} (s : Row n) (i : Fin n) (c : Nat)`.

| Before | After |
|---|---|
| `h : ∀ (k : Fin n), s.lamp k = true → s.meter = c ⊢ ∀ (k : Fin n), k ≠ i → (light i s).lamp k = true → (light i s).meter = c + 1` | no goals |

**R5 · `intro hM`** changes the **goal and the context**: the premise of an implication becomes a hypothesis. Inside
R3 you can write `fun hM => ?_` in place of `?_`. Placeholders: `(f : Fin n → Bool) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ (∀ (k : Fin n), f k ≠ true) → G` | `hM : ∀ (k : Fin n), f k ≠ true ⊢ G` |

**R6 · `have hMi := hM i`** changes the **context**: a fact about all `k` is used at one index `i`. In this example
`grind [light]` alone fails, because it never thinks of trying `i`. With `hMi` it closes the goal: lamp `i` is on, so
`hMi` is false. Placeholders: `(s : Row n) (i : Fin n)`.

| Before | After |
|---|---|
| `hM : ∀ (k : Fin n), (light i s).lamp k ≠ true ⊢ s.meter = 0` | `hMi : (light i s).lamp i ≠ true ⊢ s.meter = 0` |

**R7 · `simp only [f] at hM ⊢`** changes the **context and the goal**: the fields of the new state are evaluated, also
under `∀`. `⊢` stands for the goal. Placeholders: `(s : Row n) (i : Fin n) (c : Nat)`.

| Before | After |
|---|---|
| `hM : ∀ (k : Fin n), (light i s).lamp k = true ⊢ (light i s).meter = c` | `hM : ∀ (k : Fin n), (if k = i then true else s.lamp k) = true ⊢ s.meter + 1 = c` |

**R8 · `rw [h2 i h]`** changes the **goal**: a value inside the label is replaced by the value it equals. `h2` is a
fact for all `i` that has a condition, and `h` proves the condition. With `at hl` it changes a hypothesis instead.
Placeholders: `(d : Fin n → Nat) (A : Fin n → Prop) (t : Nat) (P : Option Act → Prop)`.

| Before | After |
|---|---|
| `h2 : ∀ (i : Fin n), A i → d i = t, h : A i ⊢ P (some (Act.count (d i)))` | `⊢ P (some (Act.count t))` |

**R9 · `exact absurd h h'`** **closes** any goal, from `h : A` and `h' : ¬A`. `a ≠ b` means `¬(a = b)`, and
`Ne.symm` turns it around. The guide's example is `exact absurd (h1 i k (Ne.symm hki)) hk`.

| Before | After |
|---|---|
| `h1 : ∀ (a b : Fin n), a ≠ b → f b = false, hki : k ≠ i, hk : f k ≠ false ⊢ G` | no goals |

**R10 · `by_cases h : k = i`** changes the **goal list**: one goal where the statement holds and one where it does not.
Placeholders: `(i k : Fin n) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : k = i ⊢ G`, `h : ¬k = i ⊢ G` |

**R11 · `simp [D, f, h]`** **closes** a goal by computation. It unfolds the names `D` and `f` and uses the fact `h`.
The second row shows how to prove "not equal" from a fact that names another value. Placeholders:
`(s : Row n) (i k : Fin n)`.

| Before | After |
|---|---|
| `h : k = i ⊢ (light i s).lamp k = true` | no goals |
| `h : s.lamp i = true ⊢ s.lamp i ≠ false` | no goals |

**W1** is the simulation step for the jars: R1, R2, then R3 with R4 for `swap`, `put` and `take`. In `count` the label
shows `s.l + s.r`, so R8 comes before R3.

---

## Part 2 · `silent_step` and `acquire` (milestones 4 and 5)

Statement of `silent_step`: a step with label `none` extends the run, keeps the trace `tr`, and keeps `Inv v`, with the
same `v`. Statement of `acquire`: from a state reached with trace `tr`, a state with cache `i` in `M` can be reached with
the same trace, and `Inv v` still holds.

**R12 · `cases ha` with a known label** changes the **context**: only constructors with that label are left, and the
new value is replaced. For the label `none` this is `idle` alone. Placeholders: `(t t' : Nat) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `ha : TStep t none t' ⊢ P t'` | `⊢ P t` |

**R13 · `have ht := h.more hs`, then `simp at ht`** changes the **context**: the run gets one step longer, then
`simp` removes the empty list. In the exercise the constructor is called `snoc`. If the goal contains
`tr ++ none.toList`, plain `simp` does the same there. Placeholders: `(l : List Act) (s s' : Jars) (G : Prop)`.

| Before | After the `have` | After `simp at ht` |
|---|---|---|
| `h : Log JStep { l := 0, r := 0 } l s, hs : JStep s none s' ⊢ G` | `ht : Log JStep { l := 0, r := 0 } (l ++ none.toList) s' ⊢ G` | `ht : Log JStep { l := 0, r := 0 } l s' ⊢ G` |

**R14 · `by_cases hj : ∃ j, f j = true`** changes the **goal list**: some `j` has the property, or none has. In the
first case, R1 gives you `j`. In the second, `fun j h => hj ⟨j, h⟩` is a proof of `∀ j, f j ≠ true`. Placeholders:
`(f : Fin n → Bool) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hj : ∃ j, f j = true ⊢ G`, `hj : ¬∃ j, f j = true ⊢ G` |

**R15 · `exact ⟨_, ht, by simp [light]⟩`** **closes** an existence goal. You need not write the state: Lean reads `_`
off the type of `ht`. Placeholders: `(s : Row n) (i : Fin n) (A : Row n → Prop)`.

| Before | After |
|---|---|
| `ht : A (light i s) ⊢ ∃ s', A s' ∧ s'.lamp i = true` | no goals |

**W3** does this for the jars. To take a coin the left jar must not be empty; if it is, the jars change places first,
and no visitor sees it. Its goals after R10:

```lean-goal
⊢ ∃ s', Log JStep { l := 0, r := 0 } l s' ∧ s'.l ≠ 0
```

---

## Part 3 · `msi_refines`

Statement: if the caches have a run from `init n` to `s` with trace `tr`, then the atomic memory has a run from 0 with the
same trace. This is where "no load returns an old value" is hidden: in the atomic memory a load can only return the
current value.

**R16 · `have hsim : ∃ x, A x ∧ B x := by …`** changes the **context**: it adds a stronger statement than the goal. Then
`obtain ⟨x, hA, -⟩ := hsim` takes the part you need; `-` drops the rest. An induction needs the stronger statement,
because its hypothesis `ih` is only as strong as what you prove. Placeholders: `(A B : Nat → Prop)`.

| Before | After the `have` | After the `obtain` |
|---|---|---|
| `⊢ ∃ x, A x` | `hsim : ∃ x, A x ∧ B x ⊢ ∃ x, A x` | `x : Nat, hA : A x ⊢ ∃ x, A x` |

**R17 · `induction h with | start => … | more _ hr ih => …`** changes the **goal list**: one goal for the empty run, and
one for a run with one more step. `hr` is the last step, and `ih` is the goal for the run before it. The `_` skips that
shorter run. In the exercise the cases are `nil` and `snoc`. Placeholders:
`{α β : Type} (R : α → Option β → α → Prop) (P : List β → α → Prop)`.

| Before | After |
|---|---|
| `h : Log R a l b ⊢ P l b` | `⊢ P [] a` |
| | `hr : R b✝ o✝ c✝, ih : P l✝ b✝ ⊢ P (l✝ ++ o✝.toList) c✝` |

**R18 · `exact ⟨t', .more ht ha, hB⟩`** **closes** the second case: the run `ht`, extended by the step `ha`.
Placeholders: `(t t' : Nat) (l : List Act) (o : Option Act) (B : Nat → Prop)`.

| Before | After |
|---|---|
| `ht : Log TStep 0 l t, ha : TStep t o t', hB : B t' ⊢ ∃ x, Log TStep 0 (l ++ o.toList) x ∧ B x` | no goals |

**W2** proves the same kind of theorem for the jars: R16, R17, W1 for the last step, R18.

---

## Part 4 · `msi_realizes`

Statement: if the atomic memory has a run from 0 with trace `tr`, then the caches have a run from `init n` with the same
trace. Without this theorem, a protocol that never does anything would also "refine" the atomic memory.

The proof uses R16, R17 and R2 as before, now with the roles exchanged: the last step is a step of the atomic memory,
and you choose steps of the caches. Before an event at cache `i`, milestone 5 brings `i` into `M`.

**R19 · `have hw : ∀ w, Q w := by …`** changes the **context**: it adds a fact for every value. Use it as `hw _` when
the value in the goal has a name with `✝`, which you cannot write. Placeholders: `(Q : Nat → Prop) (o : Option Nat)`.

| Before | After the `have` | After `cases o` |
|---|---|---|
| `⊢ Q (o.getD 0)` | `hw : ∀ (w : Nat), Q w ⊢ Q (o.getD 0)` | `hw : ∀ (w : Nat), Q w ⊢ Q (none.getD 0)`, `hw : ∀ (w : Nat), Q w ⊢ Q ((some val✝).getD 0)` |

**R20 · `have hl := JStep.count (s := s)`, then `rw [h1] at hl`** changes the **context**: it adds a step, then rewrites
the value in its label. `(s := s)` names the state that the step starts from, because Lean cannot guess it here.
Placeholders: `(s : Jars) (t : Nat) (G : Prop)`.

| Before | After the `have` | After the `rw` |
|---|---|---|
| `h1 : s.l + s.r = t ⊢ G` | `hl : JStep s (some (Act.count (s.l + s.r))) s ⊢ G` | `hl : JStep s (some (Act.count t)) s ⊢ G` |

In the exercise the step `load` also has a guard, `s'.st i ≠ .I`. It follows from `hi : s'.st i = .M` by the second row
of R11, written in place: `(by simp [hi])`.

## Traps

- **An invariant that is false.** "The memory holds `v`" without a condition fails in `store`: the value becomes `w`, and
  the memory is not told. "Every cache holds `v`" fails there too, for the caches in `I`.
- **An invariant that is too weak.** "At most one cache is in `M`" allows a cache in `S` next to it. After a `store` that
  copy is old, and clause 2 cannot be proved. If a goal is really false, change `Inv`, not the tactic.
- **`cases hs <;> grind [Inv, getS, getM, evict, write, AStep]`** closes only `load` if `hv` is still in one piece, and
  no case at all after R1. In the open cases `grind` does not find the new value and the atomic step. Give them
  first (R3).
- **`grind [f]` after R3 does not close everything.** `grind [write]` fails on all three clauses of `store`.
  `grind [getM]` fails on clause 3 (the memory) for `getM_owner`, and `grind [evict]` fails on clause 3 for `evict`.
  These goals need the steps in the SKELETON, not more names in the brackets.
- **`.load i` before the rewrite.** The label shows `s.dat i`, but the atomic step returns `v`: "Application type mismatch:
  The argument `AStep.load i` …". Use R8 first. In `msi_realizes` the same mistake is reported at `hl`.
- **`tr ++ none.toList` is not `tr` for Lean.** `exact` says "type mismatch" and expects
  `Trace MStep (init n) (tr✝ ++ none.toList) s`. Use `simp` (R13).
- **`| store i w =>` in `msi_realizes`** gives "Unknown identifier `w`" as soon as you use `w`. `cases` has replaced it by
  the final value of the run, which prints as `s'✝`. Use R19.
- **`MStep.load i (by simp [hi])` without `(s := s')`** leaves the goal `¬Sys.st ?m i = MSI.I`: Lean does not know the
  state yet.
- **Induction on the goal itself.** Without `∧ Inv v s`, `ih` gives you some value `v` that has nothing to do with the
  state of the caches, and milestone 3 cannot be used (R16).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take apart `∃` or `∧` | `obtain ⟨v, ht, hv⟩ := ih` | R1 |
| one goal per step | `cases hs with \| getS_owner i j hi hj => … \| …` | R2 |
| give the new value and the atomic step | `refine ⟨v, .idle, ?_, ?_, ?_⟩` | R3 |
| close a goal by definitions and context | `grind [getS]` | R4 |
| use the premise of a clause | `fun hM => ?_` or `intro hM` | R5 |
| a `∀` fact at one index | `have hMi := hM i` | R6 |
| evaluate the new state, in `hM` and in the goal | `simp only [evict] at hM` ⊢ (one command, ending in the goal symbol) | R7 |
| replace the value in a label | `rw [h2 i h]` | R8 |
| two facts contradict each other | `exact absurd h h'` | R9 |
| is `k` the cache `i`? | `by_cases hki : k = i` | R10 |
| compute; prove `s.st i ≠ .I` from `hi` | `simp [names]`; `by simp [hi]` | R11 |
| the label determines the step | `cases ha` | R12 |
| add a silent step to a run | `have ht := h.snoc hs`, then `simp at ht` | R13 |
| is there an owner? | `by_cases hj : ∃ j, s.st j = .M` | R14 |
| no owner → the guard | `fun j hM => hj ⟨j, hM⟩` | R14 |
| let Lean find the state | `exact ⟨_, ht, …⟩` | R15 |
| prove more than the goal | `have hsim : ∃ v, … ∧ Inv v s := by …` | R16 |
| induct on a run | `induction h with \| nil => … \| snoc _ hs ih => …` | R17 |
| extend a run | `.snoc ht ha` | R18 |
| a value without a usable name | `have hw : ∀ w, … := by …`, then `hw _` | R19 |
| a step as a hypothesis | `have hl := MStep.load (s := s') i (by …)` | R20 |
| see the state | infoview | |
