# M219 · PN-counter: the full merge is exact, a single replica is not: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), E137 (`⊔` as the merge of a counter) and E138 (a protocol as
a state machine, and induction over a run). Their tactics are repeated here. **New here:** finding the
inductive invariant yourself, per-replica states that are structures, the least upper bound of a finite family
(`Finset.sup`), and a concrete run as a counterexample.

**The model.** `s.r i` is the state of replica `i`. The totals `s.inc j` and `s.dec j` are *ghost*: they exist
only for the proof. An action of `Next` has no guard, so a replica may act at any time. `pull k l` reads the
current state of `l` in one step. A real message could carry an older state of `l`; that is not modeled.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`. `G : Prop` is a goal that
  the entry leaves alone.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket is a requirement on `α` (a
  *type class*); the entry says which familiar types meet it.
- Entries that need a protocol use the guide's toy, four water tanks: `Tanks` has a `limit : ℕ` and a
  `level : Fin 4 → ℕ`; a `Pump` step is `fill k` or `raise`; `Start t` says `t = tanks₀` (limit 5, all empty);
  `Capped t` is the invariant `(∀ i, t.level i ≤ 100) ∧ t.limit ≤ 100`. For the exercise, read `Next` for
  `Pump`, `incr k`, `decr k`, `pull k l` for its actions, `zeroSt` for `tanks₀`, and `Inv` for `Capped`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `(s.r i).P j` | the increments made at replica `j` that replica `i` has seen; `(s.r i).N j` counts decrements |
| `s.inc j`, `s.dec j` | the true totals made at replica `j` |
| `f ⊔ g` | for functions: the larger value at every index. On numbers Lean prints `max a b` |
| `Finset.univ.sup fun i => (s.r i).P` | the least upper bound of the three functions `(s.r i).P`: the largest value in every slot |
| `Relation.ReflTransGen Next s₀ s` | zero or more steps lead from `s₀` to `s` |
| `b✝`, `c✝` | in the `tail` case: the states before and after the last step. `✝` marks a name you did not choose |
| `Function.update f k v` | the function `f` with its value at `k` replaced by `v` |
| `(if i = k then { P := …, N := … } else b✝.r i).P j` | slot `j` of the new state of replica `i`: rebuilt if `i` moved, unchanged otherwise |
| `↑(s.inc j)` | the natural number `s.inc j` as an integer |
| `case tail.pull.left` | the goal for a last step `pull`, first conjunct of `Inv` |

---

## Part 1 · `Inv` (milestone 1)

You write this definition. An invariant is *inductive* when it holds at the start and every action keeps it.
Theorem (1) compares the merged slots with the true totals, so `Inv` must say how a replica's slots relate to
them. The SKELETON names two roles. To test a candidate, try to prove milestone 2 with it, and read the goal
of the action that gets stuck: it shows the missing fact.

**W1: finding an invariant from a stuck goal.** On the tanks, the claim is that no level is ever above 100. Try
the claim alone as the invariant. For the action `fill k` at tank `i`, R6 and R7 lead to the case `i = k`:

```lean-goal
⊢ Function.update t.level k (t.level k + 1) i ≤ 100
⊢ (if i = k then t.level k + 1 else t.level i) ≤ 100
⊢ t.level k + 1 ≤ 100
```

The guard gives only `t.level k < t.limit`, and the claim says nothing about `t.limit`. So the invariant
needs a second conjunct, `t.limit ≤ 100`, and then every action must keep that one too. This gives `Capped`.

---

## Part 2 · `inv_of_reachable` (milestone 2)

Statement: `Reachable s → Inv s`. The proof is an induction on the run, with one case per action and one goal
per conjunct of your `Inv`.

### Induction over the run

**R1 · `obtain ⟨x, ha, hb⟩ := h`** changes the **context**: it takes an `∃` and the `∧` under it apart. It
also looks through a definition, so it works on `hs : Reachable s` and on `ih : Inv b✝` directly.
Placeholders: `{α : Type} (A B : α → Prop) (G : Prop)`; in the second row `(t : Tanks)`, with the pattern
`⟨hlev, hlim⟩`.

| Before | After |
|---|---|
| `h : ∃ x, A x ∧ B x ⊢ G` | `x : α, ha : A x, hb : B x ⊢ G` |
| `h : Capped t ⊢ G` | `hlev : ∀ (i : Fin 4), t.level i ≤ 100, hlim : t.limit ≤ 100 ⊢ G` |

**R2 · `induction hr with | refl => ?_ | tail _ hstep ih => ?_`** changes the **goal list**: one goal per
rule of `Relation.ReflTransGen r a b`. `refl` is the run of zero steps, so its goal is about the start `a`.
`tail` is a run to some `b✝` followed by one step `hstep : r b✝ c✝`; its goal is about `c✝`, and `ih` is the
same goal for `b✝`. You can also write each case's proof in place of its `?_`. Placeholders:
`{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` (case `refl`) |
| | `hstep : r b✝ c✝, ih : P b✝ ⊢ P c✝` (case `tail`) |

**R3 · `subst h`** changes the **goal and the context**: with `h : x = a`, every `x` becomes `a`, and `h` and
`x` disappear. It looks through a definition: `Start t` is a name for `t = tanks₀`, as `Init s` is for
`s = zeroSt`. After it, `simp` with the names of the invariant and of the start state closes the `refl` case.
Placeholders: `(t : Tanks) (P : Tanks → Prop)`.

| Before | After |
|---|---|
| `t : Tanks, h : Start t ⊢ P t` | `⊢ P tanks₀` |

**R4 · `cases hstep with | fill k h => ?_ | raise h => ?_`** changes the **goal list**: one goal per action.
The next state is replaced by the state the action builds. The actions of the exercise have no guard, so their
patterns are `| incr k`, `| decr k` and `| pull k l`. Placeholders:
`(t t' : Tanks) (P : Tanks → Prop) (hstep : Pump t t')`.

| Before | After |
|---|---|
| `hstep : Pump t t' ⊢ P t'` | `k : Fin 4, h : t.level k < t.limit ⊢ P { limit := t.limit, level := Function.update t.level k (t.level k + 1) }` (case `fill`) |
| | `h : t.limit < 100 ⊢ P { limit := t.limit + 1, level := t.level }` (case `raise`) |

If several actions have the same proof, list their patterns before one `=>`. The proof then runs once per
action, so it is written once: `| fill k h | raise h => grind` (here with the goal `t.limit ≤ t'.limit`).

| Before | After |
|---|---|
| `hstep : Pump t t' ⊢ t.limit ≤ t'.limit` | `⊢ t.limit ≤ { limit := t.limit, level := Function.update t.level k (t.level k + 1) }.limit` (case `fill`) |
| | `⊢ t.limit ≤ { limit := t.limit + 1, level := t.level }.limit` (case `raise`) |

### One action, one conjunct

**R5 · `constructor`** changes the **goal list**: one goal for each half of an `∧`. It looks through a name, so
`Inv …` needs no `unfold`. For more than two conjuncts use `refine ⟨?_, ?_, …⟩`. Placeholders: `(t : Tanks)`.

| Before | After |
|---|---|
| `⊢ Capped t` | `⊢ ∀ (i : Fin 4), t.level i ≤ 100`, `⊢ t.limit ≤ 100` |

**R6 · `simp only [Function.update_apply]`** changes the **goal**: the value of an updated function becomes
an `if`. The lemma is `Function.update f k v i = if i = k then v else f i`. `simp only` also reads a field off
the new state. Add a definition's name to unfold it in the same step. Placeholders:
`{β : Type} (f : Fin 4 → β) (k i : Fin 4) (v : β) (P : β → Prop)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f k v i)` | `⊢ P (if i = k then v else f i)` |

**R7 · `split_ifs with h`** changes the **goal list**: a goal that contains `if c then … else …` becomes one
goal with `h : c` and one with `h : ¬c`. It splits every `if` that it finds, so two conditions give up to four
goals. Without `with h` the hypotheses get names like `h✝`, and `grind` still uses them. Placeholders:
`(c : Prop) [Decidable c] (t u : Tanks) (P : ℕ → Prop)`; `[Decidable c]` says that Lean can compute whether
`c` holds, which it can for `i = k` on `Fin 3`.

| Before | After |
|---|---|
| `⊢ P (if c then t else u).limit` | `h : c ⊢ P t.limit`, `h : ¬c ⊢ P u.limit` |

**R8 · `grind`** **closes** a goal that follows from the hypotheses by equalities, linear arithmetic and case
splits. It chooses the instances of a `∀ i, …` hypothesis by itself, and it reads fields off structure
literals. Placeholders: `(f : Fin 4 → Tanks) (i k : Fin 4)`.

| Before | After |
|---|---|
| `h : ∀ (i : Fin 4), (f i).limit ≤ 9, hk : (f k).limit ≤ 8 ⊢ { limit := (f k).limit + 1, level := (f i).level }.limit ≤ 9 ∧ (f i).limit ≤ 9` | no goals |

**R9 · `grind [Pi.sup_apply]`** **closes** the goal as R8 does, and may also use the lemma in the brackets:
`(f ⊔ g) i = f i ⊔ g i`, where `⊔` on numbers is `max`. Without the lemma, `grind` treats `(f ⊔ g) i` as an
unknown number. Placeholders: `{ι : Type} (f g : ι → ℕ) (i : ι) (m : ℕ)`.

| Before | After |
|---|---|
| `hf : f i ≤ m, hg : g i ≤ m ⊢ (f ⊔ g) i ≤ m` | no goals |

### Worked combinations (W2–W3, on the tanks)

**W2** proves `CanReach t → Capped t`: R1, R2, R3 at the start, R1 on `ih`, R4, then R5–R8 in each action.
Its goals after R2, and after R4:

```lean-goal
⊢ Capped t₀
⊢ Capped c✝
⊢ Capped { limit := b✝.limit, level := Function.update b✝.level k (b✝.level k + 1) }
⊢ Capped { limit := b✝.limit + 1, level := b✝.level }
```

**W3: an updated function whose values are structures.** Here `f : Fin 4 → Tanks`, and system `k` gets one more
unit in its tank `k`. The goals after R6, and the two after R7. `grind` (R8) closes each of the last two, but
fails on the first:

```lean-goal
⊢ (if i = k then { limit := (f k).limit, level := Function.update (f k).level k ((f k).level k + 1) } else f i).level j ≤ 9
⊢ { limit := (f k).limit, level := Function.update (f k).level k ((f k).level k + 1) }.level j ≤ 9
⊢ (f i).level j ≤ 9
```

---

## Part 3 · `sup_eq_totals` (milestone 3)

Statement: take a function `f i : Fin 3 → ℕ` for each replica `i`, and totals `t`. If no `f i` is above `t` in
any slot, and `f j` equals `t` in slot `j`, then the least upper bound of the three functions is `t`. You use it
once for the `P` slots and once for the `N` slots.

**R10 · `apply le_antisymm`** changes the **goal list**: an equality becomes two inequalities. Placeholders:
`{α : Type} [PartialOrder α] (a b : α)` (α has an order `≤`; ℕ and functions into ℕ qualify).

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ a ≤ b`, `⊢ b ≤ a` |

**R11 · `apply Finset.sup_le`** changes the **goal**: `s.sup f` is the least upper bound of the values `f b`
for `b ∈ s`, so it is below `a` when every one of them is. The next step is `intro b hb`. Placeholders:
`{α β : Type} [SemilatticeSup α] [OrderBot α] (s : Finset β) (f : β → α) (a : α)` (α has least upper bounds
`⊔` and a least element; ℕ and functions into ℕ qualify).

| Before | After |
|---|---|
| `⊢ s.sup f ≤ a` | `⊢ ∀ b ∈ s, f b ≤ a` |

**R12 · `intro j` on `f ≤ g`** changes the **goal**: one function is below another when it is at every index,
and `intro` looks through that definition. In the other direction, a hypothesis `h : f ≤ g` gives `h j` (second
row, `have hj := h j`). Placeholders: `{ι : Type} (f g : ι → ℕ) (j : ι)`.

| Before | After |
|---|---|
| `⊢ f ≤ g` | `j : ι ⊢ f j ≤ g j` |
| `h : f ≤ g ⊢ G` | `h : f ≤ g, hj : f j ≤ g j ⊢ G` |

**R13 · `have h := Finset.le_sup (f := f) hb`** changes the **context**: each value `f b` with `hb : b ∈ s` is
below the least upper bound. For `s = Finset.univ`, the set of all elements, write `Finset.mem_univ b` for
`hb`. Name `f` with `(f := f)`: in a `have` nothing else tells Lean which function you mean. Placeholders:
`{α β : Type} [SemilatticeSup α] [OrderBot α] [Fintype β] (f : β → α) (b : β)` (`[Fintype β]`: β has finitely
many elements).

| Before | After |
|---|---|
| `⊢ G` | `h : f b ≤ Finset.univ.sup f ⊢ G` |

**W4: a maximum that one member reaches.** Four heights are at most 8849, and `height 2 = 8849`. The goals before
and after R10 (R11 proves the first inequality, R13 the second):

```lean-goal
⊢ Finset.univ.sup height = 8849
⊢ Finset.univ.sup height ≤ 8849
⊢ 8849 ≤ Finset.univ.sup height
```

---

## Part 4 · `full_merge_exact`

Statement: in every reachable state, `value (fullMerge s) = trueCount s`. There is no induction here. Your
`Inv s` comes from milestone 2, and milestone 3 turns it into two equations about the merged slots.

**R14 · `apply foo`** changes the **goal list**: when the goal is the conclusion of `foo`, one goal is left per
hypothesis of `foo`. Lean finds the arguments by comparing the two statements. In the exercise `foo` is
milestone 3. Placeholders: `{α : Type} (A B : α → Prop) (C : α → α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `foo : ∀ (x y : α), A x → B y → C x y ⊢ C a b` | `⊢ A a`, `⊢ B b` |

**R15 · `exact (h i j).1`** **closes** the goal: `h i j` is the statement at `i` and `j`, and `.1` is the first
half of its `∧`. `.2` is the second half. Placeholders: `{ι : Type} (A B : ι → ι → Prop) (i j : ι)`.

| Before | After |
|---|---|
| `h : ∀ (i j : ι), A i j ∧ B i j ⊢ A i j` | no goals |

**R16 · `unfold D E`** changes the **goal**: several defined names are replaced by their bodies. Placeholders:
`spare t := 4 * t.limit - total t` and `total t := ∑ i, t.level i`, for `(t : Tanks)`.

| Before | After |
|---|---|
| `⊢ P (spare t)` | `⊢ P (4 * t.limit - ∑ i, t.level i)` |

In the exercise the goal then contains `{ P := Finset.univ.sup …, N := … }.P j`. You need not simplify it:
`rw [hP, hN]` rewrites inside the braces, and the `rfl` that `rw` tries at the end reads the fields.

---

## Part 5 · `single_replica_not_exact`

Statement: some reachable state `s` has a replica that reports more than `trueCount s` and one that reports less.
You give the state by giving the run that leads to it.

**R17 · `refine ⟨_, h, ?_⟩`** changes the **goal**: you leave the witness as `_`, and Lean reads it off the type
of `h`. Placeholders: `{α : Type} (A B : α → Prop) (a : α)`.

| Before | After |
|---|---|
| `h : A a ⊢ ∃ x, A x ∧ B x` | `h : A a ⊢ B a` |

**R18 · `.tail (.single h₁) h₂`** **closes** the goal: a run of two steps.
`Relation.ReflTransGen.single` turns one step into a run, and `Relation.ReflTransGen.tail` adds a step at the
end. The short forms with a leading dot work where Lean already expects a run. Each step is a constructor of
the step relation, also with a leading dot: `.fill 2 …` on the tanks (W5), `.pull 0 1` in the exercise.
Placeholders: `{α : Type} (r : α → α → Prop) (a b c : α)`.

| Before | After |
|---|---|
| `h₁ : r a b, h₂ : r b c ⊢ Relation.ReflTransGen r a c` | no goals |

**R19 · `decide`** **closes** a concrete statement by computing it. It unfolds your definitions, evaluates
updates, and adds up sums over `Fin n`, also in ℤ. If the statement is false, the error says so. It needs a
goal with no variables.

| Before | After |
|---|---|
| `⊢ ∑ i, ↑(Function.update tanks₀.level 2 7 i) < 8` | no goals |

**W5: a concrete run as a witness.** On the tanks: raise the limit, then fill tank 2. The goal before R17 is

```lean-goal
⊢ ∃ t, CanReach t ∧ t.level 2 < t.limit ∧ t.level 0 < t.level 2
```

After it, two goals are left about the state at the end of the run, and `decide` closes both.

---

## Traps

- With only the bounds in `Inv`, milestone 2 goes through, but theorem (1) does not. With only the own-slot
  equations, `pull` gets stuck. If an action's goal looks false, add to `Inv`; do not fight the goal.
- `grind` right after R6 fails for most conjuncts, in each of the three actions. Split the `if` between the
  two replica states first (R7). On simpler goals `grind` can do without the split.
- `grind` does not look inside `Inv`. With `ih : Inv b✝` still folded it fails; split `ih` first (R1), or write
  `grind [Inv]`.
- For `pull`, `simp only [Function.update_apply]` leaves `merge …` folded, and then `grind [Pi.sup_apply]`
  fails. Write `simp only [Function.update_apply, merge]`.
- When `grind` fails it prints a very long report. Read only the hypotheses above the first `⊢ False`: they
  describe the case it could not close.
- Induct on the run `hr`, not on `hs`: `hs : Reachable s` is an `∃`, so `induction hs with | refl …` fails with
  "Invalid alternative name `refl`: Expected `intro`". Take it apart first (R1).
- `have h := Finset.le_sup (Finset.mem_univ j)` fails with "typeclass instance problem is stuck". Add
  `(f := f)`.
- `rw [hP]` before `unfold` fails with "Did not find an occurrence of the pattern": the least upper bound is
  hidden inside `fullMerge` (R16).
- `decide` on the whole of `∃ (s : St) (i j : Fin 3), …` fails with "failed to synthesize Decidable …": Lean
  has no way to search all states. Give the witnesses first (R17).
- In Part 5 the two goals print the whole state, about 100 lines each. `decide` does not mind.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take an `∃` or an invariant apart | `obtain ⟨…⟩ := h` | R1 |
| induct over a run | `induction hr with \| refl => ?_ \| tail _ hstep ih => ?_` | R2 |
| replace the start state by its value | `subst h` | R3 |
| one goal per action | `cases hstep with \| fill k h => ?_ \| raise h => ?_` | R4 |
| one proof for several actions | `\| fill k h \| raise h => …` | R4 |
| one goal per conjunct of a named invariant | `constructor` | R5 |
| an updated function at `i` | `simp only [Function.update_apply]` | R6 |
| case split on every `if` | `split_ifs` | R7 |
| finish by arithmetic and equalities | `grind` | R8 |
| the same, with a `⊔` of functions | `grind [Pi.sup_apply]` | R9 |
| `a = b` from two inequalities | `apply le_antisymm` | R10 |
| `s.sup f ≤ a` | `apply Finset.sup_le` | R11 |
| `f ≤ g` for functions, slot by slot | `intro j`; from `h : f ≤ g`, `h j` | R12 |
| `f b ≤ Finset.univ.sup f` | `Finset.le_sup (f := f) (Finset.mem_univ b)` | R13 |
| use a lemma whose conclusion is the goal | `apply foo` | R14 |
| half of an `∧` under `∀` | `(h i j).1`, `(h i j).2` | R15 |
| open definitions | `unfold D E` | R16 |
| let Lean find a witness | `refine ⟨_, h, ?_⟩` | R17 |
| a run of two steps | `.tail (.single h₁) h₂` | R18 |
| compare concrete numbers | `decide` | R19 |
| see the state | infoview | |
