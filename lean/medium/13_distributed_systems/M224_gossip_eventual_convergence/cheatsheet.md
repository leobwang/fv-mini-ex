# M224 · Fair gossip makes CRDT replicas converge: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E137 (the G-counter) and M218 (merge trees) are related, but
not needed. **New here:** a run of a system as a function of time, `Function.update`, the join of finitely
many states `Finset.univ.sup`, and `choose`.

- **A trace** is an infinite run: a function `σ` from time `t : ℕ` to the state of the whole system. Here
  `σ t i` is the state of replica `i` at time `t`.
- **Safety** says that nothing bad ever happens, at any time. **Liveness** says that something good happens
  at some time: its statement contains `∃ t`.
- **Fairness** is an assumption about the schedule. Without it, liveness is false: if nobody ever pushes,
  nothing converges.
- **Eventual convergence** is "there is a time `T` such that at all times `t ≥ T` the replicas agree".

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `apply` or `exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever
  it sits in a larger goal. `Q` is any statement about a time (`Q : ℕ → Prop`).
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket is a requirement on it (a
  *type class*): `[Preorder α]` and `[PartialOrder α]` say α has an order `≤`; `[SemilatticeSup α]` says that
  in addition every two elements have a least upper bound `⊔`; `[OrderBot α]` says there is a least element
  `⊥`; `[Fintype ι]` says `ι` has finitely many elements. `ℕ` meets the four order requirements, and `Fin n`
  and `Fin n × Fin n` are finite.
- The guide's toy traces are `Doubling` (a number that doubles), `BestPrice` (the lowest price so far) and
  `Levelling` (four water tanks; each step copies the level of one tank to another). Each is a definition of
  the form `∀ t, x (t + 1) = …`, like the exercise's `IsGossip`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `σ t i` | the state of replica `i` at time `t` |
| `sch t` | the pair (sender, receiver) of step `t` |
| `(sch t).1`, `(sch t).2` | the sender, the receiver |
| `(p.1, p.2).2` | the second part of a pair, that is `p.2`; Lean treats the two as the same |
| `a ⊔ b` | the merge: the least state above `a` and `b` |
| `Function.update f a v` | the function `f`, except that its value at `a` is now `v` |
| `if i = a then u else v` | `u` when `i = a`, otherwise `v` |
| `Finset.univ` | the set of all elements of a finite type, here of all replicas or all pairs |
| `Finset.univ.sup f` | the join of all the values `f i`. For `f : ι → ℕ` it is the largest value |
| `σ 0` | the function that gives each replica's initial state |
| `t ≥ T` | `T ≤ t` |
| `¬p.1 = p.2` | the same as `p.1 ≠ p.2` |
| `t✝` | a name you cannot type. In R1 it is the old `t`, no longer used |
| `case pos`, `case neg` | the goal where the condition is true, false |

---

## Part 1 · `gossip_mono` (a milestone)

Statement: `σ s i ≤ σ t i` whenever `s ≤ t`. A replica never forgets what it has seen.

**R1 · `induction t, hst using Nat.le_induction with | … => … | … => …`** changes the **goal list**: one
goal at the starting time `s`, and one for a step from `t` to `t + 1`, where the context has the statement for
`t`, called `ih`. `hst : s ≤ t` says that the induction starts at `s`. Write the proof of a case after its
`=>`, on indented lines, or write `=> ?_` to leave it as a goal for later. Placeholders:
`(Q : ℕ → Prop) (s t : ℕ) (hst : s ≤ t)`.

| Before | After |
|---|---|
| `hst : s ≤ t ⊢ Q t` | `⊢ Q s`, `hst : s ≤ t, ih : Q t ⊢ Q (t + 1)` |

**R2 · `exact le_rfl`** **closes** the goal `a ≤ a`. Placeholders: `{α : Type} [Preorder α] (a : α)`.

| Before | After |
|---|---|
| `⊢ a ≤ a` | no goals |

**R3 · `rw [hx t]`** changes the **goal**: the state at `t + 1` is replaced by the result of step `t`. Here
`hx : ∀ t, x (t + 1) = …`. It also works when the `∀` is hidden in a definition: in the guide `hx : Doubling x`,
in the exercise `hstep : IsGossip σ sch`. Placeholders: `(x : ℕ → ℕ) (hx : Doubling x) (t : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (x (t + 1))` | `⊢ P (2 * x t)` |

**R4 · `rw [Function.update_apply]`** changes the **goal**: the value of an updated function at `i` becomes an
`if`. Placeholders: `{α : Type} (f : Fin 4 → α) (a i : Fin 4) (v : α)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f a v i)` | `⊢ P (if i = a then v else f i)` |

**R5 · `split_ifs with hi`** changes the **goal list and the context**: one goal for each answer to the `if`,
with the answer as `hi`. Placeholders: `(A : Prop) [Decidable A] (u v : α)`; `[Decidable A]` says that Lean can
decide `A`, which holds for `i = j` in `Fin n`.

| Before | After |
|---|---|
| `⊢ P (if A then u else v)` | `hi : A ⊢ P u`, `hi : ¬A ⊢ P v` |

**R6 · `apply le_sup_of_le_left`, `apply le_sup_of_le_right`** change the **goal**: to be below a merge, it is
enough to be below one of its parts. If you already have `h : a ≤ b`, write `exact le_sup_of_le_left h`.
Placeholders: `{α : Type} [SemilatticeSup α] (a b c : α)`.

| Step | Before | After |
|---|---|---|
| `apply le_sup_of_le_left` | `⊢ a ≤ b ⊔ c` | `⊢ a ≤ b` |
| `apply le_sup_of_le_right` | `⊢ a ≤ b ⊔ c` | `⊢ a ≤ c` |

**W1: the best price never goes up.** `best (t + 1) = best t ⊓ offer t`, where `⊓` is the smaller of two (for
numbers Lean prints it as `min`). The step case, before and after R3:

```lean-goal
⊢ best (t + 1) ≤ best s
⊢ min (best t) (offer t) ≤ best s
```

`inf_le_of_left_le ih` closes it. This lemma does for `⊓` what R6 does for `⊔`.

---

## Part 2 · `gossip_le_join` (a milestone)

Statement: `σ t i ≤ Finset.univ.sup (σ 0)`. No replica ever holds more than what was there at the start. The
step is computed as in Part 1, with R3, R4, R5.

**R7 · `induction t generalizing i with | … => … | … => …`** changes the **goal list**: one goal for time 0 and
one for a step. With `generalizing i` the hypothesis `ih` holds for every `i`, not only for the one in the goal.
Placeholders: `(Q : ℕ → Fin 4 → Prop) (t : ℕ) (i : Fin 4)`.

| Before | After |
|---|---|
| `⊢ Q t i` | `⊢ Q 0 i`, `ih : ∀ (i : Fin 4), Q t i ⊢ Q (t + 1) i` |

**R8 · `Finset.le_sup (Finset.mem_univ i)`** proves that one value is below the join of all of them, so `exact`
with it **closes** that goal. `Finset.mem_univ i` is the proof that `i` is an element of `Finset.univ`. Lean
finds `f` from the goal. Placeholders:
`{ι α : Type} [Fintype ι] [SemilatticeSup α] [OrderBot α] (f : ι → α) (i : ι)`.

| Before | After |
|---|---|
| `⊢ f i ≤ Finset.univ.sup f` | no goals |

**R9 · `apply sup_le`** changes the **goal list**: a merge is below `c` when both parts are. Placeholders:
`{α : Type} [SemilatticeSup α] (a b c : α)`.

| Before | After |
|---|---|
| `⊢ a ⊔ b ≤ c` | `⊢ a ≤ c`, `⊢ b ≤ c` |

**W2: copying levels between tanks never exceeds the highest first level.** Step `t` sets tank `k t` to the
level of tank `m t`. The step case after R3, R4, and the two goals of R5:

```lean-goal
⊢ Function.update (x t) (k t) (x t (m t)) i ≤ 9
⊢ (if i = k t then x t (m t) else x t i) ≤ 9
⊢ x t (m t) ≤ 9
⊢ x t i ≤ 9
```

The third goal is about tank `m t`, not `i`. That is why R7 needs `generalizing i`: then `ih (m t)` closes it.

---

## Part 3 · `gossip_converges`

Statement: there is a time `T` such that at all times `t ≥ T` every replica `j` has
`σ t j = Finset.univ.sup (σ 0)`. First show that each initial state reaches each replica at *some* time. Then
take the latest of these times. Part 1 says that what has arrived stays, and Part 2 that nothing else arrives.

### One pair of replicas

**R10 · `by_cases hA : A`** changes the **goal list and the context**: the same goal twice, once with `A` and
once with its negation. Placeholders: `(A G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hA : A ⊢ G`, `hA : ¬A ⊢ G` |

**R11 · `obtain ⟨t, ht⟩ := e`** changes the **context**: from `e : ∃ t, Q t` you get a time `t` and the proof
`ht` that it has the property. `e` can also be a hypothesis applied to arguments. Placeholders:
`(Q : ℕ → Prop) (e : ∃ t, Q t) (G : Prop)`.

| Before | After |
|---|---|
| `e : ∃ t, Q t ⊢ G` | `t : ℕ, ht : Q t ⊢ G` |

**R12 · `rw [Function.update_self]`** changes the **goal**: the updated function at the updated place itself is
the new value. There is no `if`, because the two places are the same. Placeholders:
`{α : Type} (f : Fin 4 → α) (a : Fin 4) (v : α)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f a v a)` | `⊢ P v` |

### One time for all pairs

**R13 · `choose τ hτ using e`** changes the **context**: from "for every `i` there is a time" it makes a
function `τ` that gives a time for every `i`, and the proof `hτ` that these times are right. Placeholders:
`{ι : Type} (D : ι → ℕ → Prop) (e : ∀ i, ∃ t, D i t)`. The index type `ι` can be a type of pairs.

| Before | After |
|---|---|
| `e : ∀ (i : ι), ∃ t, D i t ⊢ G` | `τ : ι → ℕ, hτ : ∀ (i : ι), D i (τ i) ⊢ G` |

**R14 · `intro t ht`** on `∀ t ≥ T, …` changes the **goal and the context**: it fixes a time and names the
proof that it is late enough. `∀ b ∈ s, …` works the same way; write `_` for a proof you do not need.
Placeholders: `(Q : ℕ → Prop) (T : ℕ)`.

| Before | After |
|---|---|
| `⊢ ∀ t ≥ T, Q t` | `t : ℕ, ht : t ≥ T ⊢ Q t` |

### The equation

**R15 · `apply le_antisymm`** changes the **goal list**: to prove an equation, prove `≤` in both directions.
Placeholders: `{α : Type} [PartialOrder α] (a b : α)`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ a ≤ b`, `⊢ b ≤ a` |

**R16 · `apply Finset.sup_le`** changes the **goal**: the join of all values is below `c` when each value is.
Placeholders: `{ι α : Type} [Fintype ι] [SemilatticeSup α] [OrderBot α] (f : ι → α) (c : α)`.

| Before | After |
|---|---|
| `⊢ Finset.univ.sup f ≤ c` | `⊢ ∀ b ∈ Finset.univ, f b ≤ c` |

**R17 · `exact le_trans h₁ h₂`** **closes** `a ≤ c`, from `h₁ : a ≤ b` and `h₂ : b ≤ c`. The arguments can be
other proofs, such as R8 or a milestone. Placeholders: `{α : Type} [Preorder α] (a b c : α)`.

| Before | After |
|---|---|
| `h₁ : a ≤ b, h₂ : b ≤ c ⊢ a ≤ c` | no goals |

**W3: one deadline for all workers.** Each worker finishes at some time and stays finished. After R13, the
witness `Finset.univ.sup τ`, R14, and the fact `hle`:

```lean-goal
⊢ ∃ T, ∀ t ≥ T, ∀ (i : ι), Done i t
⊢ ∀ t ≥ Finset.univ.sup τ, ∀ (i : ι), Done i t
⊢ Done i t
```

| Step | Before | After |
|---|---|---|
| `have hle : τ i ≤ t := le_trans (Finset.le_sup (Finset.mem_univ i)) ht` | `ht : t ≥ Finset.univ.sup τ ⊢ Done i t` | `hle : τ i ≤ t ⊢ Done i t` |

**W4: if one value is above all the others, it is the join.** R15 gives two goals. R16 with `intro` closes the
first, and R8 the second:

```lean-goal
⊢ Finset.univ.sup f = f k
⊢ Finset.univ.sup f ≤ f k
⊢ f k ≤ Finset.univ.sup f
```

---

## Traps

- Plain `induction t with` in `gossip_mono` starts at 0, not at `s`. The hypothesis becomes
  `ih : s ≤ t → σ s i ≤ σ t i`, and you must treat `s = t + 1` separately. Use R1.
- `induction t with` without `generalizing i` in `gossip_le_join` gives `ih` for the replica `i` only. After
  `apply sup_le`, `exact ih` then fails in both goals. For the receiver: "Type mismatch: ih has type
  σ t i ≤ Finset.univ.sup (σ 0) but is expected to have type σ t (sch t).2 ≤ Finset.univ.sup (σ 0)". For the
  sender it is the same message with `(sch t).1`. `rw [← hi]` repairs the receiver goal, but nothing repairs the
  sender goal: `ih` says nothing about that replica. With an argument, `exact ih _`, the message is "Function
  expected at ih", because `ih` is no longer a `∀`. Use R7.
- `rw [Function.update_apply]` before `rw [hstep t]` fails with "Did not find an occurrence of the pattern
  Function.update ?f ?a' ?b ?a". The goal still says `σ (t + 1) i`, with no update in it.
- In the receiver case of `gossip_mono`, `le_sup_of_le_left ih` needs `σ t i` in the goal, but the goal says
  `σ t (sch t).2`. With `hi : i = (sch t).2`, `rw [← hi]` writes `i` there. `rw [hi]` goes the wrong way: it
  also removes `i` from the left side, and `ih` no longer fits.
- `split_ifs` without `with hi` leaves the condition with the name `h✝`, which you cannot use.
- `Finset.le_sup i` gives "Application type mismatch: The argument i has type Fin n of sort `Type` but is
  expected to have type i ∈ Finset.univ". The argument is a proof of membership: `Finset.mem_univ i`.
- `obtain ⟨t, ht⟩ := hfair p.1 p.2` gives "Tactic `rcases` failed: … is not an inductive datatype". Fairness is
  only about *different* replicas, so it needs a third argument, the proof `hp` of `¬p.1 = p.2`.
- The push happens *during* step `t`, so its effect is in the state at `t + 1`. With the witness `t`, the goal is
  `σ 0 p.1 ≤ σ t p.2`, and `rw [hstep t]` finds no `σ (t + 1)`.
- `rw [Function.update_self]` before `rw [ht]` fails with "Did not find an occurrence of the pattern": the update
  is at `(sch t).2`, and only `ht` says that this is `p.2`.
- After `rw [hp]` in the case of equal replicas, `rw` closes `a ≤ a` by itself. An extra `exact le_rfl` gives
  "No goals to be solved".
- `choose τ hτ using hfair` gives `τ : (i j : Fin n) → i ≠ j → ℕ`, which asks for a proof as third argument, and
  `Finset.univ.sup τ` is a type mismatch. Prove `hreach`, for all pairs, first.
- `τ` takes one pair: `τ (i, j)`, not `τ i j` ("The argument i has type Fin n but is expected to have type
  Fin n × Fin n").
- `Finset.le_sup (Finset.mem_univ (i, j))` proves `τ (i, j) ≤ Finset.univ.sup τ`, not `τ (i, j) ≤ t`. Chain it
  with `ht` (R17). `omega` does not find this step: it does not know what `Finset.univ.sup` is.
- `apply le_trans` leaves three goals, two of them with an unknown middle value `?a.b✝`. Give both inequalities
  at once: `exact le_trans h₁ h₂`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about all `t ≥ s` | `induction t, hst using Nat.le_induction with \| base => … \| succ t hst ih => …` | R1 |
| a fact about all `t` and all `i` at once | `induction t generalizing i with \| zero => … \| succ t ih => …` | R7 |
| the state after one step | `rw [hx t]` | R3 |
| an updated function at any place | `rw [Function.update_apply]`, then `split_ifs with hi` | R4, R5 |
| an updated function at the updated place | `rw [Function.update_self]` | R12 |
| `a ≤ a` | `exact le_rfl` | R2 |
| `a ≤ b ⊔ c` | `exact le_sup_of_le_left h` / `exact le_sup_of_le_right h` | R6 |
| `a ⊔ b ≤ c` | `apply sup_le` | R9 |
| `f i ≤ Finset.univ.sup f` | `exact Finset.le_sup (Finset.mem_univ i)` | R8 |
| `Finset.univ.sup f ≤ c` | `apply Finset.sup_le`, then `intro b _` | R16, R14 |
| two cases | `by_cases hA : A` | R10 |
| use an `∃` | `obtain ⟨t, ht⟩ := e` | R11 |
| `∀ i, ∃ t, …` → a function of `i` | `choose τ hτ using e` | R13 |
| the latest of finitely many times | `Finset.univ.sup τ` | R13, R8 |
| `∀ t ≥ T, …` | `intro t ht` | R14 |
| `a = b` from two inequalities | `apply le_antisymm` | R15 |
| `a ≤ b`, `b ≤ c` → `a ≤ c` | `exact le_trans h₁ h₂` | R17 |
| see the state | infoview | |
