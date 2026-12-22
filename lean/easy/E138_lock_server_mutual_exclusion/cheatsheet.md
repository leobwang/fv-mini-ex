# E138 · A lock server: an inductive invariant over reachable states: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `inductive`, `induction` and `cases`.
**New here:** a protocol as a state machine (`Init`, `Next`, `Reachable`), induction over a run
(`Relation.ReflTransGen`), an inductive invariant, and `Function.update` for per-client state. The later
protocol problems of this topic use the same pattern.

**The model.** A state `s : St` has two parts: the server's record `s.holder`, and one flag `s.inCS i` per
client. `Next s s'` lists the atomic actions, one constructor per action, and the hypothesis `h` of a
constructor is the action's *guard*: what must hold in `s` for the action to happen. Messages are not
modeled: granting the lock and entering the critical section are one step.

**Why an invariant.** An invariant is *inductive* when it holds in every initial state and every step keeps
it. Mutual exclusion alone is not inductive: in the state with `holder = none` and only client 0 inside, at
most one client is inside, but `grant 1` puts a second one in. No run reaches that state, but an induction
only knows what the invariant says. `Inv` also ties each flag to the server's record, which rules that state
out. So prove `Inv` by induction (Part 1), then read mutual exclusion off it (Part 2).

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`. `G : Prop` is a goal that
  the entry leaves alone.
- "closes" means the tactic leaves no goal.
- Entries that need a protocol use the guide's toy, four water tanks: `Tanks` has a `limit : ℕ` and a
  `level : Fin 4 → ℕ`; a `Pump` step is `fill k` or `raise`; `Start t` says the limit is 5 and all tanks are
  empty; `Safe t` is the invariant `∀ i, t.level i ≤ t.limit`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 3` | the clients 0, 1, 2 |
| `s.holder = some i`, `s.holder = none` | the server's record: client `i` has the lock; the lock is free |
| `s.inCS i = true` | client `i` is in its critical section |
| `Relation.ReflTransGen Next s₀ s` | zero or more steps lead from `s₀` to `s` |
| `b✝`, `c✝` | in the `tail` case: the states before and after the last step. `✝` marks a name you did not choose |
| `{ holder := some k, inCS := … }` | the state an action builds |
| `Function.update f k v` | the function `f` with its value at `k` replaced by `v` |
| `if i = k then v else w` | `v` when `i = k`, otherwise `w` |
| `case tail.grant` | the goal for a last step that is a `grant` |

---

## Part 1 · `lock_server_inv`

Statement: `Reachable s → Inv s`. In every reachable state, client `i` is in its critical section exactly
when the server's record names `i`. The proof is an induction on the run. At the start both sides are false.
For a step, compare client `i` with the client `k` that moved:

- `grant k`: if `i = k`, both sides become true. Otherwise `i` was not inside, because the lock was free, and
  it still is not.
- `release k`: if `i = k`, both sides become false. Otherwise `i` was not inside, because the record named
  `k`, and it still is not.

**R1 · `obtain ⟨x, ha, hb⟩ := h`** changes the **context**: it takes an `∃` and the `∧` under it apart. It
also looks through a definition, so it works on `hs : Reachable s` and on `h₀ : Init s₀` directly.
Placeholders: `{α : Type} (A B : α → Prop) (G : Prop)`; in the second row `(t : Tanks)`, with the pattern
`⟨hl, hz⟩`.

| Before | After |
|---|---|
| `h : ∃ x, A x ∧ B x ⊢ G` | `x : α, ha : A x, hb : B x ⊢ G` |
| `h : Start t ⊢ G` | `hl : t.limit = 5, hz : ∀ (i : Fin 4), t.level i = 0 ⊢ G` |

**R2 · `induction hr with | refl => ?_ | tail _ hstep ih => ?_`** changes the **goal list**: one goal per
rule of `Relation.ReflTransGen r a b`. `refl` is the run of zero steps, so its goal is about the start `a`.
`tail` is a run to some `b✝` followed by one step `hstep : r b✝ c✝`; its goal is about `c✝`, and `ih` is the
same goal for `b✝`. The `_` skips the run to `b✝`, which you do not need. You can also write each case's
proof in place of its `?_`. Placeholders: `{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` (case `refl`) |
| | `hstep : r b✝ c✝, ih : P b✝ ⊢ P c✝` (case `tail`) |

**R3 · `intro i`** changes the **goal and the context**: a goal that is a name for `∀ i, …` becomes the
statement at one `i`. No `unfold` is needed. Placeholders: `(t : Tanks)`.

| Before | After |
|---|---|
| `⊢ Safe t` | `i : Fin 4 ⊢ t.level i ≤ t.limit` |

In the exercise's `refl` case this leaves `s₀.inCS i = true ↔ s₀.holder = some i`. With `hn` and `hc` from
`h₀` (R1), `simp [hn, hc]` turns it into `false = true ↔ none = some i` and closes it, since both sides are
false.

**R4 · `cases hstep with | fill k h => ?_ | raise h => ?_`** changes the **goal list**: one goal per action.
The next state is replaced by the state the action builds, and the guard enters the context as `h`. In the
exercise the actions are `| grant k h` and `| release k h`. Placeholders:
`(t t' : Tanks) (P : Tanks → Prop) (hstep : Pump t t')`.

| Before | After |
|---|---|
| `hstep : Pump t t' ⊢ P t'` | `k : Fin 4, h : t.level k < t.limit ⊢ P { limit := t.limit, level := Function.update t.level k (t.level k + 1) }` (case `fill`) |
| | `h : t.limit < 100 ⊢ P { limit := t.limit + 1, level := t.level }` (case `raise`) |

**R5 · `have hi := ih i`** changes the **context**: it adds the old state's invariant at `i`. Like `intro`,
it looks through the name of the invariant. Placeholders: `(t : Tanks) (i : Fin 4) (G : Prop)`.

| Before | After |
|---|---|
| `ih : Safe t ⊢ G` | `ih : Safe t, hi : t.level i ≤ t.limit ⊢ G` |

**R6 · `simp only [Function.update_apply]`** changes the **goal**: the value of an updated function becomes
an `if`. The lemma is `Function.update f k v i = if i = k then v else f i`. `simp only` also reads a field
off a structure literal: `{ limit := m, level := f }.limit` becomes `m` (second row). Placeholders:
`{β : Type} (f : Fin 4 → β) (k i : Fin 4) (v : β) (P : β → Prop)`; in the second row `β` is `ℕ` and `(m : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f k v i)` | `⊢ P (if i = k then v else f i)` |
| `⊢ { limit := m, level := Function.update f k v }.level i ≤ { limit := m, level := Function.update f k v }.limit` | `⊢ (if i = k then v else f i) ≤ m` |

**R7 · `grind`** **closes** a goal that follows from the hypotheses by case splits and equalities. It splits
the `if`, and it knows that `some a = some b` means `a = b` and that `none = some b` is false. It does not
unfold your definitions, so do R3, R5 and R6 first. Placeholders: `(x : Option ℕ) (a b : ℕ)`.

| Before | After |
|---|---|
| `hx : x = none ⊢ (if a = b then some b else x) = some a ↔ a = b` | closed |

---

## Part 2 · `lock_server_mutual_exclusion`

Statement: if `s` is reachable and clients `i` and `j` are both in the critical section, then `i = j`. There
is no induction here. Start with `have hinv := lock_server_inv s hs`. By `Inv s`, the server's record
names `i` and it names `j`; one record holds one name.

**R8 · `have h₁ := (h i).1 ha`** changes the **context**: it adds the right side of an `↔` at `i`.
`(h i).1 : A i → B i` is the left-to-right half, and `(h i).2 : B i → A i` is the other one. In the exercise
`h` is `hinv : Inv s`. Placeholders: `(A B : Fin 4 → Prop) (G : Prop) (i : Fin 4)`.

| Before | After |
|---|---|
| `h : ∀ (i : Fin 4), A i ↔ B i, ha : A i ⊢ G` | `h₁ : B i ⊢ G` |

**R9 · `rw [h₁] at h₂`** changes the **context**: inside `h₂`, the left side of `h₁` is replaced by its right
side. Placeholders: `{α : Type} (x a b : α) (G : Prop)`.

| Before | After |
|---|---|
| `h₁ : x = a, h₂ : x = b ⊢ G` | `h₁ : x = a, h₂ : a = b ⊢ G` |

**R10 · `exact Option.some.inj h`** **closes** the goal. The lemma is `some a = some b → a = b`.
Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `h : some a = some b ⊢ a = b` | closed |

### Worked combinations (W1–W2, on the water tanks)

**W1** proves `CanReach t → Safe t`: R1, R2, then R3 with `simp` at the start, and R4–R7 for the steps.
Its goals after R2, and after R4:

```lean-goal
⊢ Safe t₀
⊢ Safe c✝
⊢ Safe { limit := b✝.limit, level := Function.update b✝.level k (b✝.level k + 1) }
⊢ Safe { limit := b✝.limit + 1, level := b✝.level }
```

**W2** uses W1 to bound the limit from one tank's level, with no second induction.

## Traps

- Induct on the run `hr`, not on `hs`: `hs : Reachable s` is an `∃`, so `induction hs with | refl …` fails
  with "Invalid alternative name `refl`: Expected `intro`". Take it apart first (R1).
- Do not start the induction in Part 2. With `hi` and `hj` in the context, `ih` becomes
  `b✝.inCS i = true → b✝.inCS j = true → i = j`, which is mutual exclusion alone, and `grant` does not keep
  that. In general, hypotheses about `s` turn into premises of `ih`.
- `Next (s : St)` has `s` as a parameter, so an action's pattern names only what follows: `| grant k h`.
  Writing `| grant s k h` fails with "Too many variable names provided".
- `grind` fails while `Inv` is still folded, and it fails without `hi`: `ih : Inv b✝` alone tells it nothing
  about client `i`.
- After R2 the context still shows the statement's `s`. It is a leftover name: the goal is about `s₀` or `c✝`.
- `t1 ; t2` runs `t2` on the first goal only. To run the same tactics on both actions, use `cases hstep <;>`
  or write one block per action.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take `Reachable s` apart | `obtain ⟨s₀, h₀, hr⟩ := hs` | R1 |
| split `Init s₀` | `obtain ⟨hn, hc⟩ := h₀` | R1 |
| induct over the run | `induction hr with \| refl => ?_ \| tail _ hstep ih => ?_` | R2 |
| prove `Inv` for one client | `intro i` | R3 |
| finish the initial state | `simp [hn, hc]` | TACTIC_STATES |
| one goal per action | `cases hstep with \| grant k h => ?_ \| release k h => ?_` | R4 |
| the old invariant at `i` | `have hi := ih i` | R5 |
| the updated flags at `i` | `simp only [Function.update_apply]` | R6 |
| case split `i = k` and finish | `grind` | R7 |
| the invariant of a reachable state | `have hinv := lock_server_inv s hs` | TACTIC_STATES |
| from "inside" to "recorded" | `have h₁ := (hinv i).1 hi` | R8 |
| replace `s.holder` in `h₂` | `rw [h₁] at h₂` | R9 |
| `some i = some j` gives `i = j` | `exact Option.some.inj h₂` | R10 |
| see the state | infoview | |
