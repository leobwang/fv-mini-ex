# E135 · Majority quorums intersect: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `rw`, `exact` and `apply`. **New here:** Mathlib's
finite sets (`Finset`) and their sizes, and the quorum vocabulary that the distributed-systems topic
uses:

- **Processes** (also called nodes, replicas or acceptors) are the elements of
  `Fin n = {0, …, n - 1}`, where `n : ℕ` is the number of processes.
- **A quorum** is a set of processes whose replies are enough for a protocol to go on. It is a
  `Finset (Fin n)`: a finite set, with no order and no repeated members.
- **A majority quorum** has more than half of the processes. This is written `n < 2 * Q.card` rather
  than `n / 2 < Q.card`, so no division on `ℕ` appears. Exactly half is not enough: `{0, 1}` and
  `{2, 3}` are disjoint halves of `Fin 4`.
- **Why the overlap matters:** if one majority stored a value and you later ask any majority, at least
  one process you ask has seen that value.

## How to read an entry

Each entry is one tactic, or one lemma used with `apply`, `exact` or `rw`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the
proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- `{α : Type} [Fintype α]` is any type with finitely many elements, and `[DecidableEq α]` is any type
  whose elements can be tested for equality, which `∩` needs (both are *type classes*). `Fin n` meets
  both.
- The guide's `Big S` (a set `S : Finset (Fin 10)` with `5 < S.card`) plays the role of the exercise's
  `IsMajority`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Finset (Fin n)` | a finite set of processes |
| `IsMajority Q` | `Q` is a majority quorum; its body is `n < 2 * Q.card` |
| `Q.card` | the number of members of `Q`, a natural number |
| `Q₁ ∩ Q₂` | the set of processes in both `Q₁` and `Q₂` |
| `(Q₁ ∩ Q₂).Nonempty` | the set has a member: `∃ p, p ∈ Q₁ ∩ Q₂` |
| `s ⊆ t` | every member of `s` is in `t` |
| `Finset.univ` | the set of all elements of a finite type; here, all `n` processes |
| `Fintype.card α` | the number of elements of the type `α` |

---

## Part 1 · `majority_quorums_intersect`

Statement: for every `n`, if `Q₁` and `Q₂` are majority quorums, then `(Q₁ ∩ Q₂).Nonempty`. The argument
is counting: both sets lie inside the set of all `n` processes, and their sizes add up to more than
`n`, so they cannot be disjoint.

### Unfolding the definition

**R1 · `unfold D at h`** changes the **context**: in the hypothesis `h`, the defined name `D` is replaced
by its body. `unfold D at h₁ h₂` does two hypotheses in one step. Placeholders:
`(S : Finset (Fin 10)) (G : Prop) (hS : Big S)`.

| Before | After |
|---|---|
| `hS : Big S ⊢ G` | `hS : 5 < S.card ⊢ G` |

### From an overlap to a count

**R2 · `apply Finset.inter_nonempty_of_card_lt_card_add_card hts hus`** changes the **goal**: "`t` and `u`
overlap" becomes an inequality between sizes. The lemma is
`t ⊆ s → u ⊆ s → s.card < t.card + u.card → (t ∩ u).Nonempty`. The two subset facts are given, and `apply`
makes the last hypothesis the new goal. The big set `s` is not in the goal, so Lean learns it from
`hts` and `hus`. Placeholders:
`{α : Type} [DecidableEq α] (s t u : Finset α) (hts : t ⊆ s) (hus : u ⊆ s)`.

| Before | After |
|---|---|
| `⊢ (t ∩ u).Nonempty` | `⊢ s.card < t.card + u.card` |

**R3 · `exact Finset.subset_univ s`** **closes** the goal. The lemma is
`Finset.subset_univ s : s ⊆ Finset.univ`. The term `Finset.subset_univ s` can also be passed straight to
another lemma, such as the one in R2. Placeholders: `{α : Type} [Fintype α] (s : Finset α)`.

| Goal | Closed by |
|---|---|
| `⊢ s ⊆ Finset.univ` | `exact Finset.subset_univ s` |

### The number of processes

**R4 · `rw [Finset.card_univ]`** changes the **goal**. The lemma is
`Finset.card_univ : Finset.univ.card = Fintype.card α`: the size of the set of all elements is the size
of the type. Placeholders: `{α : Type} [Fintype α] (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P Finset.univ.card` | `⊢ P (Fintype.card α)` |

**R5 · `rw [Fintype.card_fin]`** changes the **goal**. The lemma is
`Fintype.card_fin n : Fintype.card (Fin n) = n`. Placeholders: `(n : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (Fintype.card (Fin n))` | `⊢ P n` |

`Finset.card_fin n : Finset.univ.card = n` does R4 and R5 in one step for `Fin n`.

### Arithmetic

**R6 · `omega`** **closes** a goal that is a linear equation or inequality over `ℕ` or `ℤ` and follows
from the hypotheses in the context. It understands `+`, `-`, multiplication by a numeral, `<`, `≤` and
`=`. Anything else, such as `S.card`, is one unknown number to it. Placeholders:
`(a b c : ℕ) (ha : c < 3 * a) (hb : c < 3 * b)`.

| Goal | Closed by |
|---|---|
| `ha : c < 3 * a, hb : c < 3 * b ⊢ c < a + 2 * b` | `omega` |

**W1 · a big set and a set of 5 nodes out of 10 overlap** (guide W1): R1, R2 with R3 for each set, R4,
R5, then R6 closes the last line.

```lean-goal
⊢ (A ∩ B).Nonempty
⊢ Finset.univ.card < A.card + B.card
⊢ Fintype.card (Fin 10) < A.card + B.card
⊢ 10 < A.card + B.card
```

---

## Traps

- `omega` does not look inside your definitions. If you skip R1, it ignores `h₁` and `h₂` and reports a
  counterexample in which nothing is known about the two sizes.
- `omega` only does arithmetic. On the goal `(Q₁ ∩ Q₂).Nonempty` it fails, and it does not know that
  `Finset.univ.card` is `n`: apply R2, R4 and R5 first.
- `apply Finset.inter_nonempty_of_card_lt_card_add_card` without its two arguments gives four goals
  that mention an unknown set `?s`. Pass the subset facts, and `?s` is fixed at once.
- `rw [Fintype.card_fin]` before `rw [Finset.card_univ]` fails with "Did not find an occurrence of the
  pattern": the goal contains `Finset.univ.card`, not yet `Fintype.card (Fin n)`.
- `decide` checks a statement by computing, so it needs a concrete `n`. Here `n` is a variable, and
  `decide` stops with "Expected type must not contain free variables".

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| hypotheses about a defined name → their bodies | `unfold D at h₁ h₂` | R1 |
| two sets overlap → compare sizes | `apply Finset.inter_nonempty_of_card_lt_card_add_card hts hus` | R2 |
| `s ⊆ Finset.univ` | `Finset.subset_univ s` | R3 |
| `Finset.univ.card → Fintype.card α` | `rw [Finset.card_univ]` | R4 |
| `Fintype.card (Fin n) → n` | `rw [Fintype.card_fin]` | R5 |
| linear arithmetic over `ℕ` | `omega` | R6 |
| see the state | infoview | |
