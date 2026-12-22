# E140 · A distance-vector round is never worse than a neighbour's offer: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** one round of distance-vector routing, and
Mathlib's `ℕ∞` (natural numbers with infinity) and `Finset.inf` (minimum over a finite set).

## How to read an entry

Each entry is one tactic, or one lemma used with `rw`, `apply` or `exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- "no goals" means the tactic closed the goal.
- R1, W1 and W2 use the guide's shop: `lowest price` is the lowest of `m` prices, and `toPay closed price` is
  the lowest price after a fee of 1 (`⊤` if the shop is closed). In the exercise, `round` plays their role.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## The model in one paragraph

Time is a count of synchronous rounds: in one round all nodes compute their new estimate from the old
estimates `D`. Node `u` tells `v` "I am `D u` away from `d`", so going through `u` would cost `v` the link plus
the rest, `c v u + D u`. That is `u`'s *offer*. Node `v` keeps the cheapest offer, and `d` is at distance `0`
from itself. There is no separate list of neighbours: a node `u` with no link from `v` has `c v u = ⊤`, so its
offer is `⊤` and never wins against a finite one.

`round` is marked `noncomputable` because Lean cannot compile it to a program: Mathlib's linear order on `ℕ∞`,
which `inf` uses here, is itself noncomputable. So `#eval` on it fails. Proofs are not affected, and on a
concrete network `decide` still computes the answer. You can paste this below `round` (three nodes in a
triangle; the direct link between 0 and 2 costs 5, the other two links cost 1):

```lean
def c3 : Fin 3 → Fin 3 → ℕ∞ := ![![⊤, 1, 5], ![1, ⊤, 1], ![5, 1, ⊤]]
example : round c3 0 ![0, ⊤, ⊤] 2 = 5 := by decide  -- node 2 only hears a finite offer from 0
example : round c3 0 ![0, 1, 5] 2 = 2 := by decide  -- one round later, node 1 offers 1 + 1
```

## Reading the goals

| You see | It means |
|---|---|
| `Fin n` | the numbers `0, …, n-1`; here, the nodes |
| `ℕ∞` | the natural numbers plus one extra element `⊤` (infinity); also called `ENat` |
| `⊤` | infinity: `x ≤ ⊤` and `x + ⊤ = ⊤` for every `x`. As a link cost: no link |
| `v ≠ d` | `¬(v = d)`: the two nodes are different |
| `if v = d then a else b` | `a` when `v = d`, otherwise `b` |
| `Finset.univ` | the finite set of all elements of a type; here, all nodes |
| `s.inf f`, `Finset.inf s f` | the minimum of the values `f x` for `x` in the finite set `s` (`⊤` if `s` is empty) |
| `Finset.univ.inf fun u => c v u + D u` | the minimum of `c v u + D u` over all nodes `u`. This `u` is a bound variable, unrelated to the `u` in your context |

---

## Part 1 · `round_le`

Statement: `round c d D v ≤ c v u + D u` for `v ≠ d`: after a round, the estimate of `v` is at most what any
node `u` offered. Open the definition (R1), keep the branch for `v ≠ d` (R2), and use that a minimum is at most
each of its values (R3, R4).

**R1 · `unfold lowest`** changes the **goal**: the defined name, together with its arguments, is replaced by
the body of its definition. Placeholders: `{m : ℕ} (price : Fin m → ℕ∞)`, with
`lowest price := Finset.univ.inf price`.

| Before | After |
|---|---|
| `⊢ P (lowest price)` | `⊢ P (Finset.univ.inf price)` |

**R2 · `rw [if_neg hq]`** changes the **goal**. The lemma is `¬q → (if q then a else b) = b`: a false condition
selects the `else` branch. Placeholders: `{α : Type} (q : Prop) [Decidable q] (a b : α) (hq : ¬q)`.
`[Decidable q]` says there is a test for `q`; equality of two elements of `Fin n` has one. A hypothesis
`x ≠ y` works as `hq` for the condition `x = y`.

| Before | After |
|---|---|
| `hq : ¬q ⊢ P (if q then a else b)` | `hq : ¬q ⊢ P b` |

**R3 · `apply Finset.inf_le`** changes the **goal**. The lemma is `b ∈ s → s.inf f ≤ f b`: a minimum over `s` is
at most the value at any member `b` of `s`. Lean finds `f` and `b` by comparing the lemma with the goal.
Placeholders: `{α β : Type} [SemilatticeInf α] [OrderTop α] (s : Finset β) (f : β → α) (b : β)`. The brackets
say that two elements of `α` have a greatest lower bound (their minimum, in a linear order) and that `α` has a
largest element `⊤`; `ℕ∞` has both.

| Before | After |
|---|---|
| `⊢ s.inf f ≤ f b` | `⊢ b ∈ s` |

**R4 · `exact Finset.mem_univ b`** **closes** the goal: every element of a finite type is in `Finset.univ`.
Placeholders: `{β : Type} [Fintype β] (b : β)`. `[Fintype β]` says `β` has finitely many elements; `Fin n`
does.

| Before | After |
|---|---|
| `⊢ b ∈ Finset.univ` | no goals |

**W1: in an open shop you pay at most the price of any item, plus the fee.** With `ho : ¬closed`:
`unfold toPay` (R1), `rw [if_neg ho]` (R2), `apply Finset.inf_le` (R3), then `exact Finset.mem_univ i` (R4):

```lean-goal
⊢ toPay closed price ≤ price i + 1
⊢ (if closed then ⊤ else Finset.univ.inf fun i => price i + 1) ≤ price i + 1
⊢ (Finset.univ.inf fun i => price i + 1) ≤ price i + 1
⊢ i ∈ Finset.univ
```

**W2: `decide` computes a minimum of concrete values**, even though `lowest` is `noncomputable`:

| Before | After `decide` |
|---|---|
| `⊢ lowest ![5, 2, ⊤] = 2` | no goals |

---

## Traps

- `rw [if_neg hv]` before `unfold round` fails with "Did not find an occurrence of the pattern": the `if` is
  still hidden inside `round`.
- `apply Finset.inf_le` before `rw [if_neg hv]` fails with "could not unify": the left side is an `if`, not yet
  a minimum.
- `Finset.inf_le` takes a proof of `u ∈ Finset.univ`, not the node: `Finset.inf_le u` is a type mismatch.
  Write `Finset.inf_le (Finset.mem_univ u)`.
- The inequality only says the new estimate is at most each offer. It does not say that `round c d D v` is at
  most the old estimate `D v`: an estimate can go up when an offer gets worse.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a definition | `unfold round` | R1 |
| `if q then a else b` → `b` | `rw [if_neg hq]` with `hq : ¬q` | R2 |
| minimum ≤ one of its values | `apply Finset.inf_le` | R3 |
| `u ∈ Finset.univ` | `exact Finset.mem_univ u` | R4 |
| R3 and R4 in one step | `exact Finset.inf_le (Finset.mem_univ b)` | R3, R4 |
| compute a concrete case | `decide` | W2 |
| see the state | infoview | |
