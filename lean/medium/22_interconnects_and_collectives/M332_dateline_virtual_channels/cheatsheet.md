# M332 · Dateline virtual channels break the ring's dependency cycle: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and the channel dependency graph (CDG) of E173:
`dep c c'` ("a packet holding channel `c` may wait for `c'`"), `Relation.TransGen` (a chain of one or
more `dep` steps) and `Acyclic`. **New here:** virtual channels and the dateline, a Dally–Seitz
numbering (a `rank` that grows along every dependency), `%` by a variable `n`, and induction on a
`Relation.TransGen` chain. Core Lean only: no Mathlib.

## How to read an entry

Each entry is one tactic or one lemma used with `rw` or `exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Nat → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{C : Type}` is any type; `[Decidable p]` says Lean can
  compute whether `p` holds, which every `if p then … else …` needs (`n ≤ m` on `Nat` qualifies).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n × Fin 2` | a channel: a link number `i < n` paired with a VC number `v ∈ {0, 1}` |
| `(x, y)`, `p.1`, `p.2` (printed `.fst`, `.snd`) | a pair and its two components |
| `⟨(↑s + k) % n, ⋯⟩` | the element of `Fin n` with value `(↑s + k) % n`; `⋯` is the hidden proof that it is `< n` |
| `↑s` | `s.val`, the number `< n` behind `s : Fin n` |
| `↑1`, `↑0` | the numbers behind `1 0 : Fin 2` (R8 turns them into `1`, `0`) |
| `a % n` | remainder of `a` divided by `n` (`Nat`); with a variable `n`, `omega` treats it as an unknown |
| `dep (n := n)` | `dep` with its implicit argument `n` given by name |
| `Relation.TransGen r a b` | a chain `a → … → b` of one or more `r` steps |
| `case pos`, `case neg` | the two goals of `by_cases`: the condition holds / fails |
| `case single`, `case tail` | the two goals of an induction on `Relation.TransGen` |
| `b✝`, `a✝`, `a_ih✝` | names Lean made up and that you cannot type; name them yourself with `with` (R11) |

---

## Part 1 · `rank_lt_of_dep`

Statement: if some packet uses channel `c'` right after `c` (`dep c c'`), then
`rank c < rank c'`, where `rank (i, v) = v * n + i`. The key fact is a helper you write yourself:
hop `k` of a packet from `s` has rank `↑s + k` when `k < n`. Before the dateline that is
`0 * n + (s + k)`; after it, `1 * n + (s + k - n)`.

### Unpacking the dependency and bounding the path

**R1 · `obtain ⟨x, hx, rfl⟩ := h`** changes the **context**. It takes `h : ∃ x, Q x ∧ c = x + 1`
apart: `x` and `hx : Q x` are added, and the pattern `rfl` uses the equation `c = x + 1` to replace
`c` by `x + 1` everywhere. `c` disappears. Nest the brackets to match nested `∃`/`∧`:
`⟨s, t, k, hk, rfl, rfl⟩` unpacks `∃ s t, ∃ k, A ∧ c = … ∧ c' = …`. Placeholders:
`(Q P : Nat → Prop) (c : Nat)`.

| Before | After |
|---|---|
| `h : ∃ x, Q x ∧ c = x + 1 ⊢ P c` | `x : Nat, hx : Q x ⊢ P (x + 1)` |

**R2 · `Nat.mod_lt _ (Fin.pos i)`** is a proof of `a % n < n`. `Nat.mod_lt a : 0 < n → a % n < n`, and
`Fin.pos i : 0 < n` holds for any `i : Fin n` (`Fin n` has an element only when `n > 0`). Add it to
the context with `have` (TACTIC_STATES, "Adding facts"). Placeholders: `{n : Nat} (i : Fin n) (a : Nat)`.

| Before | After `have hd : a % n < n := Nat.mod_lt _ (Fin.pos i)` |
|---|---|
| `⊢ G` | `hd : a % n < n ⊢ G` |

### Evaluating `hop` and `rank`

**R3 · `simp only [D₁, D₂]`** changes the **goal**: it unfolds the definitions `D₁`, `D₂` and also
reduces `.1`, `.2` and `.val` applied to a literal pair `(x, y)` or a literal `⟨x, proof⟩`. Placeholders:
`tag i m = (⟨m % n, _⟩, m / n) : Fin n × Nat` and `flat p = p.2 * n + p.1.val`. On a hypothesis,
`simp only [D] at h` does the same to `h` (W2).

| Before | After |
|---|---|
| `⊢ P (flat (tag i m))` | `⊢ P (m / n * n + m % n)` |

**R4 · `by_cases h : p`** changes the **goal list**: one goal becomes two, the first with `h : p`
(`case pos`), the second with `h : ¬p` (`case neg`). Placeholders: `(p G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : p ⊢ G`, `h : ¬p ⊢ G` |

**R5 · `rw [if_pos h]`, `rw [if_neg h]`** change the **goal**. `if_pos : c → (if c then t else e) = t`
and `if_neg : ¬c → (if c then t else e) = e`. Placeholders:
`{α : Type} (p : Prop) [Decidable p] (a b : α)`, with `h : p` or `h : ¬p` in context.

| Before | After `rw [if_pos h]` (`h : p`) | After `rw [if_neg h]` (`h : ¬p`) |
|---|---|---|
| `⊢ P (if p then a else b)` | `⊢ P a` | `⊢ P b` |

### Removing `%` by a variable

`omega` cannot do this step: it knows `%` only by a literal number, and treats `(↑s + k) % n` as an
unknown. Remove the `%` with R6 and R7 first.

**R6 · `rw [Nat.mod_eq_sub_mod h]`** changes the **goal**. The lemma is
`Nat.mod_eq_sub_mod : a ≥ b → a % b = (a - b) % b`: subtract one lap. Placeholders: `(a n : Nat)`,
`h : n ≤ a`.

| Before | After |
|---|---|
| `⊢ P (a % n)` | `⊢ P ((a - n) % n)` |

**R7 · `rw [Nat.mod_eq_of_lt h]`** changes the **goal**. The lemma is
`Nat.mod_eq_of_lt : a < b → a % b = a`. Write `rw [Nat.mod_eq_of_lt (by omega)]` to prove `a < n` on
the spot (TACTIC_STATES, `rw [lemma (by tac)]`). Placeholders: `(a n : Nat)`, `h : a < n`.

| Before | After |
|---|---|
| `⊢ P (a % n)` | `⊢ P a` |

**R8 · `rw [Fin.val_one]`, `rw [Fin.val_zero]`** change the **goal**: the number behind `1 : Fin 2`
or `0 : Fin 2` becomes the plain number. `Fin.val_one n : ↑(1 : Fin (n + 2)) = 1`, and
`Fin.val_zero n [NeZero n] : ↑(0 : Fin n) = 0`. `[NeZero n]` is an instance argument, found
automatically for `Fin 2`: write plain `rw [Fin.val_zero]`, with no proof of `n ≠ 0`. `Fin 2`
matches both.

| Before | After `rw [Fin.val_one]` |
|---|---|
| `⊢ P ↑1` | `⊢ P 1` |

| Before | After `rw [Fin.val_zero]` |
|---|---|
| `⊢ P ↑0` | `⊢ P 0` |

**R9 · `omega`** **closes** a goal of linear arithmetic over `Nat` or `Int` (`+`, truncated `-`,
`*` by a numeral, `<`, `≤`, `=`), using the hypotheses in context. It treats anything else, such as
`x % n` with a variable `n`, `↑1 * n` or `dist s t`, as an unknown number. So a bound such as
`dist s t < n` must be in the context (R2) before `omega` can use it.

| Before | After |
|---|---|
| `h : a < n, hb : b + 1 < a ⊢ 1 * n + (b + 1 - 1) > b` | ∅ |

**W1: a wrap-around counter is `%` below two laps.** `wrap n m = if n ≤ m then m - n else m`. For
`m < 2 * n`, `simp only [wrap]` (R3), then `by_cases h : n ≤ m` (R4). In each case: R5, then R6 and R7
(passed) or R7 alone (not passed), with `(by omega)` for the side condition (R9):

```lean-goal
⊢ wrap n m = m % n
⊢ (if n ≤ m then m - n else m) = m % n
```

---

## Part 2 · `dateline_acyclic`

Statement: `Acyclic (dep (n := n))`, that is `∀ c, ¬ Relation.TransGen dep c c`. No chain of
dependencies leads from a channel back to itself. The proof: the rank grows by at least 1 along
every hop (Part 1), so along every chain, and a chain from `c` to `c` would give `rank c < rank c`.

**R10 · `intro c hc`** on a definition whose body is `∀ c, ¬ …` changes the **goal and the context**.
`intro` looks inside the definition, and `¬ A` means `A → False`, so it introduces the channel and
the negated fact, and the goal becomes `False`. Placeholders: `{C : Type} (r : C → C → Prop)` and the
definition `NoSelfLoop r := ∀ c, ¬ r c c`.

| Before | After |
|---|---|
| `⊢ NoSelfLoop r` | `c : C, hc : r c c ⊢ False` |

**R11 · `induction h`** on `h : Relation.TransGen r a b` changes the **goal list**: one goal per way
the chain was built. `single`: the chain is one hop `r a b`. `tail`: a shorter chain from `a` to
some `b'`, with its induction hypothesis, then one more hop `r b' b`. The bare form makes up names
(`a✝`). Two ways to name them:
`induction h with | single h1 => … | tail _ h2 ih => …` names only the explicit fields (the hop,
the shorter chain `_`, which `ih` already covers, and `ih`); the ends stay `b✝`, `c✝`. This is the
form W2 and the exercise use. `induction h` followed by `case single b h1 => …` and
`case tail b c _ h2 ih => …` names the ends too (the example in guide.lean R11). The ends `a b`
must be variables: see Traps. Placeholders:
`{C : Type} (r Q : C → C → Prop) (a b : C)`.

| Before | After |
|---|---|
| `h : Relation.TransGen r a b ⊢ Q a b` | `a✝ : r a b✝ ⊢ Q a b✝`, `a✝¹ : Relation.TransGen r a b✝, a✝ : r b✝ c✝, a_ih✝ : Q a b✝ ⊢ Q a c✝` |

**R12 · `Nat.lt_trans`** **closes** `a < c` from `h1 : a < b` and `h2 : b < c`:
`Nat.lt_trans : a < b → b < c → a < c`. Write `exact Nat.lt_trans h1 h2`.

| Before | After |
|---|---|
| `h1 : a < b, h2 : b < c ⊢ a < c` | ∅ |

**R13 · `Nat.lt_irrefl`** **closes** `False` from `h : a < a`: `Nat.lt_irrefl a : ¬ a < a`, a function
from `a < a` to `False`. Write `exact Nat.lt_irrefl a h`.

| Before | After |
|---|---|
| `h : a < a ⊢ False` | ∅ |

**W2: a measure that grows on every hop grows on every chain.** `skip2 a b := b = a + 2` on `Nat`.
`induction h with | single h1 => … | tail _ h2 ih => …` on `h : Relation.TransGen skip2 a b`
(R11). Each case first turns its hop into an equation with `simp only [skip2] at h1` (`single`)
or `simp only [skip2] at h2` (`tail`) (R3 on a hypothesis), then `omega` (one hop), or
`Nat.lt_trans ih (by omega)` (R12, longer chain):

```lean-goal
⊢ a < b
```

---

## Traps

- **`unfold` before `rw` on a `%`.** After `unfold rank hop` the goal still holds
  `(⟨(↑s + k) % n, ⋯⟩, 1).fst`, and `rw [Nat.mod_eq_sub_mod h]` fails with "motive is not type
  correct": the hidden proof `⋯` mentions `(↑s + k) % n` too, so `rw` cannot replace it alone.
  `simp only [rank, hop]` (R3) also reduces `.fst`, `.snd` and `.val`, which leaves a plain `% n`.
- **`omega` and `%` by a variable.** `omega` alone fails on the helper even after R3: to it
  `(↑s + k) % n` and `↑(if …) * n` are unknowns. Split (R4), settle the `if` (R5), remove the `%`
  (R6, R7) and evaluate `↑1`/`↑0` (R8) first.
- **The bound on the path length.** Without `hd : dist s t < n` in the context, the side conditions
  `k < n` of the helper fail: `omega` cannot see inside `dist s t`. This bound is the dateline
  argument itself: a path is shorter than the ring, so it crosses the dateline at most once.
- **Induction on a chain with equal ends.** `induction hc` with `hc : Relation.TransGen dep c c`
  fails with "Type mismatch when assigning motive": the second end must be a variable of its own.
  State the fact for all `a b` with `have`, prove it by induction, then use it at `c c`.
- **Write the binder type in that `have`.** `∀ a b, Relation.TransGen dep a b → rank a < rank b`
  gives "don't know how to synthesize implicit argument `n`": nothing says which ring `dep` is on.
  Write `∀ a b : Fin n × Fin 2, …`.
- **`sorry` after `-- END SPEC`.** Replace it with `by` and the tactics indented below it. Without
  `by`, Lean reads the first tactic as a term.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unpack `∃ … ∧ c = …` and substitute | `obtain ⟨s, t, k, hk, rfl, rfl⟩ := h` | R1 |
| `a % n < n` | `Nat.mod_lt _ (Fin.pos i)` | R2 |
| unfold definitions and pair projections | `simp only [rank, hop]` | R3 |
| case split on a condition | `by_cases h : n ≤ m` | R4 |
| settle an `if` | `rw [if_pos h]` / `rw [if_neg h]` | R5 |
| `a % n → (a - n) % n` when `n ≤ a` | `rw [Nat.mod_eq_sub_mod h]` | R6 |
| `a % n → a` when `a < n` | `rw [Nat.mod_eq_of_lt (by omega)]` | R7 |
| `↑1`, `↑0` of `Fin 2` | `rw [Fin.val_one]`, `rw [Fin.val_zero]` | R8 |
| linear `Nat` arithmetic | `omega` | R9 |
| open `∀ c, ¬ …` behind a definition | `intro c hc` | R10 |
| induction on a chain | `induction h with \| single h1 => … \| tail _ h2 ih => …` | R11 |
| `a < b → b < c → a < c` | `Nat.lt_trans h1 h2` | R12 |
| `a < a` is impossible | `Nat.lt_irrefl a h` | R13 |
| see the state | infoview | |
