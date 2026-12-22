# M367 · Acquiring locks in order prevents circular wait: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and `Option`: `some v` is a value, `none` is no value. **New here:**
Mathlib's `Relation.TransGen r a b` (a chain of one or more links `r` from `a` to `b`), and *strengthening*: to
prove something about a chain from a point back to itself, you first prove a more general statement about a chain between
any two points. The theorem is the reason for the lock order that operating-system kernels prescribe: of the four
conditions that a deadlock needs (named after Coffman), it rules out the one called circular wait.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` and `G` are "the rest of your goal". A step changes only the part shown.
- Placeholders are written as Lean binders. `(r : α → α → Prop)` is any relation: `r x y` says that there is a link from
  `x` to `y`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide has two definitions of its own, so that you can see how to work with a statement hidden behind a name:

| Name | Definition | Meaning |
|---|---|---|
| `Common A x y` | `∃ n, n ∈ A x ∧ n ∈ A y` | the sets `A x` and `A y` have a common number |
| `Below f b` | `∀ x n, f x = some n → n < b` | every value that `f` returns is below `b` |

## Reading the goals

| You see | It means |
|---|---|
| `s.want t = some l`, `= none` | thread `t` is asking for lock `l`; it asks for no lock |
| `s.owner l = some u` | the kernel's record says that `u` has lock `l` |
| `l ∈ s.held u` | thread `u` holds lock `l` |
| `WaitsFor s t u` | `t` wants a lock whose recorded owner is `u`: one link |
| `Relation.TransGen (WaitsFor s) t u` | a chain of one or more links leads from `t` to `u` |
| `b✝`, `c✝` | names Lean made up: the last threads of the chain. You cannot type them; write `_` |
| `Th.A`, `.A` | the thread A of the example. `.A` is short for `Th.A` where Lean knows the type |
| `0 + 1`, `l + 1 + 1` | the locks 1 and `l + 2`, printed this way after a case split |

---

## Part 1 · `ChainFact`

You write this definition: a statement about the two ends `t` and `u` of a chain. It needs no tactic. Test a candidate
against the three requirements in its SKELETON. W1 in Part 3 shows the idea for a relation where every point has a
height. Here not every thread wants a lock, so your statement must say what happens when `u` wants none.

---

## Part 2 · `chain_fact`

Statement: if `s` is consistent and ordered, `ChainFact s t u` holds for every chain from `t` to `u`.

**R1 · `induction h with | single hr => ?_ | tail _ hr ih => ?_`** changes the **goal list**. `single` is a chain of one
link `r a b✝`. `tail` is a chain from `a` to `b✝` and one more link `r b✝ c✝`; `ih` is the goal for `b✝`. The `_` skips
the shorter chain. You can write a proof directly in place of each `?_`. Placeholders:
`{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After, `single` | After, `tail` |
|---|---|---|
| `h : Relation.TransGen r a b ⊢ P b` | `hr : r a b✝ ⊢ P b✝` | `hr : r b✝ c✝, ih : P b✝ ⊢ P c✝` |

**R2 · `obtain ⟨n, hx, hy⟩ := h`** changes the **context**: from `h : ∃ n, … ∧ …` you get the number `n` and its two
facts. It looks through a definition by itself, so it works on `h : Common A x y`, and in the exercise on `WaitsFor s t u`
and on your `ChainFact`. Placeholders: `{α : Type} (A : α → Finset ℕ) (x y : α) (G : Prop)`.

| Before | After |
|---|---|
| `h : Common A x y ⊢ G` | `n : ℕ, hx : n ∈ A x, hy : n ∈ A y ⊢ G` |

**R3 · `have h := hb _ _ hx`** changes the **context**: it uses a `∀ … → …` fact like a function, also when the `∀` is
hidden behind a definition. The arguments come in the order of the definition. Write `_` for one that Lean can read off a
later one: here `hx` shows what `x` and `n` are. That is also the way to pass a `b✝`. Uses can be nested: `ho _ _ hl _ (hc _ _ hu)`.
Placeholders: `{α : Type} (f : α → Option ℕ) (b : ℕ) (x : α) (n : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `hb : Below f b, hx : f x = some n ⊢ G` | `h : n < b ⊢ G` |

**R4 · `refine ⟨n, hn, ?_⟩`, then `intro m hm`** changes the **goal**: for `∃ i, … ∧ …` you give the number and the first
fact, and the second is left. `intro` then moves its `∀` variable and its condition into the context. Placeholders:
`{α : Type} (f : α → Option ℕ) (x : α) (n : ℕ) (Q : ℕ → Prop) (hn : f x = some n)`.

| Before | After `refine` | After `intro` |
|---|---|---|
| `⊢ ∃ i, f x = some i ∧ ∀ (m : ℕ), Q m → i < m` | `⊢ ∀ (m : ℕ), Q m → n < m` | `m : ℕ, hm : Q m ⊢ n < m` |

**R5 · `h.trans h'`** joins two inequalities that share the middle term (the lemma is `lt_trans`). The table uses it in a
`have`, so it changes the **context**. Placeholders: `(a b c : ℕ) (G : Prop)`.

| Before | After `have h'' := h.trans h'` |
|---|---|
| `h : a < b, h' : b < c ⊢ G` | `h'' : a < c ⊢ G` |

---

## Part 3 · `no_circular_wait`

Statement: if `s` is consistent and ordered, no chain leads from a thread `t` back to `t`.

**R6 · `exact lt_irrefl a h`** **closes** the goal `False`: no number is smaller than itself. The number `a` comes first;
`_` works too. Placeholders: `(a : ℕ)`. The example closes this goal:

| Before |
|---|
| `h : a < a ⊢ False` |

**W1: no cycle, because a number grows along every link.** Every point has a height, and
`hr : ∀ x y, r x y → height x < height y`. The claim is that no chain leads from `a` to `a`. The induction (R1) cannot be
run on such a chain, so the lemma `height_lt` is about a chain from `a` to any `b`:

```lean-goal
⊢ height a < height b
```

For one link this is `hr`; for one more link, `ih` and `hr` join by R5. Then the claim itself: `intro h` changes the goal,

| Before | After |
|---|---|
| `⊢ ¬Relation.TransGen r a a` | `h : Relation.TransGen r a a ⊢ False` |

and `height_lt hr h : height a < height a` closes it by R6. In the exercise, `chain_fact` gives a `ChainFact s t t`. Take it
apart (R2) and use its parts (R3) to get such an inequality.

---

## Part 4 · `abba_circular_wait`

Statement: the AB-BA state is consistent, does not keep to the rule, and has a chain from A back to A.

**R7 · `rcases n with _ | _ | n`** and **`cases c`** change the **goal list**: one goal per case. For a number the
pattern has the cases `0`, `1` and "two more than some `n`", which is enough for a table that lists `0` and `1` and says `_`
for the rest. For a type with two constructors, `cases` gives two goals. Placeholders: `(P : ℕ → Prop) (n : ℕ)`;
`(P : Coin → Prop) (c : Coin)`, where `Coin` has the constructors `penny` and `dime`.

| Before | After |
|---|---|
| `n : ℕ ⊢ P n` | `⊢ P 0`, `⊢ P (0 + 1)`, `⊢ P (n + 1 + 1)` |
| `c : Coin ⊢ P c` | `⊢ P Coin.penny`, `⊢ P Coin.dime` |

**R8 · `simp_all [D]`** **closes** a case about a table `D`: it computes with `D` in the goal and in the hypotheses. If a
hypothesis turns out false, the case is done. Placeholders: none; `coin` is the table `0 ↦ penny, 1 ↦ dime`, and `worth` gives
1 and 10. The examples close these goals, the first because `coin 1` is not `penny`, the second because `1 < 10`:

| Before |
|---|
| `h : coin 1 = some Coin.penny ⊢ 1 < worth Coin.penny` |
| `⊢ 1 < worth Coin.dime` |

**W2: a fact about every entry of a table.** R7 on the number and on the coin, then R8, joined by `<;>` ("run the next tactic
on every goal"): `rcases n with _ | _ | n <;> cases c <;> simp_all [coin, worth]`. It closes this goal:

| Before |
|---|
| `h : coin n = some c ⊢ n < worth c` |

**R9 · `refine .head (b := m) hm ?_`** changes the **goal**: `hm` is the first link, and the rest of the chain, from `m`, is
left. **`exact .single h`** closes a chain of one link. `(b := m)` names the point after the first link; you may leave it out if
the proof of the link determines it. Placeholders: `{α : Type} (r : α → α → Prop) (a m c : α) (hm : r a m) (h : r m c)`.

| Before | After |
|---|---|
| `⊢ Relation.TransGen r a c` | `⊢ Relation.TransGen r m c` |

**R10 · `exact ⟨n, rfl, rfl⟩`** **closes** a concrete `∃ n, … = … ∧ … = …`, also behind a definition: you give the number, and
each `rfl` checks one equation by computing. In the example, `Beats x y` (rock beats scissors beats paper beats rock) is
`∃ n, num x = n ∧ num y = (n + 1) % 3`, and `⟨2, rfl, rfl⟩` closes this goal:

| Before |
|---|
| `⊢ Beats Hand.paper Hand.rock` |

**W3: a cycle of three links.** R9 for the first two links and `.single` for the last, each link proved by R10:

```lean-goal
⊢ Relation.TransGen Beats Hand.rock Hand.rock
⊢ Relation.TransGen Beats Hand.scissors Hand.rock
⊢ Relation.TransGen Beats Hand.paper Hand.rock
```

---

## Traps

- `induction h` on the chain from `t` to `t` fails with *Type mismatch when assigning motive*: the end of the chain must be a
  variable of its own. This is why `chain_fact` has both `t` and `u`.
- A `ChainFact` that only says "if `t` wants `l` and `u` wants `l'`, then `l < l'`" passes `chain_fact`, but in
  `no_circular_wait` you then still have to show that `t` wants a lock. Say it in `ChainFact`, or get it from the first link of the
  chain with `Relation.TransGen.head'_iff.1 h : ∃ b, WaitsFor s t b ∧ Relation.ReflTransGen (WaitsFor s) b t`.
- A `ChainFact` that says that `u` wants a lock is false: the last thread of a chain may be running.
- `lt_irrefl h` fails with *Application type mismatch*: the number comes first, `lt_irrefl _ h`.
- `decide` cannot prove `Consistent abba` (*failed to synthesize Decidable (Consistent abba)*): it speaks about all
  numbers. `simp_all [abba]` before the case splits stops with a `match l with …` in `h`. Split first (R7).
- A wrong lock number in R10 is reported at `rfl`: `⟨0, rfl, rfl⟩` for the link from A to B gives *Application type mismatch: The
  argument rfl …*. A wants lock 1.
- `abba` breaks the rule at one place only. A holds 0 and wants 1, which is allowed. If you prove `¬ Ordered abba` directly, use
  thread B.
- What the theorem does not say: it is about one state, not about a run, and it does not say that any thread makes progress. A
  thread that never releases a lock still blocks the others. It also does not say that every state that breaks the rule has a
  circular wait.
- What the model does not require: the owner record may miss a holder (`s.owner l = none` although `l ∈ s.held u`), and a
  thread that wants such a lock has no `WaitsFor` link. Two threads may also have the same lock in `held`. Neither makes
  theorem (1) false. `Consistent` only says that a recorded owner does hold the lock.
- Both hypotheses matter. With `l' ≤ l` in the rule, a thread may ask for a lock it already holds, and then it waits for itself.
  Without `Consistent`, the record may name a thread that does not hold the lock, and the rule says nothing about that lock:
  a thread that holds nothing, wants lock 0 and is recorded as its owner keeps to the rule and waits for itself.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction over a chain | `induction h with \| single hr => … \| tail _ hr ih => …` | R1 |
| take a link or a `ChainFact` apart | `obtain ⟨l, h₁, h₂⟩ := h` | R2 |
| use `Consistent`, `Ordered` or another `∀` fact | `have h := hb _ _ hx` | R3 |
| prove `∃ l, … ∧ ∀ l', … → …` | `refine ⟨l, hl, ?_⟩`, then `intro l' hl'` | R4 |
| join `a < b` and `b < c` | `h.trans h'` | R5 |
| `h : a < a` closes `False` | `exact lt_irrefl _ h` | R6 |
| cases for a table with entries 0 and 1 | `rcases l with _ \| _ \| l <;> cases u` | R7 |
| compute with a table in every case | `simp_all [D]` | R8 |
| build a chain | `.head (b := m) link₁ (.single link₂)` | R9 |
| a concrete link | `⟨n, rfl, rfl⟩` | R10 |
