# E179 · Trading at the mark does not change marked wealth: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `def`, `rw`, `simp` and `ring`.
**New here:** the trading topic's conventions, which the later PnL and lot-accounting problems reuse:
an `Account` with `cash : ℚ` and a signed position `pos : ℤ` in lots; the sign convention (`qty > 0`
buys, so cash changes by `-qty * px` and the position by `+qty`); mark-to-market wealth
`wealth a m = a.cash + a.pos * m` at a mark price `m`. On the Lean side: integers cast into `ℚ` (`↑`)
and `push_cast`, which moves the casts inward so that `ring` can see through them.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℚ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as
  `[AddGroup α]` is a requirement on `α` (a *type class*); each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `a.cash`, `a.pos` | the two fields of the account `a` |
| `a.trade qty px` | `Account.trade a qty px`: the account after trading `qty` lots at `px` |
| `⟨u, v⟩` | the record whose first field is `u` and second field is `v` |
| `{ cash := u, pos := v }.cash` | reading a field of a record just built; `simp only` reduces it to `u` (R1) |
| `↑qty`, `↑a.pos` | the integer cast into `ℚ` (`Int.cast`); it appears because `pos` and `qty` are `ℤ` while cash and prices are `ℚ` |
| `↑(a.pos + qty)` | the cast of a sum: one opaque term for `ring` until `push_cast` splits it (R2) |
| `wealth a m` | mark-to-market wealth: `a.cash + ↑a.pos * m` |
| `qty * (m - px)` | the marked gain of the trade: lots times (mark minus trade price) |

---

## Part 1 · `wealth_trade`

Statement: `wealth (a.trade qty px) m = wealth a m + qty * (m - px)`. Trading `qty` lots at price `px`
changes wealth marked at `m` by `qty * (m - px)`: a buy below the mark (`qty > 0`, `px < m`) gains, a
sell above the mark (`qty < 0`, `px > m`) gains too. Unfold, split the cast, finish with `ring`.

**R1 · `simp only [total, Pt.shift]`** changes the **goal**: each defined name is replaced by its body,
and a field read off a record that the body just built, `{ x := u, n := v }.x`, reduces to `u`.
Placeholders: the guide's own record `Pt` with fields `x : ℚ` and `n : ℤ`,
`Pt.shift p k = ⟨p.x + k, p.n - k⟩` and `total p = p.x + p.n`; `(p : Pt) (k : ℤ)`. In the exercise the
names are `wealth` and `Account.trade`.

| Before | After |
|---|---|
| `⊢ P (total (p.shift k))` | `⊢ P (p.x + ↑k + ↑(p.n - k))` |

**R2 · `push_cast`** changes the **goal**: casts move inward, onto the variables. It uses
`Int.cast_add : ↑(a + b) = ↑a + ↑b` and its relatives for `-`, `*` and numerals.
Placeholders: `(a b : ℤ)`, cast into `ℚ`.

| Before | After |
|---|---|
| `⊢ P ↑(a + b)` | `⊢ P (↑a + ↑b)` |

Then `ring` closes the identity: after R2 every cast sits on a single variable (`↑a.pos`, `↑qty`), and
`ring` treats each of those as an ordinary unknown.

**W1 · `shift` keeps `total`** (guide W1): R1, R2, then `ring`.

```lean-goal
⊢ total (p.shift k) = total p
⊢ p.x + ↑k + ↑(p.n - k) = p.x + ↑p.n
⊢ p.x + ↑k + (↑p.n - ↑k) = p.x + ↑p.n
```

`ring` closes the last goal. On the second line it fails: `↑(p.n - k)` is one atom to `ring`, unrelated to
`↑p.n` and `↑k`.

---

## Part 2 · `wealth_trade_at_mark`

Statement: `wealth (a.trade qty m) m = wealth a m`. A trade at the mark price does not change marked
wealth: the cash paid equals the marked value of the lots received. This is Part 1 at `px = m`, so
rewrite with `wealth_trade` and simplify `qty * (m - m)`.

**R3 · `rw [sub_self]`** changes the **goal**. The lemma is `sub_self : a - a = 0`. Placeholders:
`{α : Type} [AddGroup α] (a : α)` (α has `+`, `-` and `0`; `ℤ`, `ℚ`, `ℝ` qualify).

| Before | After |
|---|---|
| `⊢ P (a - a)` | `⊢ P 0` |

**R4 · `rw [mul_zero]`** changes the **goal**. The lemma is `mul_zero : a * 0 = 0` (for `0 * a`, use
`zero_mul`). Placeholders: `(a : ℚ)`.

| Before | After |
|---|---|
| `⊢ P (a * 0)` | `⊢ P 0` |

**R5 · `rw [add_zero]`** changes the **goal**. The lemma is `add_zero : a + 0 = a`. If the goal becomes
`t = t`, `rw` closes it (it tries `rfl`). Placeholders: `(a : ℚ)`.

| Before | After |
|---|---|
| `⊢ P (a + 0)` | `⊢ P a` |

**W2 · a change formula at a point where the change vanishes** (guide W2, with
`h : ∀ y z, g y z = c + d * (y - z)` in the role of Part 1): `rw [h]`, then R3, R4, R5.

```lean-goal
⊢ g y y = c
⊢ c + d * (y - y) = c
⊢ c + d * 0 = c
⊢ c + 0 = c
```

The final `rw [add_zero]` leaves `c = c`, which `rw` closes. In the exercise, `rw [wealth_trade]` plays the
role of `rw [h]`: Lean matches `px` with `m`.

---

## Traps

- `ring` fails on Part 1 straight after R1: the goal contains `↑(a.pos + qty)`, and `ring` does not look
  inside a cast. Run `push_cast` (R2) first.
- `unfold wealth Account.trade` works too, but leaves `{ cash := …, pos := … }.cash` in the goal;
  `simp only` (R1) also reduces those field reads (`push_cast` would clean them up as well).
- Sign convention: `qty > 0` is a buy. Cash goes down by `qty * px` and the position goes up by `qty`.
  The gain is `qty * (m - px)`, not `qty * (px - m)`.
- Do not unfold for Part 2 if you can rewrite: `rw [wealth_trade]` reuses Part 1, and Lean fills
  `px := m` by matching.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold defs, reduce field reads | `simp only [wealth, Account.trade]` | R1 |
| `↑(a + b) → ↑a + ↑b` | `push_cast` | R2 |
| polynomial identity, casts on variables only | `ring` | |
| reuse Part 1 | `rw [wealth_trade]` | |
| `a - a → 0` | `rw [sub_self]` | R3 |
| `a * 0 → 0` | `rw [mul_zero]` | R4 |
| `a + 0 → a` | `rw [add_zero]` | R5 |
| see the state | infoview | |
