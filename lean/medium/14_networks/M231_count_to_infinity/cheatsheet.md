# M231 · Count to infinity, and poisoned reverse: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `def`, `have`, `induction`, `simp`, `rw`.
**New here:** distance-vector rounds that are repeated `k` times, arithmetic in `ℕ∞` (natural numbers with
infinity), and `f^[k]`, a function applied `k` times. One single round is the subject of E140.
`simp_all`, `aesop` and `try?` are banned: given a long enough list of lemmas, `simp_all` or `aesop` proves both
cases of the first induction in one call, and the reasoning about one round is the exercise.

## The model in one paragraph

Time is a count of rounds, and in one round all nodes compute their new estimate from the old ones. Node `u`
offers node `v` the cost `c v u + D u`, and `v` keeps the cheapest offer. The line is 0 – 1 – 2, and node 2 is the
destination. The destination ignores all offers and always sets its own estimate to 0 (the branch `if v = d then 0`
in `round` and `prRound`). That is why the last entry in the table below stays 0, even though no link to node 2 is
left after the failure. Before the failure the estimates are `![2, 1, 0]`, and they are correct. After it, node 1 has lost
its link to node 2, but node 0 still offers "I am 2 away from node 2". Node 1 cannot see that this route goes
through node 1 itself, so it accepts 1 + 2 = 3. Then node 0 hears 3 and moves to 4, and so on:

| Round `k` | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| plain rounds, `dv k` | `![2, 1, 0]` | `![2, 3, 0]` | `![4, 3, 0]` | `![4, 5, 0]` |
| poisoned reverse | `![2, 1, 0]` | `![2, ⊤, 0]` | `![⊤, ⊤, 0]` | `![⊤, ⊤, 0]` |

*Poisoned reverse* repairs this case: a node that routes through `v` offers `⊤` to `v`. The next hops `nh` stay
fixed here, which is a simplification: a real router also updates them. With three nodes in a line there is no
other route to switch to.

## How to read an entry

Each entry is one tactic, or one lemma used with `rw`, `apply` or `exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- "no goals" means the tactic closed the goal.
- Entries that need a concrete function use the guide's own objects:
  - a shop with three items, of which only item 2 can be delivered (for a fee of 4): `toPay price` is the
    minimum of `fee i + price i`. In the exercise, `round` plays this role;
  - a savings account: `save x = 1 + x` is one month, and `balance k = save^[k] 5` is the balance after `k`
    months. In the exercise, `round c 2` and `dv k` play these roles;
  - a countdown `tick x = x - 1` on `ℕ`, which stops at 0. In the exercise, `prRound c 2 nh` plays this role.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ℕ∞` | the natural numbers plus one extra element `⊤`; also called `ENat` |
| `⊤` | infinity: `x ≤ ⊤` and `x + ⊤ = ⊤` for every `x`. As a link cost: no link |
| `x ≠ ⊤` | `x` is finite |
| `↑k` | the natural number `k` as an element of `ℕ∞` |
| `Fin 3` | the numbers 0, 1, 2; here, the nodes |
| `![a, b, c]` | the function on `Fin 3` with values `a`, `b`, `c` at 0, 1, 2 |
| `Finset.univ.inf fun u => …` | the minimum of `…` over all `u` |
| `min a (min b c)` | the same minimum over `Fin 3`, written out |
| `f^[k] x` | `f` applied `k` times to `x`: `f (f (… (f x)))` |
| `round c 2 D 0` | node 0's new estimate, computed from the old estimates `D` |
| `dv k 0` | node 0's estimate after `k` plain rounds |

---

## Part 1 · `count_to_infinity`

Statement: for every `k`, after `k` plain rounds the estimates of nodes 0 and 1 are both finite, and both are at
least `k + 1`.

### One round as a formula

After the failure, node 0 gets one finite offer (from node 1), and node 1 gets one finite offer (from node 0).
So each minimum is a single sum. Prove these two formulas first.

**R1 · `have h : ∀ x, T x := by …`** changes the **context**: it adds a formula that holds for every `x`, so
`rw [h]` can use it at whatever stands in the goal. Start its proof with `intro x`. Placeholders:
`{α : Type} (f g : α → α) (a : α)`.

| Before | After the `have` | After `rw [h]` |
|---|---|---|
| `⊢ P (f a)` | `h : ∀ (x : α), f x = g x ⊢ P (f a)` | `⊢ P (g a)` |

**R2 · `simp [Fin.univ_succ]`** changes the **goal**: a minimum over all of `Fin 3` becomes a `min` of three
values. The lemma `Fin.univ_succ` splits the set of all elements of `Fin (n + 1)` into 0 and the rest.
Placeholders: `(f : Fin 3 → ℕ∞)`.

| Before | After |
|---|---|
| `⊢ P (Finset.univ.inf f)` | `⊢ P (min (f 0) (min (f 1) (f 2)))` |

**R3 · `simp`** on `⊤` changes the **goal**: `⊤ + a` becomes `⊤`, and `min ⊤ b` becomes `b`. An offer over a
missing link disappears. Placeholders: `(a b : ℕ∞)`.

| Before | After |
|---|---|
| `⊢ P (min (⊤ + a) b)` | `⊢ P b` |

**W1: a minimum with one finite offer.** `simp [toPay, fee, Fin.univ_succ]` does R2 and R3 in one call. It
needs the definitions as well as the lemma. In two steps, first without `fee`, you see the middle state:

```lean-goal
⊢ toPay price = 4 + price 2
⊢ min (fee 0 + price 0) (min (fee 1 + price 1) (fee 2 + price 2)) = 4 + price 2
```

### Induction on the number of rounds

**R4 · `induction k with`**, then `| zero => …` and `| succ k ih => …`, changes the **goal list**: one goal for
0, and one for `k + 1` with the induction hypothesis `ih` for `k`. Placeholders: `(Q : ℕ → Prop) (k : ℕ)`. (The
guide first writes `induction k` without names, so the infoview shows `n✝` for `k` and `a✝` for `ih`.)

| Before | After |
|---|---|
| `k : ℕ ⊢ Q k` | `⊢ Q 0`, `a✝ : Q n✝ ⊢ Q (n✝ + 1)` |

**R5 · `decide`** **closes** a goal in which every value is concrete: Lean computes both sides. It works on
`ℕ∞`, on an `∧` of such facts, on equations between functions on `Fin 3`, and on `noncomputable` definitions
like `round`. It fails as soon as a variable occurs.

| Before | After |
|---|---|
| `⊢ toPay ![1, 1, 6] = 10` | no goals |
| `⊢ balance 0 ≠ ⊤ ∧ ↑0 + 1 ≤ balance 0` | no goals |

**R6 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: it splits an `∧` into its parts. For
`A ∧ B ∧ C ∧ D` write four names. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `h1 : A, h2 : B ⊢ G` |

**R7 · `Function.iterate_succ_apply'`** is the lemma `f^[k + 1] x = f (f^[k] x)`: it takes off the *last*
application. With `rw` it changes the **goal**. If `f^[k]` is hidden in a definition such as `balance`, state
the equation in a `have` and give the lemma as its proof; Lean unfolds the definition to compare. Each `_` is
an argument that Lean finds. Placeholders: `{α : Type} (f : α → α) (k : ℕ) (x : α)`.

| Before | After |
|---|---|
| `⊢ P (f^[k + 1] x)` | `⊢ P (f (f^[k] x))` |
| `⊢ P (balance (k + 1))` | `hs : balance (k + 1) = save (balance k) ⊢ P (save (balance k))` |

The second row is `have hs : balance (k + 1) = save (balance k) := Function.iterate_succ_apply' _ _ _`, then
`rw [hs]`.

**R8 · `push_cast`** changes the **goal**: the cast of a sum becomes the sum of the casts. Placeholders:
`(k : ℕ) (P : ℕ∞ → Prop)`.

| Before | After |
|---|---|
| `⊢ P ↑(k + 1)` | `⊢ P (↑k + 1)` |

### Finite, and at least

**R9 · `refine ⟨?_, ?_, ?_, ?_⟩`** changes the **goal list**: one goal for each part of the `∧`. Placeholders:
`(A B C D : Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ B ∧ C ∧ D` | `⊢ A`, `⊢ B`, `⊢ C`, `⊢ D` |

**R10 · `apply WithTop.add_ne_top.2`** changes the **goal**. The lemma is `x + y ≠ ⊤ ↔ x ≠ ⊤ ∧ y ≠ ⊤`, and `.2`
is its right-to-left direction. `ℕ∞` is `WithTop ℕ` by definition, hence the name. In one line:
`exact WithTop.add_ne_top.2 ⟨ha, hb⟩`. Placeholders: `(a b : ℕ∞)`.

| Before | After |
|---|---|
| `⊢ a + b ≠ ⊤` | `⊢ a ≠ ⊤ ∧ b ≠ ⊤` |

**R11 · `exact ENat.one_ne_top`** **closes** the goal that 1 is finite.

| Before | After |
|---|---|
| `⊢ 1 ≠ ⊤` | no goals |

**R12 · `rw [add_comm]`** changes the **goal**: it swaps the two sides of the first sum that it finds, which in
`a + b ≤ x` is the whole left side. Placeholders: `(a b x : ℕ∞)`.

| Before | After |
|---|---|
| `⊢ a + b ≤ x` | `⊢ b + a ≤ x` |

**R13 · `gcongr`** changes the **goal**: it compares the two sides of `≤` position by position and keeps only the
parts that differ, so `c + a ≤ c + b` becomes `a ≤ b`. If `a ≤ b` is a hypothesis, the goal is **closed** at
once. Placeholders: `(a b c : ℕ∞)`.

| Before | After |
|---|---|
| `hab : a ≤ b ⊢ c + a ≤ c + b` | no goals |

**W2: the balance stays finite and grows.** The claim is `balance k ≠ ⊤ ∧ ↑k ≤ balance k`. In the `succ` case,
after `obtain` (R6), `rw [hs, h]` (R7, R1) and `push_cast` (R8), the goal is the first line. The second part of it
is the second line, `rw [add_comm]` (R12) gives the third, and `gcongr` (R13) closes that with `hl : ↑k ≤ balance k`:

```lean-goal
⊢ 1 + balance k ≠ ⊤ ∧ ↑k + 1 ≤ 1 + balance k
⊢ ↑k + 1 ≤ 1 + balance k
⊢ 1 + ↑k ≤ 1 + balance k
```

The exercise has two numbers that feed each other, instead of one.

---

## Part 2 · `poisoned`

Statement: with poisoned reverse, the estimates after `k` rounds are `![⊤, ⊤, 0]` for every `k ≥ 2`. The two
facts behind it are concrete, so `decide` (R5) proves them: the value after 2 rounds, and that one more round
does not change that value (it is a *fixed point*).

**R14 · `obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk`** changes the **context and the goal**. The lemma turns
`n ≤ k` into `∃ m, k = m + n`, and `rfl` replaces `k` by `m + n` everywhere. `k ≥ n` means `n ≤ k`, so it works
too. Placeholders: `(n k : ℕ) (Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `hk : k ≥ n ⊢ Q k` | `m : ℕ, hk : m + n ≥ n ⊢ Q (m + n)` |

**R15 · `rw [Function.iterate_add_apply]`** changes the **goal**. The lemma is `f^[m + n] x = f^[m] (f^[n] x)`:
the `n` applications next to `x` come first. Placeholders: `{α : Type} (f : α → α) (m n : ℕ) (x : α)`.

| Before | After |
|---|---|
| `⊢ P (f^[m + n] x)` | `⊢ P (f^[m] (f^[n] x))` |

**R16 · `exact Function.iterate_fixed hf m`** **closes** the goal: if one application does not change `x`, then
`m` applications do not either. Placeholders: `{α : Type} (f : α → α) (x : α) (hf : f x = x) (m : ℕ)`.

| Before | After |
|---|---|
| `hf : f x = x ⊢ f^[m] x = x` | no goals |

**W3: a countdown from 4 is 0 from step 4 on.** With `h4 : tick^[4] 4 = 0` and `hf : tick 0 = 0`, both by
`decide`: R14, R15, `rw [h4]`, and R16 closes the last line:

```lean-goal
⊢ tick^[k] 4 = 0
⊢ tick^[m + 4] 4 = 0
⊢ tick^[m] (tick^[4] 4) = 0
⊢ tick^[m] 0 = 0
```

**R17 · `induction k, hk using Nat.le_induction with`**, then `| base => …` and `| succ k hk ih => …`, changes
the **goal list**: induction that starts at `n` instead of 0. This is another route to Part 2, in place of
R14–R16; its `succ` case needs R7. Placeholders: `(n k : ℕ) (Q : ℕ → Prop)`. (As in R4, the table shows the
version without names.)

| Before | After |
|---|---|
| `hk : n ≤ k ⊢ Q k` | `⊢ Q n`, `hmn✝ : n ≤ n✝, a✝ : Q n✝ ⊢ Q (n✝ + 1)` |

---

## Traps

- A spec theorem ends in `:=`, and the hole is the `sorry` after `-- END SPEC`. Replace it with `by` and
  indented tactics. Without `by`, Lean says "Unknown identifier `intro`".
- `simp [round, c]` without `Fin.univ_succ` stops at `Finset.univ.inf fun u => …`. `simp [round, Fin.univ_succ]`
  without `c` stops at a `min` of three sums. You need all three names.
- `decide` cannot prove `round c 2 D 0 = 1 + D 1`: "Expected type must not contain free variables". `D` is a
  variable there. It cannot prove Part 2 in one call either, because `k` ranges over infinitely many numbers.
- `rw [h0]` before `rw [hs]` fails with "Did not find an occurrence of the pattern": the goal says
  `dv (k + 1) 0`, and `round` is hidden inside `dv`.
- `Function.iterate_succ_apply` (without `'`) takes off the *first* application: `f^[k + 1] x = f^[k] (f x)`. As
  the proof of `hs` it gives "Type mismatch".
- `omega` and `linarith` do not prove the `≤` goals in `ℕ∞`: `omega` says "No usable constraints found" (it only
  knows `ℕ` and `ℤ`), and `linarith` says "linarith failed to find a contradiction".
- Do R12 before `gcongr`. From `↑k + 1 + 1 ≤ 1 + dv k 1` it matches the wrong parts and leaves the false goal
  `↑k + 1 ≤ 1`.
- Without `push_cast`, `gcongr` leaves `↑(k + 1) ≤ dv k 1`, which does not match the hypothesis
  `↑k + 1 ≤ dv k 1`.
- `rw [WithTop.add_ne_top]` fails with "Did not find an occurrence of the pattern", because the goal says `ℕ∞` and
  the lemma says `WithTop`. Use `.2` with `exact` or `apply` (R10).
- Node 0's new estimate is `1 + dv k 1`, so its facts come from node **1**. Using node 0's fact there gives
  "Application type mismatch".
- `Nat.exists_eq_add_of_le` (without `'`) gives `2 + m` instead of `m + 2`. Then R15 puts the `m` rounds first, and
  `rw [h2]` does not find `(prRound c 2 nh)^[2] stale`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a formula for every `D` | `have h : ∀ D, … := by intro D; …` | R1 |
| a minimum over `Fin 3`, with `⊤` offers dropped | `simp [definitions, Fin.univ_succ]` | R2, R3 |
| induction on the number of rounds | `induction k with`, then `\| zero => …`, `\| succ k ih => …` | R4 |
| a concrete fact | `decide` | R5 |
| name the parts of an `∧` | `obtain ⟨t0, t1, l0, l1⟩ := ih` | R6 |
| round `k + 1` from round `k` | `have hs : … := Function.iterate_succ_apply' _ _ _` | R7 |
| `↑(k + 1)` → `↑k + 1` | `push_cast` | R8 |
| split an `∧` goal | `refine ⟨?_, ?_, ?_, ?_⟩` | R9 |
| a sum is finite | `exact WithTop.add_ne_top.2 ⟨ha, hb⟩` | R10 |
| 1 is finite | `ENat.one_ne_top` | R11 |
| line up a sum | `rw [add_comm]` | R12 |
| cancel an equal summand in `≤` | `gcongr` | R13 |
| `k ≥ n` → `k = m + n` | `obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk` | R14 |
| split `m + n` rounds | `rw [Function.iterate_add_apply]` | R15 |
| rounds from a fixed point | `exact Function.iterate_fixed hf m` | R16 |
| induction from `n` on | `induction k, hk using Nat.le_induction with` | R17 |
| see the state | infoview | |
