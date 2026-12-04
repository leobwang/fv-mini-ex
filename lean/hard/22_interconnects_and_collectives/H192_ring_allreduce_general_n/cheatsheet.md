# H192 · Ring all-reduce is correct for every n: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `def`, `if … then … else`, `rw`, `simp`, `have`, `ring`.
The ring addressing of E171 (`ZMod n`, `[NeZero n]`, `prev i = i - 1`, `ZMod.val`). The collectives of
E170, and the 4-node schedule of M323, which this problem proves for every n. **New here:** a run of
steps defined by recursion, induction with a free variable, casts `ℕ → ZMod n` (when two of them are
equal, and what `↑(n - 1)` is), and sums over `Finset.range` reindexed onto `ZMod n`.

Ring all-reduce (NCCL) on n nodes: every node starts with a vector of n chunks and must end with the
sum of all nodes' vectors. Node j sends to j + 1 and receives from `prev j = j - 1`.

- **Reduce-scatter**, n − 1 steps. At step s node i sends chunk `rsSched s i = i - s`, and the receiver
  adds it to its own copy. The partial sum of a chunk travels one hop per step and picks up one addend
  per hop. After n − 1 steps node j owns chunk j + 1, summed over all n nodes.
- **All-gather**, n − 1 steps. At step s node i sends chunk `agSched s i = i + 1 - s` (at step 0, the chunk
  it owns), and the receiver overwrites its copy. After n − 1 steps every node has every summed chunk.

On paper, n = 4, node j = 0: reduce-scatter updates its chunks 3, 2, 1 at steps 0, 1, 2, and chunk
1 = j + 1 ends with all four addends. Its chunk 0 is never touched by reduce-scatter.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[AddCommMonoid β]`
  is a requirement on `β` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ZMod n` | the integers mod n: nodes and chunks. `+` and `-` wrap around, and `ring` works on it |
| `[NeZero n]` | the assumption `n ≠ 0`; it makes `ZMod n` a finite type, so `∑ i, …` over all nodes exists |
| `↑s`, `↑(s + 1)` | the natural number `s` (or `s + 1`) cast into `ZMod n`, that is `s mod n` |
| `a.val` | the address of `a : ZMod n`: a natural number in `0 … n - 1` |
| `(↑k).val` | the address of the cast of `k`; it is `k` when `k < n` (R21) |
| `run step b t` | the table `b` after steps `0, …, t - 1` of `step` |
| `run rsStep x s j c` | chunk `c` at node `j` after `s` reduce-scatter steps |
| `run agStep (run rsStep x (n - 1)) s j c` | the same after all of reduce-scatter and `s` all-gather steps |
| `∑ k ∈ Finset.range m, f k` | `f 0 + f 1 + … + f (m - 1)` |
| `∑ i, f i` | the sum over every `i : ZMod n` (`Finset.univ`) |
| `x (j - ↑k) c` | chunk `c` at the node `k` hops upstream of `j` |
| `case zero`, `case succ` | the base goal and the step goal of an induction |
| `case pos`, `case neg` | the goals with the `if` guard true and false (R28) |
| `case hi`, `hj`, `left_neg`, `right_neg`, `h` | the five goals of the bijection lemma (R16) |

---

## Part 1 · `rs_untouched` (milestone 1)

Statement: for `s ≤ t` and `t + 1 < n`, after `s` reduce-scatter steps node `j`'s chunk `j - ↑(t + 1)` is
still `x j (j - ↑(t + 1))`. Step `u` updates chunk `j - ↑(u + 1)` at node `j`, and `u + 1 ≠ t + 1` as
natural numbers below n, hence as elements of `ZMod n`.

**R1 · `induction s with | zero => ?_ | succ s ih => ?_`** changes the **goal list and the context**: a
goal about `s : ℕ` becomes one for `0` and one for `s + 1`, and the second has `ih`, the statement for
`s`. In a proof, write each case's tactics after its `=>`. Placeholders: `(P : ℕ → Prop) (s : ℕ)`.

| Before | After |
|---|---|
| `s : ℕ ⊢ P s` | `⊢ P 0`, `s : ℕ, ih : P s ⊢ P (s + 1)` |

**R2 · `rw [f]`** changes the **goal**: it unfolds a definition. For a definition by recursion on ℕ, such
as `run`, the argument must be `0` or `t + 1`: at `t + 1` it unfolds one step. At `0` the definition is
its base case already, so `rfl` proves `f … 0 = base`. The guide's `acc f` is a running total:
`acc f 0 = 0`, `acc f (t + 1) = acc f t + f t`. Placeholders: `(f : ℕ → ℤ) (t : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (acc f (t + 1))` | `⊢ P (acc f t + f t)` |

**R3 · `push_cast`** changes the **goal**: it moves a cast inward, so `↑(s + 1)` becomes `↑s + 1`. Then
`ring` sees `↑s` as one unknown. Placeholders: `{n : ℕ} (s : ℕ)`, with the goal in `ZMod n`.

| Before | After |
|---|---|
| `⊢ P ↑(s + 1)` | `⊢ P (↑s + 1)` |

**R4 · `rw [if_neg]`** changes the **goal list**: an `if` becomes its else branch, and a side goal `¬c`
(the guard is false) comes second. Placeholders: `{α : Type} (c : Prop) [Decidable c] (a b : α)`.

| Before | After |
|---|---|
| `⊢ P (if c then a else b)` | `⊢ P b`, `⊢ ¬c` |

**R5 · `rw [if_pos hc]`** changes the **goal**: with `hc : c`, an `if` becomes its then branch. When the
guard reads `u = u` (the same term on both sides), `if_pos rfl` does it; Part 2 uses it that way.
Placeholders: as R4, plus `(hc : c)`.

| Before | After |
|---|---|
| `⊢ P (if c then a else b)` | `⊢ P a` |

**R6 · `sub_right_inj`** changes the **goal**: `a - b = a - c ↔ b = c` cancels the common left part.
Placeholders: `{α : Type} [AddGroup α] (a b c : α)`; `ZMod n` and ℤ qualify.

| Before | After |
|---|---|
| `⊢ P (a - b = a - c)` | `⊢ P (b = c)` |

**R7 · `ZMod.natCast_eq_natCast_iff'`** changes the **goal**: two casts are equal in `ZMod c` exactly when
the numbers have the same remainder, `(a : ZMod c) = b ↔ a % c = b % c`. Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (↑a = ↑b)` | `⊢ P (a % c = b % c)` |

**R8 · `Nat.mod_eq_of_lt h`** changes the **goal**: with `h : a < b`, `a % b` is `a`. Use it once per side,
with `t + 1 < n` and `s + 1 < n`. Placeholders: `(a b : ℕ) (h : a < b)`.

| Before | After |
|---|---|
| `⊢ P (a % b)` | `⊢ P a` |

**R9 · `omega`** **closes** a goal of linear arithmetic over ℕ and ℤ: `=`, `≠`, `≤`, `<`, `+`, `-`
(truncated on ℕ) and multiplication by numerals, using the hypotheses of that kind. Use it for side
conditions such as `s ≤ t` from `s + 1 ≤ t`, written `(by omega)` inside a `rw` or `exact`.

| Before | After |
|---|---|
| `hst : s + 1 ≤ t ⊢ ¬t + 1 = s + 1` | closed |

**W1: R6, R7, R8 and R9 in a chain.** Two hop counts `a < b < n` name different nodes:

```lean-goal
⊢ ¬j - ↑a = j - ↑b
⊢ ¬↑a = ↑b
⊢ ¬a % n = b % n
⊢ ¬a = b
```

---

## Part 2 · `rs_partial` (milestone 2)

Statement: for `s ≤ n - 1`, after `s` steps node `j`'s chunk `j - ↑s` is the sum of
`x (j - ↑k) (j - ↑s)` over `k = 0, …, s`: the inputs of nodes `j, j - 1, …, j - s`.

**R10 · `induction s generalizing j with | zero => ?_ | succ s ih => ?_`** changes the **goal list and
the context** as R1, but `ih` starts with `∀ j`: it holds at every node, not only the goal's `j`. The
step needs that, because node `j`'s new value reads the upstream node `prev j`. Placeholders:
`{α : Type} (P : ℕ → α → Prop) (s : ℕ) (j : α)`.

| Before | After |
|---|---|
| `s : ℕ, j : α ⊢ P s j` | `j : α ⊢ P 0 j`, `s : ℕ, ih : ∀ (j : α), P s j, j : α ⊢ P (s + 1) j` |
| `hsm : s ≤ m, j : α ⊢ P s j` | `ih : s ≤ m → ∀ (j : α), P s j, hsm : s + 1 ≤ m, j : α ⊢ P (s + 1) j` |
| `j : α, d : ℕ, hd : d ≤ s ⊢ P s j d` (with `generalizing j d`) | `ih : ∀ (j : α) {d : ℕ}, d ≤ s → P s j d, hd : d ≤ s + 1 ⊢ P (s + 1) j d` |

**Argument order of `ih`.** A hypothesis that mentions `s` (row 2: `hsm : s ≤ m`) is moved into `ih`
as well, ahead of the generalized `j`, so `ih` takes the bound first and the node second:
`ih (by omega) j'`, not `ih j'`. A generalized variable keeps its binder (row 3): `{d : ℕ}` stays
implicit, so give the node and the bound, `ih j' h`, and Lean reads `d` off the type of `h`; or name
the arguments, `ih (j := j') (d := d') h`. Milestone 2 has row 2's shape, milestone 5 row 3's.

**R11 · `Finset.sum_range_succ'`** changes the **goal**: it peels the **first** term off a sum over
`range (m + 1)` and shifts the rest, `∑ i ∈ range (m + 1), f i = ∑ i ∈ range m, f (i + 1) + f 0`.
(`Finset.sum_range_succ`, without the prime, peels off the last term.) Placeholders:
`{β : Type} [AddCommMonoid β] (f : ℕ → β) (m : ℕ)`; any `AddCommMonoid R` qualifies.

| Before | After |
|---|---|
| `⊢ P (∑ i ∈ Finset.range (m + 1), f i)` | `⊢ P (∑ k ∈ Finset.range m, f (k + 1) + f 0)` |

**R12 · `add_comm`** changes the **goal**: `a + b = b + a`, at the first `+` that `rw` finds. Placeholders:
`{β : Type} [AddCommMonoid β] (a b : β)`.

| Before | After |
|---|---|
| `⊢ P (a + b)` | `⊢ P (b + a)` |

**R13 · `congr 1`** changes the **goal list**: `f a b = f a' b'` becomes `a = a'` and `b = b'`. An argument
that is the same on both sides gives no goal. On `u + v = u' + v'` it gives `u = u'` and `v = v'`.
Placeholders: `{α β γ : Type} (f : α → β → γ) (a a' : α) (b b' : β)`.

| Before | After |
|---|---|
| `⊢ f a b = f a' b'` | `⊢ a = a'`, `⊢ b = b'` |

**R14 · `apply Finset.sum_congr rfl`, then `intro k hk`** changes the **goal and the context**: two sums
over the same set are equal when the summands agree on it. Placeholders:
`{β : Type} [AddCommMonoid β] (f g : ℕ → β) (m : ℕ)`.

| Before | After `apply Finset.sum_congr rfl` | After `intro k hk` |
|---|---|---|
| `⊢ ∑ k ∈ Finset.range m, f k = ∑ k ∈ Finset.range m, g k` | `⊢ ∀ x ∈ Finset.range m, f x = g x` | `hk : k ∈ Finset.range m ⊢ f k = g k` |

**R15 · `Nat.cast_zero`, then `sub_zero`** change the **goal**: `↑0` is `0`, and `j - 0` is `j`.
Placeholders: `{n : ℕ} (j : ZMod n)`.

| Before | After `rw [Nat.cast_zero]` | After `rw [sub_zero]` |
|---|---|---|
| `⊢ P (j - ↑0)` | `⊢ P (j - 0)` | `⊢ P j` |

**W2: induction generalizing the node.** `back t j` walks `t` hops upstream from `j`:
`back 0 j = j`, `back (t + 1) j = back t (j - 1)`. The step moves to `j - 1` first, so `ih` is needed at
`j - 1` (R10). Then R2, `rw [ih (j - 1)]`, R3 and `ring` prove `back t j = j - ↑t`:

```lean-goal
⊢ back t j = j - ↑t
```

---

## Part 3 · `sum_range_sub` (milestone 3)

Statement: `∑ k ∈ range n, f (j - ↑k) = ∑ i, f i`. The n hops back from `j` visit every node once, so
`k ↦ j - ↑k` is a bijection from `range n` onto `ZMod n`, with inverse `i ↦ (j - i).val`.

**R16 · `apply Finset.sum_nbij' i j`** changes the **goal list**: a sum equation becomes five goals for
the maps `i` (left index to right) and `j` (back). They are: `i` lands in the right set (`hi`), `j` lands
in the left set (`hj`), `j (i a) = a` (`left_neg`), `i (j a) = a` (`right_neg`), and the summands match
along `i` (`h`). Each starts with `∀ a ∈ …`, so `intro` first. The goals come out beta-reduced
(`m - 1 - (m - 1 - a)` below, not `(fun k => m - 1 - k) ((fun k => m - 1 - k) a)`), so a `rw` such as
R20 fires right after `intro`. The guide's example reverses `range m`
with `k ↦ m - 1 - k` both ways. Placeholders: `{β : Type} [AddCommMonoid β] (f : ℕ → β) (m : ℕ)`.

| Before | After |
|---|---|
| `⊢ ∑ k ∈ Finset.range m, f k = ∑ k ∈ Finset.range m, f (m - 1 - k)` | `⊢ ∀ a ∈ Finset.range m, m - 1 - a ∈ Finset.range m`, `⊢ ∀ a ∈ Finset.range m, m - 1 - a ∈ Finset.range m`, `⊢ ∀ a ∈ Finset.range m, m - 1 - (m - 1 - a) = a`, `⊢ ∀ a ∈ Finset.range m, m - 1 - (m - 1 - a) = a`, `⊢ ∀ a ∈ Finset.range m, f a = f (m - 1 - (m - 1 - a))` |

**R17 · `Finset.mem_univ`** **closes** `a ∈ Finset.univ`: every element of a finite type is in it. Write
`exact Finset.mem_univ _`.

**R18 · `Finset.mem_range`** changes the **goal**, or a hypothesis with `at hk`: `k ∈ range m ↔ k < m`.
Placeholders: `(k m : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (k ∈ Finset.range m)` | `⊢ P (k < m)` |

**R19 · `ZMod.val_lt`** **closes** `a.val < n` for `a : ZMod n`; it needs `[NeZero n]`. Write
`exact ZMod.val_lt _`, or `have := ZMod.val_lt a` to put the bound in the context.

**R20 · `sub_sub_cancel`** changes the **goal**: `a - (a - b) = b`. Placeholders:
`{α : Type} [AddCommGroup α] (a b : α)`; `ZMod n` qualifies.

| Before | After |
|---|---|
| `⊢ P (a - (a - b))` | `⊢ P b` |

**R21 · `ZMod.val_natCast_of_lt h`** changes the **goal**: with `h : a < n`, the address of the cast
`(a : ZMod n)` is `a`. Placeholders: `{n a : ℕ} (h : a < n)`.

| Before | After |
|---|---|
| `⊢ P (↑a).val` | `⊢ P a` |

**R22 · `ZMod.natCast_zmod_val`** changes the **goal**: casting the address back gives the element,
`(a.val : ZMod n) = a`; it needs `[NeZero n]`. Placeholders: `{n : ℕ} [NeZero n] (a : ZMod n)`.

| Before | After |
|---|---|
| `⊢ P ↑a.val` | `⊢ P a` |

**W3: reindexing by the address.** `k ↦ ↑k` sends `range n` onto `ZMod n`, with inverse `i ↦ i.val`.
After R16 the five goals are:

```lean-goal
⊢ ∀ a ∈ Finset.range n, ↑a ∈ Finset.univ
⊢ ∀ a ∈ Finset.univ, a.val ∈ Finset.range n
⊢ ∀ a ∈ Finset.range n, (↑a).val = a
⊢ ∀ a ∈ Finset.univ, ↑a.val = a
⊢ ∀ a ∈ Finset.range n, f ↑a = f ↑a
```

They close with R17; R18 and R19; R18 at `hk` and R21; R22; `rfl`. Milestone 3 is the same with
`j - ↑k`, plus R20 to cancel `j`.

---

## Part 4 · `rs_owned` (milestone 4)

Statement: `run rsStep x (n - 1) j (j + 1) = ∑ i, x i (j + 1)`. Milestone 2 at `s = n - 1` speaks of
chunk `j - ↑(n - 1)`, which is `j + 1` because `↑(n - 1) = ↑n - 1 = -1` in `ZMod n`.

**R23 · `Nat.cast_sub h`** changes the **goal**: with `h : m ≤ k`, `↑(k - m) = ↑k - ↑m`. Without `h` the
cast of a truncated subtraction cannot be split. `NeZero.one_le : 1 ≤ n` is the `h` for `m = 1`.
Placeholders: `{n : ℕ} [NeZero n]`.

| Before | After `rw [Nat.cast_sub NeZero.one_le]` |
|---|---|
| `⊢ P ↑(n - 1)` | `⊢ P (↑n - ↑1)` |

**R24 · `ZMod.natCast_self`** changes the **goal**: `(n : ZMod n) = 0`. Placeholders: `{n : ℕ}`.

| Before | After |
|---|---|
| `⊢ P ↑n` | `⊢ P 0` |

**R25 · `rw [e] at h`** changes the **context**: it rewrites the hypothesis `h`, and the goal stays.
Placeholders: `{α : Type} (a b : α) (e : a = b)`.

| Before | After |
|---|---|
| `h : P a ⊢ Q b` | `h : P b ⊢ Q b` |

**R26 · `Nat.sub_add_cancel h`** changes the **goal**, or a hypothesis with `at h`: with `h : m ≤ k`,
`k - m + m = k`. Here `range (n - 1 + 1)` becomes `range n`. Placeholders: `{n : ℕ} [NeZero n]`, with
`h := NeZero.one_le`.

| Before | After |
|---|---|
| `⊢ P (n - 1 + 1)` | `⊢ P n` |

---

## Part 5 · `ag_spread` (milestone 5)

Statement: for every `s` and `d ≤ s` (no bound on `s` is needed), after reduce-scatter and `s` all-gather steps node `j`'s chunk
`j + 1 - ↑d` is fully reduced. At step `s` node `j` receives chunk `agSched s (prev j) = j - ↑s` from
`prev j`, which has held it fully reduced since step `s` began.

**R27 · `obtain rfl : d = e := by tac`** changes the **context**: it proves `d = e` and replaces the
local variable `d` by `e` everywhere. Placeholders: `(d : ℕ) (hd : d ≤ 0)`, with `tac := omega`.

| Before | After `obtain rfl : d = 0 := by omega` |
|---|---|
| `hd : d ≤ 0 ⊢ P d` | `hd : 0 ≤ 0 ⊢ P 0` |

**R28 · `split_ifs with h`** changes the **goal list and the context**: an `if` in the goal becomes two
goals, one with `h : c` and the then branch, one with `h : ¬c` and the else branch. Placeholders:
`{α : Type} (c : Prop) [Decidable c] (a b : α)`.

| Before | After |
|---|---|
| `⊢ P (if c then a else b)` | `h : c ⊢ P a`, `h : ¬c ⊢ P b` |

**R29 · `by_contra h`** changes the **goal and the context**: the goal becomes `False`, with the negated
goal as `h`. Placeholders: `(d s : ℕ)`.

| Before | After |
|---|---|
| `⊢ d ≤ s` | `h : ¬d ≤ s ⊢ False` |

**R30 · `apply h`** with `h : ¬c` changes the **goal**: `¬c` is `c → False`, so the goal `False` becomes
`c`. Placeholders: `(c : Prop) (h : ¬c)`.

| Before | After |
|---|---|
| `h : ¬c ⊢ False` | `⊢ c` |

**W4: a relay down a line of nodes.** `relay s b j` copies the upstream value to node `j` when
`j - 1 = ↑s`, and `relays b t` runs steps `0, …, t - 1`. After `t` steps nodes `0, …, t` hold `b 0`:

```lean-goal
⊢ relays b t ↑d = b 0
```

The proof is the shape of milestone 5: induction on `t` with `d` free (R10); base `d = 0` (R27); step
R2, R28. Guard true: `rw [h]`, then `ih` at `d := t`. Guard false: `d ≤ t` by R29, R27 (`d = t + 1`),
R30, then R3 and `ring` show the guard holds after all.

---

## Part 6 · `final_eq_sum`

Statement: `final x j c = ∑ i, x i c` for every node `j` and chunk `c`. Every chunk is `j + 1 - ↑d` for
the hop count `d = (j + 1 - c).val`, which is `≤ n - 1` by R19. So rewrite `c` into that form (R22 and
`ring` prove `j + 1 - ↑(j + 1 - c).val = c`) and apply milestone 5 at `s = n - 1`. The entries are R2,
R9, R19 and R22.

---

## Traps

- The spec theorem ends in `:=` and its hole is the `sorry` after `-- END SPEC`. Replace that `sorry` with
  `by` and indented tactics. Without `by`, `have hc : … := by …` still parses as a term, and the first `rw`
  after it gives "Unknown identifier `rw`".
- Induction without `generalizing j` gives an `ih` about one node only. The step needs it at `prev j`, and
  then nothing matches (R10).
- `Fin n` is not a ring at the pin, so `ring` fails there. In `ZMod n`, unfold `prev` and the schedule
  first (`rw [prev]`), push the casts (R3), then `ring` works.
- `↑(n - 1)` is not `↑n - 1` by `push_cast` alone: ℕ subtraction truncates. Supply `1 ≤ n` with R23.
- `(↑a : ZMod n) = ↑b` does not give `a = b` without `a, b < n`: in `ZMod 4`, `↑1 = ↑5`. The bound goes into
  R8 for each side.
- `rw [run]` only fires on `run … 0` or `run … (t + 1)`. On `run … (n - 1)` it fails with "Failed to
  rewrite using equation theorems for `run`": that is why the milestones do the induction, at `s` and
  `s + 1`.
- `try?` on the main theorem prints "Try these: grind only [ZMod.natCast_self]", then the kernel
  rejects that proof ("application type mismatch … decide (2 = 0) = false"). Run on its own, the
  suggestion fails too ("`grind` failed"). Ignore it: this is a `grind` bug, not a hint.
- `Finset.sum_range_succ` peels off the last term; this proof needs the first one, `Finset.sum_range_succ'`
  (R11).
- `rw [h]` with `h : c = …` rewrites every `c` in the goal. In the main theorem `rw [← hc]` is what you want:
  it turns each `c` into `j + 1 - ↑(j + 1 - c).val`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on the step | `induction s with \| zero => … \| succ s ih => …` | R1 |
| … with `ih` for every node | `induction s generalizing j with …` | R10 |
| unfold one step of `run` | `rw [run]` (argument `t + 1`); at `0`: `rfl` | R2 |
| `↑(s + 1) → ↑s + 1` | `push_cast` | R3 |
| `if` guard false / true | `rw [if_neg]` (side goal `¬c`) / `rw [if_pos h]`, `if_pos rfl` | R4, R5 |
| split an `if` | `split_ifs with h` | R28 |
| `j - a = j - b → a = b` | `rw [sub_right_inj]` | R6 |
| equal casts → equal remainders | `rw [ZMod.natCast_eq_natCast_iff']` | R7 |
| drop `% n` below n | `rw [Nat.mod_eq_of_lt h]` | R8 |
| linear ℕ arithmetic | `omega`, `(by omega)` | R9 |
| first term off a `range` sum | `rw [Finset.sum_range_succ']` | R11 |
| swap `a + b` | `rw [add_comm]` | R12 |
| match arguments | `congr 1` | R13 |
| sums term by term | `apply Finset.sum_congr rfl; intro k hk` | R14 |
| `j - ↑0 → j` | `rw [Nat.cast_zero, sub_zero]` | R15 |
| reindex a sum | `apply Finset.sum_nbij' (fun k => …) (fun i => …)` | R16 |
| `a ∈ univ` / `k ∈ range m` | `Finset.mem_univ _` / `rw [Finset.mem_range]` | R17, R18 |
| address bound / cast back | `ZMod.val_lt _` / `ZMod.natCast_zmod_val` | R19, R22 |
| address of a cast below n | `ZMod.val_natCast_of_lt h` | R21 |
| `a - (a - b) → b` | `rw [sub_sub_cancel]` | R20 |
| `↑(n - 1) → ↑n - ↑1 → 0 - ↑1` | `rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self]` | R23, R24 |
| rewrite a hypothesis | `rw [e] at h` | R25 |
| `n - 1 + 1 → n` | `Nat.sub_add_cancel NeZero.one_le` | R26 |
| substitute a value | `obtain rfl : d = 0 := by omega` | R27 |
| prove by contradiction | `by_contra h`, then `apply h` | R29, R30 |
| identities in `ZMod n` | `ring` (after unfolding and `push_cast`) | TACTIC_STATES |
| see the state | infoview | |
