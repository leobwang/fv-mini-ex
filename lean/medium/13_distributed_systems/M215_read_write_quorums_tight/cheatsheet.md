# M215 · Read/write quorums: R + W > N, and it is tight: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E135 (majority quorums intersect) is the warm-up for Part 1,
but its lemmas are repeated here. **New here:** building a `Finset` with `filter`, its complement, and
counting both.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `apply` or `exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket is a requirement on `α` (a
  *type class*): `[Fintype α]` says α has finitely many elements, `[DecidableEq α]` says equality on α can be
  computed. `Fin n` meets both.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n` | the type of the `n` replicas `0, …, n - 1` |
| `Finset (Fin n)` | a finite set of replicas |
| `Q.card` | the number of members of `Q` |
| `(s ∩ t).Nonempty` | some element is in both `s` and `t` |
| `Disjoint s t` | no element is in both `s` and `t` |
| `Finset.univ` | the set of all elements, here all `n` replicas |
| `Fintype.card α` | the number of elements of the type `α` |
| `↑i` | `i.val`, the index `i : Fin n` as a natural number |
| `{i \| ↑i < m}` | `Finset.univ.filter (fun i => i.val < m)`, the elements with index below `m` |
| `sᶜ` | the complement of `s`: every element not in `s` |
| `a - b` in `ℕ` | subtraction that stops at 0 |

---

## Part 1 · `read_meets_write`

Statement: if `n < R + W`, a set of at least `R` replicas and a set of at least `W` replicas share a replica.

**R1 · `unfold D at h`** changes the **context**: in the hypothesis `h`, a defined name is replaced by its body.
Placeholders: `D` is `Big`, defined by `def Big (S : Finset (Fin 10)) : Prop := 5 < S.card`.

| Before | After |
|---|---|
| `hS : Big S ⊢ G` | `hS : 5 < S.card ⊢ G` |

**R2 · `apply Finset.inter_nonempty_of_card_lt_card_add_card hts hus`** changes the **goal**: "they overlap"
becomes a comparison of sizes. The lemma is
`t ⊆ s → u ⊆ s → s.card < t.card + u.card → (t ∩ u).Nonempty`: two subsets of `s` whose sizes add up to more
than the size of `s` overlap. You give the two subset facts, and `apply` leaves the last hypothesis as the
goal. Placeholders: `{α : Type} [DecidableEq α] (s t u : Finset α) (hts : t ⊆ s) (hus : u ⊆ s)`.

| Before | After |
|---|---|
| `⊢ (t ∩ u).Nonempty` | `⊢ s.card < t.card + u.card` |

**R3 · `Finset.subset_univ s`** **closes** the goal `s ⊆ Finset.univ`: every set is inside the set of all
elements. Use it as an argument of R2, with `Finset.univ` as the big set. Placeholders:
`{α : Type} [Fintype α] (s : Finset α)`.

| Before | After |
|---|---|
| `⊢ s ⊆ Finset.univ` | no goals |

**R4 · `rw [Finset.card_univ]`** changes the **goal**: the size of the set of all elements becomes the size of
the type. Placeholders: `{α : Type} [Fintype α]`.

| Before | After |
|---|---|
| `⊢ P Finset.univ.card` | `⊢ P (Fintype.card α)` |

**R5 · `rw [Fintype.card_fin]`** changes the **goal**: `Fin n` has `n` elements. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Fintype.card (Fin n))` | `⊢ P n` |

**R6 · `omega`** **closes** a linear equation or inequality over `ℕ` or `ℤ` that follows from the hypotheses in
the context. It reads `+`, `-`, multiplication by a numeral, `<`, `≤` and `=`. Anything else, such as `S.card`,
is an unknown number. It does not look inside your definitions, so use R1 or R10 first. Placeholders:
`(a b c : ℕ)`.

| Before | After |
|---|---|
| `h : 2 * a + b ≤ c ⊢ b ≤ c - a` | no goals |

**W1: overlap by counting.** `A` and `B` are inside a set `S` with `S.card ≤ 8`, `A` has more than 5 members
(`Big A`), and `3 ≤ B.card`. The goals after R1 and R2, before `omega` (R6) closes the last one. In the
exercise the big set is `Finset.univ`, so the subset facts come from R3 and the size from R4 and R5.

```lean-goal
⊢ (A ∩ B).Nonempty
⊢ S.card < A.card + B.card
```

---

## Part 2 · `disjoint_quorums_exist`

Statement: if `R + W ≤ n`, there are a set of at least `R` replicas and a set of at least `W` replicas with no
common replica. You choose both sets. R5 and R6 from Part 1 are used again.

### The size of the first set

**R7 · `rw [Fin.card_filter_val_lt]`** changes the **goal**: the number of indices below `m` becomes `min n m`
(there are only `n` indices, so `m` alone would be wrong for `m > n`). Placeholders: `(n m : ℕ)`. Write the set
as `Finset.univ.filter (fun i : Fin n => i.val < m)`; the infoview prints it in the short form below.

| Before | After |
|---|---|
| `⊢ P {i \| ↑i < m}.card` | `⊢ P (min n m)` |

**R8 · `omega` with `min`** **closes** the goal. `omega` also reads `min` and `max`, and uses the hypotheses to
decide which side is smaller. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `h : a + 2 ≤ b ⊢ min a b = a` | no goals |

### Giving the two sets

**R9 · `refine ⟨a, b, ?_, ?_, ?_⟩`** changes the **goal list**: you give the two witnesses `a` and `b`, and one
goal is left for each part of the `∧`. Placeholders:
`{α : Type} (a b : α) (P Q : α → Prop) (T : α → α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ x y, P x ∧ Q y ∧ T x y` | `⊢ P a`, `⊢ Q b`, `⊢ T a b` |

**R10 · `unfold D`** changes the **goal**: R1 without `at`. Placeholders: `D` is `Big` from R1.

| Before | After |
|---|---|
| `⊢ Big S` | `⊢ 5 < S.card` |

**R11 · `rw [h]` that closes the goal** changes the **goal**, then **closes** it. After every rewrite `rw` tries
`rfl`, and `rfl` proves `a ≤ a` as well as `a = a`. So here no `omega` is needed after the `rw`. Placeholders:
`(a b : ℕ)`.

| Before | After |
|---|---|
| `h : b = a ⊢ a ≤ b` | no goals |

### The size of the complement

**R12 · `rw [Finset.card_compl]`** changes the **goal**: the complement has all the elements except those of `s`.
The size of the type appears as `Fintype.card α`, so R5 is the usual next step. Placeholders:
`{α : Type} [Fintype α] [DecidableEq α] (s : Finset α)`.

| Before | After |
|---|---|
| `⊢ P sᶜ.card` | `⊢ P (Fintype.card α - s.card)` |

**R13 · `exact disjoint_compl_right`** **closes** the goal: a set and its complement have no common element. The
lemma takes no explicit argument, so do not write `disjoint_compl_right s`. (`disjoint_compl_left` is the
mirror image, `Disjoint sᶜ s`.) Placeholders: `{α : Type} [Fintype α] [DecidableEq α] (s : Finset α)`.

| Before | After |
|---|---|
| `⊢ Disjoint s sᶜ` | no goals |

**W2: counting a complement.** 6 of the 10 nodes have index at least 4. The goals after R12, R5 and R7, before
`omega` (R8) closes the last one:

```lean-goal
⊢ {i | ↑i < 4}ᶜ.card = 6
⊢ Fintype.card (Fin 10) - {i | ↑i < 4}.card = 6
⊢ 10 - {i | ↑i < 4}.card = 6
⊢ 10 - min 10 4 = 6
```

**W3: a set and its complement as witnesses.** `refine ⟨{0, 1, 2}, {0, 1, 2}ᶜ, ?_, ?_⟩` (R9) splits the 10 nodes
into two parts. The library lemma `Finset.union_compl s : s ∪ sᶜ = Finset.univ` closes the first goal (the
exercise does not need it), and R13 closes the second:

```lean-goal
⊢ ∃ A B, A ∪ B = Finset.univ ∧ Disjoint A B
⊢ {0, 1, 2} ∪ {0, 1, 2}ᶜ = Finset.univ
⊢ Disjoint {0, 1, 2} {0, 1, 2}ᶜ
```

---

## Traps

- Write the first set with `Finset.univ.filter (fun i : Fin n => i.val < R)`. A bare `{i | i.val < R}` as a
  witness in `refine` fails with "Invalid field notation: Type of i is not known", and
  `{i : Fin n | i.val < R}.card` fails with "does not contain `Function.card`". With the type added,
  `refine ⟨{i : Fin n | i.val < R}, …⟩` fails with "Application type mismatch: The argument {i | ↑i < R}
  has type Set (Fin n) but is expected to have type Finset (Fin n)": there Lean reads the braces as a `Set`,
  not a `Finset`. The infoview prints your `filter` in this short form, but that text cannot always be
  pasted back.
- `min n R = R` is false in general. `omega` proves it only because `h : R + W ≤ n` is in the context. If
  `omega` reports a counterexample with `R` above `n`, `h` is missing.
- `omega` does not unfold `IsReadQuorum` or `IsWriteQuorum`. With `hr : IsReadQuorum R Qr` still folded, it
  ignores `hr` and fails.
- After `rw [Finset.card_compl]` the goal has `Fintype.card (Fin n)`, not `Finset.univ.card`. Use
  `Fintype.card_fin` (R5) directly: `rw [Finset.card_univ]` fails there.
- An `omega` after a `rw` that already closed the goal (R11) gives the error "No goals to be solved". Delete it.
- `apply` on R2's lemma without the two subset facts leaves a goal `A ⊆ ?s` with the big set still unknown.
  Pass `(Finset.subset_univ A) (Finset.subset_univ B)`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a definition in a hypothesis / in the goal | `unfold D at h` / `unfold D` | R1, R10 |
| two sets overlap, by counting | `apply Finset.inter_nonempty_of_card_lt_card_add_card hts hus` | R2 |
| `s ⊆ Finset.univ` | `Finset.subset_univ s` | R3 |
| size of the set of all `Fin n` | `rw [Finset.card_univ, Fintype.card_fin]` | R4, R5 |
| linear arithmetic over `ℕ`, also with `-`, `min`, `max` | `omega` | R6, R8 |
| the set of indices below `m` | `Finset.univ.filter (fun i : Fin n => i.val < m)` | R7 |
| its size, `min n m` | `rw [Fin.card_filter_val_lt]` | R7 |
| prove `∃ x y, A ∧ B ∧ C` | `refine ⟨a, b, ?_, ?_, ?_⟩` | R9 |
| `a ≤ b` when `h : b = a` | `rw [h]` (closes the goal by `rfl`) | R11 |
| size of a complement in `Fin n` | `rw [Finset.card_compl, Fintype.card_fin]` | R12, R5 |
| a set and its complement are disjoint | `exact disjoint_compl_right` | R13 |
