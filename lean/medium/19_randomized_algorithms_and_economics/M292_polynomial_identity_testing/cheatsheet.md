# M292 · Polynomial identity testing at a random point: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's polynomials and their roots, sizes of
finite sets (`Finset.card`), chains of inequalities with `calc`, and the probability of an event under a
uniform distribution (`PMF.uniformOfFintype`).

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**) or that it
**closes** the goal, lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. When the part is itself a statement, `P : Prop → Prop`.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[AddGroup α]` is a
  requirement on `α` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `[Field F] [Fintype F] [DecidableEq F]` | `F` is a finite field whose equality can be computed, such as the integers mod a prime |
| `Polynomial F` | polynomials in one variable with coefficients in `F` |
| `Polynomial.eval r f` | the value of `f` at the point `r`. You type `f.eval r`; Lean prints the point first |
| `f.natDegree` | the degree of `f` as a natural number (0 for the zero polynomial) |
| `p.IsRoot a` | `a` is a root of `p`: the value of `p` at `a` is 0 |
| `p.roots` | the roots of `p` as a `Multiset`: a list without order, where a double root appears twice |
| `m.toFinset` | the multiset `m` with repetitions dropped: a `Finset` (finite set) |
| `S.card`, `m.card` | the number of elements of `S`; for a multiset, repetitions count |
| `Finset.univ` | the finite set of all elements of a finite type |
| `{r \| s r}.card` | how many `r` satisfy `s r`; you type `(Finset.univ.filter fun r => s r).card` |
| `S ⊆ T` | every element of `S` is in `T` |
| `Fintype.card F` | the number of elements of the type `F` |
| `↑A` with `A : Set α` | the set `A` used as a type, as in `Fintype.card ↑A` |
| `↑n` with `n : ℕ` | the natural number `n` cast into `ENNReal`, the real numbers `≥ 0` together with `∞` |
| `(PMF.uniformOfFintype F).toOuterMeasure A` | the probability that a uniform draw from `F` lands in the set `A` |

---

## Part 1 · `pit_card`

Statement: if `f ≠ g` and both degrees are at most `d`, then at most `d` points `r` of `F` satisfy
`f.eval r = g.eval r`. Such a point is a root of the difference `f - g`, and a nonzero polynomial has at most
as many roots as its degree.

The theorem ends in `:=`, so a tactic proof starts with `by`: replace `sorry` with `by`, and write the tactics
indented below it.

### From two polynomials to one

**R1 · `have hne : a - b ≠ 0 := sub_ne_zero.mpr h`** changes the **context**. The lemma is
`sub_ne_zero : a - b ≠ 0 ↔ a ≠ b`, and `.mpr` uses it right to left. Placeholders:
`{α : Type} [AddGroup α] (a b : α) (h : a ≠ b)`, any goal `G`. `AddGroup` means that α has `+`, `0` and `-`;
numbers and `Polynomial F` qualify.

| Before | After |
|---|---|
| `h : a ≠ b ⊢ G` | `h : a ≠ b, hne : a - b ≠ 0 ⊢ G` |

### A subset, one element at a time

State the subset as a fact of its own, `have hsub : … ⊆ … := by`, and prove it with R2–R8.

**R2 · `intro a ha`** changes the **goal and the context**: `S ⊆ T` means "every `a` in `S` is in `T`", so
`intro` works on it. Placeholders: `{α : Type} (S T : Finset α)`.

| Before | After |
|---|---|
| `⊢ S ⊆ T` | `a : α, ha : a ∈ S ⊢ a ∈ T` |

**R3 · `rw [Finset.mem_filter] at ha`** changes the **context**: membership in a filtered set becomes "in the
base set, and satisfies the condition". `ha.2` is then the second half, a proof of `s a`. Placeholders:
`{α : Type} (S : Finset α) (s : α → Prop) [DecidablePred s]` (`s a` can be computed; equations in a type with
`DecidableEq` qualify), `(a : α)`, any goal `G`.

| Before | After |
|---|---|
| `ha : a ∈ Finset.filter s S ⊢ G` | `ha : a ∈ S ∧ s a ⊢ G` |

**R4 · `rw [Multiset.mem_toFinset]`** changes the **goal**: dropping repetitions does not change which elements
are in. Placeholders: `{α : Type} [DecidableEq α] (m : Multiset α) (a : α)`.

| Before | After |
|---|---|
| `⊢ P (a ∈ m.toFinset)` | `⊢ P (a ∈ m)` |

**R5 · `rw [Polynomial.mem_roots hp]`** changes the **goal**. The lemma is
`p ≠ 0 → (a ∈ p.roots ↔ p.IsRoot a)`, and `hp` proves its hypothesis `p ≠ 0`. Placeholders:
`{F : Type} [Field F] (p : Polynomial F) (hp : p ≠ 0) (a : F)`.

| Before | After |
|---|---|
| `⊢ P (a ∈ p.roots)` | `⊢ P (p.IsRoot a)` |

**R6 · `rw [Polynomial.IsRoot.def]`** changes the **goal**: "is a root" is written out as an equation.
Placeholders: `{F : Type} [Field F] (p : Polynomial F) (a : F)`.

| Before | After |
|---|---|
| `⊢ P (p.IsRoot a)` | `⊢ P (Polynomial.eval a p = 0)` |

**R7 · `rw [Polynomial.eval_sub]`** changes the **goal**: the value of a difference is the difference of the
values. Placeholders: `{F : Type} [Field F] (p q : Polynomial F) (a : F)`.

| Before | After |
|---|---|
| `⊢ P (Polynomial.eval a (p - q))` | `⊢ P (Polynomial.eval a p - Polynomial.eval a q)` |

**R8 · `rw [sub_eq_zero]`** changes the **goal**. The lemma is `a - b = 0 ↔ a = b`. Placeholders:
`{α : Type} [AddGroup α] (a b : α)`; every field qualifies.

| Before | After |
|---|---|
| `⊢ P (a - b = 0)` | `⊢ P (a = b)` |

### Counting: a chain of inequalities

**R9 · `calc`** **closes** a goal `a ≤ d` by a chain of steps. Each line proves one step, and `_` stands for the
right side of the line above. All steps start in the same column. Placeholders:
`(a b c d : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d)`.

```lean
calc a
  _ ≤ b := h1
  _ ≤ c := h2
  _ ≤ d := h3
```

| Before | After |
|---|---|
| `⊢ a ≤ d` | no goals |

Write every step with `:= by sorry` first. When the chain compiles, replace one `sorry` at a time.

**R10 · `Finset.card_le_card`** changes the **goal**: a subset has at most as many elements. The lemma is
`S ⊆ T → S.card ≤ T.card`. In a `calc` step, write `Finset.card_le_card hsub` with `hsub : S ⊆ T`.
Placeholders: `{α : Type} (S T : Finset α)`.

| Before | After `apply Finset.card_le_card` |
|---|---|
| `⊢ S.card ≤ T.card` | `⊢ S ⊆ T` |

**R11 · `Multiset.toFinset_card_le m`** **closes** this goal: dropping repetitions does not add elements.
Placeholders: `{α : Type} [DecidableEq α] (m : Multiset α)`.

| Before | After |
|---|---|
| `⊢ m.toFinset.card ≤ m.card` | no goals |

**R12 · `Polynomial.card_roots' p`** **closes** this goal: a polynomial has at most `natDegree` roots, counted
with multiplicity. Placeholders: `{F : Type} [Field F] (p : Polynomial F)`.

| Before | After |
|---|---|
| `⊢ p.roots.card ≤ p.natDegree` | no goals |

**R13 · `Polynomial.natDegree_sub_le p q`** **closes** this goal: subtracting does not raise the degree above
the larger one. Placeholders: `{F : Type} [Field F] (p q : Polynomial F)`.

| Before | After |
|---|---|
| `⊢ (p - q).natDegree ≤ max p.natDegree q.natDegree` | no goals |

**R14 · `max_le`** changes the **goal list**: a maximum is at most `c` when both numbers are. With both proofs
at hand, write `max_le ha hb`. Placeholders: `(a b c : ℕ) (ha : a ≤ c) (hb : b ≤ c)`.

| Before | After `apply max_le` |
|---|---|
| `⊢ max a b ≤ c` | `⊢ a ≤ c`, `⊢ b ≤ c` |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: roots of one polynomial.** `p : Polynomial ℚ` is not 0 and has the value 0 at every point of `S`. Then `S`
is a subset of the root set, by R2, R4, R5, R6:

```lean-goal
⊢ S ⊆ p.roots.toFinset
⊢ a ∈ p.roots.toFinset
⊢ a ∈ p.roots
⊢ p.IsRoot a
⊢ Polynomial.eval a p = 0
```

**W2: a chain of sizes**, R9 with R10 and R11. Here `hS : S ⊆ m.toFinset` and `hm : m.card ≤ k`:

```lean
calc S.card
  _ ≤ m.toFinset.card := Finset.card_le_card hS
  _ ≤ m.card := Multiset.toFinset_card_le m
  _ ≤ k := hm
```

---

## Part 2 · `pit_prob`

Statement: under the same hypotheses, the probability that a uniform point `r` satisfies
`f.eval r = g.eval r` is at most `d / |F|`. For a uniform draw, a probability is a count divided by `|F|`, so
this follows from `pit_card`.

**R15 · `rw [PMF.toOuterMeasure_uniformOfFintype_apply]`** changes the **goal**: the probability of the event `A`
is (size of `A`) / (size of `α`). Placeholders: `{α : Type} [Fintype α] [Nonempty α]` (α is finite and not
empty; every finite field qualifies), `(A : Set α) [Fintype A]` (`A` is finite; Lean finds this by itself when
membership can be computed).

| Before | After |
|---|---|
| `⊢ P ((PMF.uniformOfFintype α).toOuterMeasure A)` | `⊢ P (↑(Fintype.card ↑A) / ↑(Fintype.card α))` |

**R16 · `rw [Fintype.card_subtype]`** changes the **goal**: the size of a set used as a type becomes the size of
a filtered `Finset`. Placeholders: `{α : Type} [Fintype α] (s : α → Prop) [DecidablePred s]`.

| Before | After |
|---|---|
| `⊢ P (Fintype.card ↑{a \| s a})` | `⊢ P {x \| x ∈ {a \| s a}}.card` |

**R17 · `simp only [Set.mem_setOf_eq]`** changes the **goal**: `x ∈ {a | s a}` means `s x`. `simp only [l]`
rewrites with `l` everywhere, also where `x` is a bound variable. Placeholders: as in R16.

| Before | After |
|---|---|
| `⊢ P {x \| x ∈ {a \| s a}}.card` | `⊢ P {x \| s x}.card` |

R17 is optional in the exercise: it only makes the goal read like `pit_card`, and `exact` accepts both forms.
R16 is needed: a `Fintype.card` and a `Finset.card` do not match, and `exact` reports a type mismatch.

**R18 · `gcongr`** changes the **goal**: to compare two expressions of the same shape, it is enough to compare the
parts that differ. Here both sides are "a cast number, divided by `c`", and the division and the cast both
preserve `≤`. Placeholders: `(m n : ℕ) (c : ENNReal)`.

| Before | After |
|---|---|
| `⊢ ↑m / c ≤ ↑n / c` | `⊢ m ≤ n` |

If `m ≤ n` is already a hypothesis, `gcongr` finds it and closes the goal. An earlier theorem is not a hypothesis:
you still have to name it.

### Worked combination (W3)

**W3: two fair coins agree.** The probability is at most `k / 4` when `2 ≤ k`: R15, R16, R17, R18, then
`rw [hc]` with the count `hc : {x | x.1 = x.2}.card = 2` proved by `decide`.

```lean-goal
⊢ (PMF.uniformOfFintype (Bool × Bool)).toOuterMeasure {x | x.1 = x.2} ≤ ↑k / ↑(Fintype.card (Bool × Bool))
⊢ ↑(Fintype.card ↑{x | x.1 = x.2}) / ↑(Fintype.card (Bool × Bool)) ≤ ↑k / ↑(Fintype.card (Bool × Bool))
⊢ ↑{x | x ∈ {x | x.1 = x.2}}.card / ↑(Fintype.card (Bool × Bool)) ≤ ↑k / ↑(Fintype.card (Bool × Bool))
⊢ ↑{x | x.1 = x.2}.card / ↑(Fintype.card (Bool × Bool)) ≤ ↑k / ↑(Fintype.card (Bool × Bool))
⊢ {x | x.1 = x.2}.card ≤ k
⊢ 2 ≤ k
```

---

## Traps

- `Polynomial.mem_roots` needs a proof that the polynomial is not 0, because Mathlib defines the zero polynomial
  to have no roots (`Polynomial.roots_zero`). Written without the argument, `rw [Polynomial.mem_roots]` works but
  leaves the extra goal `f - g ≠ 0` for the end.
- `Polynomial.eval_sub` needs a visible `Polynomial.eval`. Before R5 and R6 it fails with "Did not find an
  occurrence of the pattern", and shows the target `r ∈ (f - g).roots` or `(f - g).IsRoot r`.
- `hr.2` works only after R3. Before it, Lean reports "Invalid projection".
- `Polynomial.card_roots` (no prime) is about `Polynomial.degree`, a different type of degree, and gives a type
  mismatch in the chain. Use `Polynomial.card_roots'`.
- `rw [Set.mem_setOf_eq]` fails in R17, because `x` is bound by `{x | …}` and `rw` cannot rewrite there. Use
  `simp only`.
- Do not start `pit_prob` with a full `simp`. It turns the probability into a sum `∑ x, {r | …}.indicator …`,
  and `gcongr` then says "gcongr did not make progress". Start with `rw` (R15).
- The usual one-shot tactics (`simp`, `aesop`, `grind`, `exact?`, …) close neither theorem. The `BANNED:` line
  lists the Mathlib theorems that already contain the root-counting argument.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `a ≠ b` → `a - b ≠ 0` | `have hne : a - b ≠ 0 := sub_ne_zero.mpr h` | R1 |
| prove `S ⊆ T` | `intro a ha` | R2 |
| read off the condition of a filter | `rw [Finset.mem_filter] at ha`, then `ha.2` | R3 |
| `a ∈ p.roots.toFinset` → an equation | `rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]` | R4, R5, R6 |
| value of a difference `= 0` → equal values | `rw [Polynomial.eval_sub, sub_eq_zero]` | R7, R8 |
| a chain of `≤` | `calc a` with steps `_ ≤ b := h1` | R9 |
| subset → fewer elements | `Finset.card_le_card hsub` | R10 |
| set of roots ≤ multiset of roots | `Multiset.toFinset_card_le _` | R11 |
| number of roots ≤ degree | `Polynomial.card_roots' _` | R12 |
| degree of a difference | `Polynomial.natDegree_sub_le p q` | R13 |
| `max a b ≤ c` | `max_le ha hb` | R14 |
| uniform probability → count / size | `rw [PMF.toOuterMeasure_uniformOfFintype_apply]` | R15 |
| size of a set-type → size of a filter | `rw [Fintype.card_subtype]`, then `simp only [Set.mem_setOf_eq]` | R16, R17 |
| `↑m / c ≤ ↑n / c` → `m ≤ n` | `gcongr` | R18 |
| see the state | infoview | |
