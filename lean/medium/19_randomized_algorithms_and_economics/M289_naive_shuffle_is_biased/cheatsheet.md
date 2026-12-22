# M289 · The naive shuffle is biased: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's discrete distributions (`PMF`),
permutations (`Equiv.Perm`), counting with `Finset.filter` and `decide`, and the number type `ℝ≥0∞`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`. It says what changes (**goal** or
**context**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- The lemma entries show the step on a goal. In the exercise you apply most of them to a hypothesis `h1`:
  write the same tactic with `at h1` at the end, as in R3. Then `h1` changes and the goal stays.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[Fintype α]` is a
  requirement on `α` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ENNReal`, `ℝ≥0∞` | the real numbers `≥ 0` together with `∞`; the type of a PMF's probabilities |
| `PMF β` | a discrete probability distribution on `β`: weights in `ℝ≥0∞` that add up to 1 |
| `p b` with `p : PMF β` | the probability of the value `b` |
| `PMF.uniformOfFintype α` | the uniform distribution on the finite type `α` |
| `PMF.map f p`, `p.map f` | draw `a` from `p` and output `f a` |
| `Fin 3 → Fin 3` | the three draws `r 0`, `r 1`, `r 2`, each in `{0, 1, 2}` |
| `Equiv.Perm (Fin 3)` | the permutations of `{0, 1, 2}`; `1` is the identity, `σ * τ` applies `τ` first |
| `Equiv.swap i j` | the permutation that exchanges `i` and `j` (the identity if `i = j`) |
| `∑' (a : α), f a` | an infinite sum (`tsum`), here over a finite type |
| `∑ a with s a, f a` | the finite sum over those `a` that satisfy `s a` |
| `{a \| s a}.card` | how many `a` satisfy `s a`; you type it as `(Finset.univ.filter fun a => s a).card` |
| `n • x` | `x` added to itself `n` times (`n : ℕ`) |
| `↑n` | the natural number `n` cast into `ℝ≥0∞` (or into `ℝ`) |
| `x.toReal` | the element `x` of `ℝ≥0∞` as a real number (`∞` becomes `0`) |

---

## Part 1 · `naive_biased`

Statement: `naiveShuffle ≠ PMF.uniformOfFintype (Equiv.Perm (Fin 3))`. The output distribution of the naive
shuffle is not the uniform distribution. Two distributions are different when they give some permutation
different probabilities, so compute both probabilities at one permutation.

The theorem ends in `:=`, so a tactic proof starts with `by`: replace `sorry` with `by`, and write the tactics
indented below it.

### From "not equal" to one equation

**R1 · `intro h`** changes the **goal and the context**. `a ≠ b` means `a = b → False`, so `intro` works on it.
Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `⊢ a ≠ b` | `h : a = b ⊢ False` |

**R2 · `have h1 := DFunLike.congr_fun h b`** changes the **context**: equal distributions give `b` equal
probabilities. A `PMF` is a structure that Lean uses as a function; `DFunLike` is the type class for that.
Placeholders: `{β : Type} (p q : PMF β) (b : β) (h : p = q)`, any goal `G`.

| Before | After |
|---|---|
| `h : p = q ⊢ G` | `h : p = q, h1 : p b = q b ⊢ G` |

### A probability as a finite sum

**R3 · `rw [d] at h`** changes the **context**: in the hypothesis `h`, a defined name is replaced by its body.
Placeholders: `coin`, defined by `def coin : PMF Bool := PMF.uniformOfFintype Bool`; `(P : PMF Bool → Prop)`.

| Before | After |
|---|---|
| `h : P coin ⊢ G` | `h : P (PMF.uniformOfFintype Bool) ⊢ G` |

**R4 · `rw [PMF.map_apply]`** changes the **goal**. The lemma is
`(p.map f) b = ∑' a, if b = f a then p a else 0`: add up the probabilities of all inputs that `f` sends to `b`.
Placeholders: `{α β : Type} (f : α → β) (p : PMF α) (b : β)`.

| Before | After |
|---|---|
| `⊢ P ((PMF.map f p) b)` | `⊢ P (∑' (a : α), if b = f a then p a else 0)` |

**R5 · `rw [tsum_fintype]`** changes the **goal**: over a finite type, the infinite sum `∑'` is the finite sum
`∑`. Placeholders: `{α : Type} [Fintype α]` (α is finite; `Fin n`, `Bool` and functions between them qualify),
`(f : α → ENNReal)`.

| Before | After |
|---|---|
| `⊢ P (∑' (a : α), f a)` | `⊢ P (∑ b, f b)` |

**R6 · `simp only [PMF.uniformOfFintype_apply]`** changes the **goal**. The lemma is
`PMF.uniformOfFintype α a = (↑(Fintype.card α))⁻¹`, where `Fintype.card α` is the number of elements of `α`.
`simp only [l]` rewrites with `l` everywhere, also under `∑ a`, where `rw` cannot. Placeholders:
`{α : Type} [Fintype α] [Nonempty α]` (α is finite and not empty), `(s : α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (∑ a, if s a then (PMF.uniformOfFintype α) a else 0)` | `⊢ P (∑ x, if s x then (↑(Fintype.card α))⁻¹ else 0)` |

### A sum with `if` as a count

**R7 · `rw [← Finset.sum_filter]`** changes the **goal**. The lemma is
`∑ a with s a, f a = ∑ a, if s a then f a else 0`, and `←` uses it right to left. Placeholders:
`{α : Type} [Fintype α] (s : α → Prop) [DecidablePred s]` (`s a` can be computed; equations in `Fin n` qualify),
`(f : α → ENNReal)`.

| Before | After |
|---|---|
| `⊢ P (∑ a, if s a then f a else 0)` | `⊢ P (∑ a with s a, f a)` |

**R8 · `rw [Finset.sum_const]`** changes the **goal**: a sum of equal terms is the number of terms times the
term. Placeholders: `{α : Type} (S : Finset α) (c : ENNReal)`. `Finset α` is the type of finite sets.

| Before | After |
|---|---|
| `⊢ P (∑ _a ∈ S, c)` | `⊢ P (S.card • c)` |

**R9 · `have hc : (Finset.univ.filter fun r => …).card = n := by decide`** changes the **context**: `decide`
goes through every element of the finite type and checks the count. The infoview prints the filtered set as
`{r | …}`. In the example, `r : Fin 2 → Fin 2` runs over 4 functions and the condition is `r 0 = r 1`.

To find `n`, let Lean compute it first: put `#eval (Finset.univ.filter fun r => …).card` on a line of its own
above the theorem, outside the `BEGIN SPEC`/`END SPEC` regions, read the number, and delete the line. For the
example, `#eval (Finset.univ.filter fun r : Fin 2 → Fin 2 => r 0 = r 1).card` prints `2`. With a wrong `n`,
`decide` only reports that the equation is false; it does not give the right number.

| Before | After | After `rw [hc]` |
|---|---|---|
| `⊢ P {r \| r 0 = r 1}.card` | `hc : {r \| r 0 = r 1}.card = 2 ⊢ P {r \| r 0 = r 1}.card` | `⊢ P 2` |

### Sizes of finite types

Only R11 is required in the exercise. `norm_num` (R14) already knows the size of `Fin 3` and of
`Fin 3 → Fin 3`, so R10 and R12 only make `h1` easier to read.

**R10 · `rw [Fintype.card_fun]`** changes the **goal**: the number of functions from `α` to `β` is
(size of `β`) to the power (size of `α`). Placeholders: `{α β : Type} [Fintype α] [DecidableEq α] [Fintype β]`
(`DecidableEq`: equality can be computed; `Fin n` and `Bool` qualify).

| Before | After |
|---|---|
| `⊢ P (Fintype.card (α → β))` | `⊢ P (Fintype.card β ^ Fintype.card α)` |

**R11 · `rw [Fintype.card_perm]`** changes the **goal**: a type with `n` elements has `n!` permutations, and
Lean writes `n!` as `n.factorial` or `Nat.factorial n`. Placeholders: `{α : Type} [Fintype α] [DecidableEq α]`.

| Before | After |
|---|---|
| `⊢ P (Fintype.card (Equiv.Perm α))` | `⊢ P (Fintype.card α).factorial` |

**R12 · `rw [Fintype.card_fin]`** changes the **goal**: `Fin n` has `n` elements. One `rw` replaces every
`Fintype.card (Fin n)` with the same `n`. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Fintype.card (Fin n))` | `⊢ P n` |

### From `ℝ≥0∞` to `ℝ`

**R13 · `have h2 := congrArg ENNReal.toReal h1`** changes the **context**: apply `toReal` to both sides of an
equation. Placeholders: `(x y : ENNReal) (h1 : x = y)`, any goal `G`.

| Before | After |
|---|---|
| `h1 : x = y ⊢ G` | `h1 : x = y, h2 : x.toReal = y.toReal ⊢ G` |

**R14 · `norm_num at h2`** **closes the goal** when `h2` is a false equation between numbers: it computes
both sides, turns `h2` into `False`, and any goal follows from that. In the example `h2` says 3/8 = 1/2.

| Before | After |
|---|---|
| `h2 : 3 * 8⁻¹ = 2⁻¹ ⊢ G` | no goals |

`norm_num` also moves `toReal` inwards by itself, after rewriting `k • x` as `↑k * x`, so you need not name any
`toReal` lemma. For `(k n : ℕ)`:

| Before | After `norm_num` |
|---|---|
| `⊢ P (k • (↑n)⁻¹).toReal` | `⊢ P (↑k * (↑n)⁻¹)` |

By hand, three `rw`s bring `toReal` to the same place and keep the `•`:

| Before | After `rw [ENNReal.toReal_nsmul]` | After `rw [ENNReal.toReal_inv]` | After `rw [ENNReal.toReal_natCast]` |
|---|---|---|---|
| `⊢ P (k • (↑n)⁻¹).toReal` | `⊢ P (k • (↑n)⁻¹.toReal)` | `⊢ P (k • (↑n).toReal⁻¹)` | `⊢ P (k • (↑n)⁻¹)` |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1: a probability as a count.** Flip two fair coins and output "both are `true`". The probability of `true`
goes through R4, R5, R6, R7, R8, and then `rw` with a count (R9):

```lean-goal
⊢ P ((PMF.map (fun x => x.1 && x.2) (PMF.uniformOfFintype (Bool × Bool))) true)
⊢ P (∑' (a : Bool × Bool), if true = (a.1 && a.2) then (PMF.uniformOfFintype (Bool × Bool)) a else 0)
⊢ P (∑ b, if true = (b.1 && b.2) then (PMF.uniformOfFintype (Bool × Bool)) b else 0)
⊢ P (∑ x, if true = (x.1 && x.2) then (↑(Fintype.card (Bool × Bool)))⁻¹ else 0)
⊢ P (∑ a with true = (a.1 && a.2), (↑(Fintype.card (Bool × Bool)))⁻¹)
⊢ P ({a | true = (a.1 && a.2)}.card • (↑(Fintype.card (Bool × Bool)))⁻¹)
⊢ P (1 • (↑(Fintype.card (Bool × Bool)))⁻¹)
```

**W2: refuting an equation in `ℝ≥0∞`** with R13, then R14. The equation says 3/16 = 1/2.

| Before | After R13 | After R14 |
|---|---|---|
| `h1 : 3 • (↑(2 ^ 4))⁻¹ = (↑(Nat.factorial 2))⁻¹ ⊢ False` | `h2 : (3 • (↑(2 ^ 4))⁻¹).toReal = (↑(Nat.factorial 2))⁻¹.toReal ⊢ False` | no goals |

**W3: the same without R13.** `norm_num at h1` simplifies the equation in `ℝ≥0∞`, then stops:

| Before | After `norm_num at h1` |
|---|---|
| `h1 : 3 • (↑(2 ^ 4))⁻¹ = (↑(Nat.factorial 2))⁻¹ ⊢ False` | `h1 : 3 * 16⁻¹ = 2⁻¹ ⊢ False` |

---

## Traps

- `PMF.map_apply` writes the condition as `b = f a`, with the output `b` on the **left**. State the count (R9)
  the same way round. With `f a = b` the count is still true, but `rw [hc] at h1` does not find it.
- `rw [PMF.uniformOfFintype_apply]` rewrites the probability outside the sum only: a second `rw` fails, because
  the other one is under `∑ b`. Use `simp only` (R6).
- `norm_num` refutes this kind of numeric equation in `ℝ`, but gets stuck in `ℝ≥0∞` (W3). Go through
  `toReal` (R13).
- `norm_num` does not know the number of permutations. Without R11 it leaves
  `(↑(Fintype.card (Equiv.Perm (Fin 3))))⁻¹` in `h2` as it is, and the goal stays `False`.
- `*` on permutations is composition: `σ * τ` applies `τ` first. That is why the swap for position 0 is the
  rightmost factor.
- Any of the 6 permutations works in R2, but the counts differ from one to another. None of them can be fair:
  a probability of 1/6 would need `count * 6 = 27`, and 6 does not divide 27.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `a ≠ b` | `intro h` | R1 |
| equal distributions → equal probabilities at `b` | `have h1 := DFunLike.congr_fun h b` | R2 |
| unfold a definition in a hypothesis | `rw [d] at h1` | R3 |
| probability under `map` → finite sum | `rw [PMF.map_apply, tsum_fintype] at h1` | R4, R5 |
| uniform probability → `(↑card)⁻¹` | `simp only [PMF.uniformOfFintype_apply] at h1` | R6 |
| sum with `if` → count `•` constant | `rw [← Finset.sum_filter, Finset.sum_const] at h1` | R7, R8 |
| find the count `n` | `#eval (Finset.univ.filter fun r => …).card` above the theorem, then delete it | R9 |
| count by brute force | `have hc : (Finset.univ.filter fun r => …).card = n := by decide` | R9 |
| size of `α → β` / `Equiv.Perm α` / `Fin n` | `rw [Fintype.card_fun]` / `rw [Fintype.card_perm]` / `rw [Fintype.card_fin]` | R10, R11, R12 |
| equation in `ℝ≥0∞` → equation in `ℝ` | `have h2 := congrArg ENNReal.toReal h1` | R13 |
| false numeric hypothesis | `norm_num at h2` | R14 |
| see the state | infoview | |
