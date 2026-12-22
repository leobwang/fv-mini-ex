# H170 · Fisher–Yates produces a uniform permutation: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M289 (the naive shuffle is biased) is a good warm-up: it
uses R10–R12 on 3 cards. **New here:** Mathlib's discrete distributions (`PMF`) with two draws in a row
(`bind`), permutations of `Fin (n + 1)` built from smaller ones (`decomposeFin`), sums over finite types, and
inverses in `ℝ≥0∞`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before and
after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[Fintype α]` is a
  requirement on `α` (a *type class*). `[Fintype α]` means that α is finite, and `[Nonempty α]` that it has at
  least one element; `Fin (n + 1)`, `Bool` and `Equiv.Perm (Fin n)` meet both. `[DecidableEq α]` means that
  equality can be computed; `Fin n` meets it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ENNReal`, `ℝ≥0∞` | the real numbers `≥ 0` together with `∞`, which Lean writes `⊤`; the type of a PMF's probabilities |
| `PMF β` | a discrete probability distribution on `β`: weights in `ℝ≥0∞` that add up to 1 |
| `p b` with `p : PMF β` | the probability of the value `b` |
| `PMF.uniformOfFintype α` | the uniform distribution on the finite type `α` |
| `PMF.pure a` | always output `a` |
| `PMF.map f p`, `p.map f` | draw `a` from `p` and output `f a` |
| `p.bind k` | draw `a` from `p`, then draw the output from the distribution `k a` |
| `Equiv.Perm (Fin n)` | the permutations of `{0, …, n - 1}`; `1` is the identity, `σ * τ` applies `τ` first |
| `α ≃ β` | the bijections from `α` to `β`; `e.symm` is the inverse of `e`, and `⇑e` is `e` used as a function |
| `Equiv.swap a b` | the permutation that exchanges `a` and `b` (the identity if `a = b`) |
| `j.succ` with `j : Fin n` | the position `j + 1` in `Fin (n + 1)` |
| `Equiv.Perm.decomposeFin.symm (p, σ)` | the permutation of `Fin (n + 1)` built from `p : Fin (n + 1)` and `σ : Equiv.Perm (Fin n)` |
| `∑' (a : α), f a`, `∑ a, f a` | an infinite sum (`tsum`) and a finite sum over all of `α` |
| `(↑(Fintype.card α))⁻¹` | 1 over the number of elements of `α`; `↑` casts a natural number into `ℝ≥0∞` |
| `n.factorial`, `Nat.factorial n` | `n!` |

---

## Part 1 · `swap_lift_eq` (milestone 1)

Statement: `Equiv.swap 0 p * lift σ = Equiv.Perm.decomposeFin.symm (p, σ)`. One round of the shuffle, with
draws `σ` and `p`, produces exactly the permutation that Mathlib's bijection `decomposeFin.symm` builds from
the pair `(p, σ)`. Compare the two permutations position by position.

**R1 · `refine Equiv.ext fun x => ?_`** changes the **goal and the context**: two bijections are equal when they
agree at every `x`. Placeholders: `{α : Type} (σ τ : Equiv.Perm α)`.

| Before | After |
|---|---|
| `⊢ σ = τ` | `x : α ⊢ σ x = τ x` |

**R2 · `rw [Equiv.Perm.mul_apply]`** changes the **goal**: a product applied to `x` applies the right factor
first. Placeholders: `{α : Type} (σ τ : Equiv.Perm α) (x : α)`.

| Before | After |
|---|---|
| `⊢ P ((σ * τ) x)` | `⊢ P (σ (τ x))` |

**R3 · `rw [d]`** changes the **goal**: a defined name with its arguments is replaced by its body. Placeholders:
`twice`, defined by `def twice (τ : Equiv.Perm α) : Equiv.Perm α := τ * τ`.

| Before | After |
|---|---|
| `⊢ P (twice τ)` | `⊢ P (τ * τ)` |

**R4 · `cases i using Fin.cases with | zero => ?_ | succ j => ?_`** changes the **goal list and the context**: a
position in `Fin (n + 1)` is `0` or `j.succ`. Prove each `?_` with its own `·` block. Placeholders:
`(P : Fin (n + 1) → Prop) (i : Fin (n + 1))`.

| Before | After |
|---|---|
| `i : Fin (n + 1) ⊢ P i` | `⊢ P 0` and `j : Fin n ⊢ P j.succ` |

**R5 · `rw [Equiv.Perm.decomposeFin_symm_apply_zero]`** changes the **goal**: the permutation built from
`(p, σ)` sends `0` to `p`. One `rw` handles one choice of `p` and `σ`; list the lemma twice to evaluate two
different ones. Placeholders: `(p : Fin (n + 1)) (σ : Equiv.Perm (Fin n))`.

| Before | After |
|---|---|
| `⊢ P ((Equiv.Perm.decomposeFin.symm (p, σ)) 0)` | `⊢ P p` |

**R6 · `rw [Equiv.Perm.decomposeFin_symm_apply_succ]`** changes the **goal**: the same permutation sends `j + 1`
to `σ j + 1`, followed by the swap of `0` and `p`. Placeholders: as in R5, and `(j : Fin n)`.

| Before | After |
|---|---|
| `⊢ P ((Equiv.Perm.decomposeFin.symm (p, σ)) j.succ)` | `⊢ P ((Equiv.swap 0 p) (σ j).succ)` |

**R7 · `rw [Equiv.swap_apply_left]`** changes the **goal**: `swap a b` sends `a` to `b`. Placeholders:
`{α : Type} [DecidableEq α] (a b : α)`.

| Before | After |
|---|---|
| `⊢ P ((Equiv.swap a b) a)` | `⊢ P b` |

**R8 · `rw [Equiv.swap_self, Equiv.refl_apply]`** changes the **goal**: swapping `a` with itself does nothing.
`Equiv.refl α` is the identity. Placeholders: `{α : Type} [DecidableEq α] (a x : α)`.

| Before | After `rw [Equiv.swap_self]` | After `rw [Equiv.refl_apply]` |
|---|---|---|
| `⊢ P ((Equiv.swap a a) x)` | `⊢ P ((Equiv.refl α) x)` | `⊢ P x` |

**W1: a permutation computed position by position.** The pair `(0, 1)` builds the identity. R1, then
`rw [Equiv.Perm.one_apply]` (the identity sends `x` to `x`), then R4 gives two goals:

```lean-goal
⊢ (Equiv.Perm.decomposeFin.symm (0, 1)) 0 = 0
⊢ (Equiv.Perm.decomposeFin.symm (0, 1)) j.succ = j.succ
```

R5 closes the first; R6, R8 and `Equiv.Perm.one_apply` close the second.

---

## Part 2 · `map_equiv_uniform` (milestone 2)

Statement: for a bijection `e : α ≃ β` between finite nonempty types, drawing `a` uniformly from `α` and
outputting `e a` is a uniform draw from `β`. At a value `b`, the probability is a sum over `α` in which only the
preimage of `b` contributes.

### A probability as a finite sum

**R9 · `ext b`** changes the **goal and the context**: two distributions are equal when they give every `b` the
same probability. Placeholders: `{β : Type} (p q : PMF β)`.

| Before | After |
|---|---|
| `⊢ p = q` | `b : β ⊢ p b = q b` |

**R10 · `rw [PMF.map_apply]`** changes the **goal**. The lemma is
`(p.map f) b = ∑' a, if b = f a then p a else 0`: add up the probabilities of all inputs that `f` sends to `b`.
Placeholders: `{α β : Type} (f : α → β) (p : PMF α) (b : β)`.

| Before | After |
|---|---|
| `⊢ P ((PMF.map f p) b)` | `⊢ P (∑' (a : α), if b = f a then p a else 0)` |

**R11 · `rw [tsum_fintype]`** changes the **goal**: over a finite type, the infinite sum `∑'` is the finite sum
`∑`. Placeholders: `{α : Type} [Fintype α] (f : α → ENNReal)`.

| Before | After |
|---|---|
| `⊢ P (∑' (a : α), f a)` | `⊢ P (∑ b, f b)` |

**R12 · `simp only [PMF.uniformOfFintype_apply]`** changes the **goal**. The lemma is
`PMF.uniformOfFintype α a = (↑(Fintype.card α))⁻¹`. `simp only [l]` rewrites with `l` everywhere, also under
`∑ a`, where `rw` cannot. Placeholders: `{α : Type} [Fintype α] [Nonempty α] (s : α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (∑ a, if s a then (PMF.uniformOfFintype α) a else 0)` | `⊢ P (∑ x, if s x then (↑(Fintype.card α))⁻¹ else 0)` |

### A sum with one nonzero term

**R13 · `rw [Fintype.sum_eq_single x]`** changes the **goal list**. The lemma is
`(∀ a, a ≠ x → f a = 0) → ∑ a, f a = f x`. You choose `x`; the sum becomes its term at `x`, and "every other
term is 0" is a second goal. Placeholders: `{α : Type} [Fintype α] (f : α → ENNReal) (x : α)`.

| Before | After |
|---|---|
| `⊢ P (∑ a, f a)` | `⊢ P (f x)` and `⊢ ∀ (x_1 : α), x_1 ≠ x → f x_1 = 0` |

**R14 · `rw [if_pos hc]`, `rw [if_neg]`** change the **goal**: an `if` becomes its first branch when the
condition holds, its second when it fails. For a condition that is true by computation, such as `b = b`, write
`if_pos rfl`. `if_neg` without an argument adds the side goal `¬c`, which means `c → False`, so
`intro` works on it. Placeholders: `{α : Type} (c : Prop) (x y : α)`.

| Step | Before | After |
|---|---|---|
| `rw [if_pos hc]` | `hc : c ⊢ P (if c then x else y)` | `⊢ P x` |
| `rw [if_neg]` | `⊢ P (if c then x else y)` | `⊢ P y` and `⊢ ¬c` |

**R15 · `apply ha`** with `ha : a ≠ x` changes the **goal**: `a ≠ x` means `a = x → False`, so to prove `False`
it is enough to prove `a = x`. Placeholders: `{α : Type} (a x : α)`.

| Before | After |
|---|---|
| `ha : a ≠ x ⊢ False` | `ha : a ≠ x ⊢ a = x` |

**R16 · `rw [e.apply_symm_apply]`, `rw [e.symm_apply_apply]`** change the **goal**: a bijection and its inverse
cancel. The name lists the functions from the outside in. Placeholders:
`{α β : Type} (e : α ≃ β) (a : α) (b : β)`.

| Step | Before | After |
|---|---|---|
| `rw [e.apply_symm_apply]` | `⊢ P (e (e.symm b))` | `⊢ P b` |
| `rw [e.symm_apply_apply]` | `⊢ P (e.symm (e a))` | `⊢ P a` |

**R17 · `rw [Fintype.card_congr e]`** changes the **goal**: a bijection `e : α ≃ β` shows that the two types have
the same size. Placeholders: `{α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)`.

| Before | After |
|---|---|
| `⊢ P (Fintype.card α)` | `⊢ P (Fintype.card β)` |

**W2: showing that a term is 0.** On `Bool`, `b = !a` has the single solution `a = !b`. With `ha : a ≠ !b`,
apply R14, `intro hb`, R15, then rewrite with `hb`:

```lean-goal
⊢ (if b = !a then r else 0) = 0
⊢ ¬b = !a
⊢ False
⊢ a = !b
⊢ a = !!a
```

---

## Part 3 · `bind_uniform_pair` (milestone 3)

Statement: draw `a` uniformly from `A`, then `b` uniformly from `B`, and output `f (b, a)`. This has the same
distribution as drawing the pair `(b, a)` uniformly from `B × A` and applying `f`. Both probabilities of a value
`c` are double sums, and their terms are `1/|A| * 1/|B|` and `1/(|B| * |A|)`. R9–R12 apply here too.

### Two draws in a row

**R18 · `rw [PMF.bind_apply]`** changes the **goal**: the probability of `b` after two draws is the sum, over the
first draw `a`, of (probability of `a`) times (probability of `b` given `a`). Placeholders:
`{α β : Type} (p : PMF α) (k : α → PMF β) (b : β)`.

| Before | After |
|---|---|
| `⊢ P ((p.bind k) b)` | `⊢ P (∑' (a : α), p a * (k a) b)` |

**R19 · `rw [Fintype.sum_prod_type_right]`** changes the **goal**: a sum over pairs becomes two nested sums, with
the **second** component outside. `Fintype.sum_prod_type` puts the first component outside. Placeholders:
`{α β : Type} [Fintype α] [Fintype β] (f : α × β → ENNReal)`.

| Before | After |
|---|---|
| `⊢ P (∑ z, f z)` | `⊢ P (∑ y, ∑ x, f (x, y))` |

**R20 · `refine Finset.sum_congr rfl fun a _ => ?_`** changes the **goal and the context**: two sums over the
same type are equal when their terms are. `rfl` says that the index sets agree, and `_` ignores the fact
`a ∈ Finset.univ`. Placeholders: `{α : Type} [Fintype α] (f g : α → ENNReal)`.

| Before | After |
|---|---|
| `⊢ ∑ a, f a = ∑ a, g a` | `a : α ⊢ f a = g a` |

**R21 · `rw [Finset.mul_sum]`** changes the **goal**: a factor in front of a sum moves inside. Placeholders:
`{α : Type} [Fintype α] (r : ENNReal) (f : α → ENNReal)`.

| Before | After |
|---|---|
| `⊢ P (r * ∑ a, f a)` | `⊢ P (∑ i, r * f i)` |

**R22 · `rw [mul_ite, mul_zero]`** changes the **goal**: a factor in front of an `if` moves into both branches,
and `r * 0` becomes `0`. Placeholders: `(c : Prop) (r x : ENNReal)`.

| Before | After `rw [mul_ite]` | After `rw [mul_zero]` |
|---|---|---|
| `⊢ P (r * if c then x else 0)` | `⊢ P (if c then r * x else r * 0)` | `⊢ P (if c then r * x else 0)` |

### Sizes and inverses in `ℝ≥0∞`

**R23 · `rw [Fintype.card_prod, Nat.cast_mul]`** changes the **goal**: the number of pairs is the product of the
two sizes, and the cast into `ℝ≥0∞` goes to each factor. Placeholders:
`{α β : Type} [Fintype α] [Fintype β]`.

| Before | After `rw [Fintype.card_prod]` | After `rw [Nat.cast_mul]` |
|---|---|---|
| `⊢ P ↑(Fintype.card (α × β))` | `⊢ P ↑(Fintype.card α * Fintype.card β)` | `⊢ P (↑(Fintype.card α) * ↑(Fintype.card β))` |

**R24 · `rw [ENNReal.mul_inv h₁ h₂]`** changes the **goal**. The lemma is
`x ≠ 0 ∨ y ≠ ⊤ → x ≠ ⊤ ∨ y ≠ 0 → (x * y)⁻¹ = x⁻¹ * y⁻¹`; its two hypotheses exclude `0 * ∞`. For natural
numbers cast into `ℝ≥0∞`, `ENNReal.natCast_ne_top _` proves "not `⊤`", and `Or.inl`/`Or.inr` choose the side of
the `∨`:
`rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]`.
Placeholders: `(m k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (↑m * ↑k)⁻¹` | `⊢ P ((↑m)⁻¹ * (↑k)⁻¹)` |

**R25 · `rw [mul_comm]`** changes the **goal**: it swaps the factors of the first product it finds. After every
`rw`, Lean tries `rfl`, so the step closes a goal whose two sides have become the same. Placeholders:
`(x y : ENNReal)`.

| Before | After |
|---|---|
| `⊢ P (x * y)` | `⊢ P (y * x)` |

**W3: a probability after two draws, as a double sum.** Two fair coins `a`, `b`, output `a && b`; `F a` stands
for the inner sum. R18, R11, R20, R10, R11, R21, then `rw [PMF.uniformOfFintype_apply a]` for the factor of `a`:

```lean-goal
⊢ ((PMF.uniformOfFintype Bool).bind fun a => PMF.map (fun b => a && b) (PMF.uniformOfFintype Bool)) c = ∑ a, F a
⊢ ∑' (a : Bool), (PMF.uniformOfFintype Bool) a * (PMF.map (fun b => a && b) (PMF.uniformOfFintype Bool)) c = ∑ a, F a
⊢ ∑ b, (PMF.uniformOfFintype Bool) b * (PMF.map (fun b_1 => b && b_1) (PMF.uniformOfFintype Bool)) c = ∑ a, F a
⊢ (PMF.uniformOfFintype Bool) a * (PMF.map (fun b => a && b) (PMF.uniformOfFintype Bool)) c = F a
⊢ ((PMF.uniformOfFintype Bool) a * ∑' (a_1 : Bool), if c = (a && a_1) then (PMF.uniformOfFintype Bool) a_1 else 0) = F a
⊢ ((PMF.uniformOfFintype Bool) a * ∑ b, if c = (a && b) then (PMF.uniformOfFintype Bool) b else 0) = F a
⊢ (∑ i, (PMF.uniformOfFintype Bool) a * if c = (a && i) then (PMF.uniformOfFintype Bool) i else 0) = F a
⊢ (∑ i, (↑(Fintype.card Bool))⁻¹ * if c = (a && i) then (PMF.uniformOfFintype Bool) i else 0) = F a
```

**W4: one over the number of pairs.** R23, R24, R25 on `Bool × Fin 3`; the last step closes the goal:

```lean-goal
⊢ (↑(Fintype.card (Bool × Fin 3)))⁻¹ = (↑(Fintype.card (Fin 3)))⁻¹ * (↑(Fintype.card Bool))⁻¹
⊢ (↑(Fintype.card Bool * Fintype.card (Fin 3)))⁻¹ = (↑(Fintype.card (Fin 3)))⁻¹ * (↑(Fintype.card Bool))⁻¹
⊢ (↑(Fintype.card Bool) * ↑(Fintype.card (Fin 3)))⁻¹ = (↑(Fintype.card (Fin 3)))⁻¹ * (↑(Fintype.card Bool))⁻¹
⊢ (↑(Fintype.card Bool))⁻¹ * (↑(Fintype.card (Fin 3)))⁻¹ = (↑(Fintype.card (Fin 3)))⁻¹ * (↑(Fintype.card Bool))⁻¹
```

---

## Part 4 · `fy_succ` (milestone 4)

Statement: if `fy n` is uniform (`ih`), then `fy (n + 1)` is the distribution of `decomposeFin.symm` applied to a
uniformly drawn pair `(p, σ)`. Unfold one round, use `ih`, and combine milestones 1 and 3.

**R26 · `rw [d]`** for a recursive definition `d` changes the **goal**: `d (n + 1)` becomes the right side of the
matching equation. The argument must have the form `0` or `n + 1`. Placeholders: `idle : ℕ → PMF Bool`, defined
by `idle 0 = PMF.pure true` and `idle (n + 1) = (idle n).bind fun b => PMF.pure (b && b)`.

| Before | After |
|---|---|
| `⊢ P (idle (n + 1))` | `⊢ P ((idle n).bind fun b => PMF.pure (b && b))` |

**R27 · `simp only [h]`** changes the **goal**: it rewrites with `h` everywhere, also under `fun x => …`, where
the variable `x` is bound and `rw [h]` finds nothing. Placeholders:
`{α β : Type} (f g : α → β) (p : PMF α)`, `hfg : ∀ x, f x = g x`; the step is `simp only [hfg]`.

| Before | After |
|---|---|
| `⊢ P (PMF.map (fun x => f x) p)` | `⊢ P (PMF.map (fun x => g x) p)` |

**R28 · `exact l _`** **closes** the goal when it is the statement of `l` for some argument. Lean finds `_` by
comparing the statement with the goal. In the example, `l` speaks about every `f : Bool → Bool`, and Lean finds
`f = fun b => b && b`:

| Before | After |
|---|---|
| `⊢ PMF.map (fun b => b && b) (PMF.pure true) = PMF.pure (true && true)` | no goals |

**W5: the step of an induction over a recursive distribution.** With `ih : idle n = PMF.pure true`: R26,
`rw [ih]`, R27 with `Bool.and_self : (b && b) = b`, then R28 with `PMF.bind_pure`. That lemma says
`(p.bind fun b => PMF.pure b) = p` for every `p : PMF α`: drawing `b` and returning it unchanged is just drawing
`b`. It closes the last state below, with `p = PMF.pure true`:

```lean-goal
⊢ idle (n + 1) = PMF.pure true
⊢ ((idle n).bind fun b => PMF.pure (b && b)) = PMF.pure true
⊢ ((PMF.pure true).bind fun b => PMF.pure (b && b)) = PMF.pure true
⊢ ((PMF.pure true).bind fun b => PMF.pure b) = PMF.pure true
```

---

## Part 5 · `fy_uniform`

Statement: `fy n = PMF.uniformOfFintype (Equiv.Perm (Fin n))`. The output distribution of the shuffle is the
uniform distribution, for every number of cards. The proof is an induction on `n`; milestones 4 and 2 do the step.

The theorem ends in `:=`, so a tactic proof starts with `by`: replace `sorry` with `by`, and write the tactics
indented below it. (The milestones already end in `:= by`: there, replace `sorry` with the tactics.)

**R29 · `induction n with | zero => ?_ | succ n ih => ?_`** changes the **goal list and the context**: one goal
per case, and the `succ` goal gets the induction hypothesis `ih`. Prove each `?_` with its own `·` block.
Placeholders: `(P : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `n : ℕ ⊢ P n` | `⊢ P 0` and `n : ℕ, ih : P n ⊢ P (n + 1)` |

**R30 · `rw [Subsingleton.elim x y]`** changes the **goal**: in a type with at most one element, any two elements
are equal. Placeholders: `{α : Type} [Subsingleton α] (x y : α)`; `Equiv.Perm (Fin 0)` qualifies.

| Before | After |
|---|---|
| `⊢ P x` | `⊢ P y` |

**R31 · `rw [PMF.pure_apply]`** changes the **goal**: `PMF.pure a` gives `a` probability 1 and everything else 0.
Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `⊢ P ((PMF.pure a) b)` | `⊢ P (if b = a then 1 else 0)` |

**R32 · `rw [Fintype.card_perm, Fintype.card_fin]`** changes the **goal**: `Fin n` has `n!` permutations.
Optional in the exercise, since `simp` (R33) knows the number of permutations of `Fin 0`. Placeholders: `(n : ℕ)`.

| Before | After `rw [Fintype.card_perm]` | After `rw [Fintype.card_fin]` |
|---|---|---|
| `⊢ P (Fintype.card (Equiv.Perm (Fin n)))` | `⊢ P (Fintype.card (Fin n)).factorial` | `⊢ P n.factorial` |

**R33 · `simp`** **closes** a numeric goal of this kind; it computes small factorials.

| Before | After |
|---|---|
| `⊢ (↑(Nat.factorial 1))⁻¹ = 1` | no goals |

---

## Traps

- `rw [swap_lift_eq]` in milestone 4 fails with "Did not find an occurrence of the pattern
  `Equiv.swap 0 ?p * lift ?σ`", although you can see it: `p` and `σ` are bound by `fun`. Use `simp only` (R27).
- `rw [fy]` works on `fy 0` and `fy (n + 1)`, not on `fy n`: "Failed to rewrite using equation theorems for
  `fy`". Do the induction first (R29).
- `mul_inv` does not apply in `ℝ≥0∞`: "Did not find an occurrence of the pattern `(?a * ?b)⁻¹`". Use
  `ENNReal.mul_inv` (R24). Without its two arguments it still rewrites, but adds the two hypotheses as goals.
- One `rw [tsum_fintype]` turns one `∑'` into `∑`. In milestone 3 both sides have one, so write it twice;
  otherwise `Fintype.sum_prod_type_right` reports "Did not find an occurrence of the pattern `∑ x, ?f x`".
- In milestone 3 the first draw `a` is the **second** component of the pair `(b, a)`. With
  `Fintype.sum_prod_type` instead of `Fintype.sum_prod_type_right` the outer sums run over different types, and
  R20 fails with "typeclass instance problem is stuck".
- In the second goal of R13, `intro` the element and its `≠` before `rw [if_neg]`. Without it, `rw` fails with
  "Did not find an occurrence of the pattern `if ?m then ?t else ?e`", although you can see the `if`: its
  condition `b = e x` depends on `x`, which is bound by `∀`.
- `PMF.map_apply` writes the condition as `b = e a`, with the output on the **left**. So the fact you get from
  `intro` is `hb : b = e a`, and `rw [hb]` replaces `b`.
- `ext i` on an equation of permutations of `Fin (n + 1)` goes one step further than R1: it compares the positions
  as natural numbers, and the goal shows `↑(…) = ↑(…)`. R2–R8 still apply inside the casts.
- `rfl` does not prove the case `n = 0`: "The left-hand side `fy 0` is not definitionally equal to
  the right-hand side …". Go through the probabilities (R9, R30, R31).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| equal permutations → equal at each position | `refine Equiv.ext fun i => ?_` | R1 |
| product of permutations applied to `i` | `rw [Equiv.Perm.mul_apply]` | R2 |
| unfold a definition | `rw [lift]` | R3 |
| position `0` or `j + 1` | `cases i using Fin.cases with \| zero => ?_ \| succ j => ?_` | R4 |
| evaluate `decomposeFin.symm (p, σ)` | `rw [Equiv.Perm.decomposeFin_symm_apply_zero]` / `rw [Equiv.Perm.decomposeFin_symm_apply_succ]` | R5, R6 |
| evaluate a swap | `rw [Equiv.swap_apply_left]` / `rw [Equiv.swap_self, Equiv.refl_apply]` | R7, R8 |
| equal distributions → equal probabilities | `ext b` | R9 |
| probability under `map` / `bind` → finite sum | `rw [PMF.map_apply, tsum_fintype]` / `rw [PMF.bind_apply, tsum_fintype]` | R10, R18, R11 |
| uniform probability → `(↑card)⁻¹` | `simp only [PMF.uniformOfFintype_apply]` | R12 |
| keep one term of a sum | `rw [Fintype.sum_eq_single x]` | R13 |
| resolve an `if` | `rw [if_pos hc]` / `rw [if_neg]` | R14 |
| contradict `ha : a ≠ x` | `apply ha` | R15 |
| cancel `e` and `e.symm` | `rw [e.apply_symm_apply]` / `rw [e.symm_apply_apply]` | R16 |
| same size through a bijection | `rw [Fintype.card_congr e]` | R17 |
| sum over pairs → nested sums | `rw [Fintype.sum_prod_type_right]` | R19 |
| compare two sums term by term | `refine Finset.sum_congr rfl fun a _ => ?_` | R20 |
| move a factor into a sum / an `if` | `rw [Finset.mul_sum]` / `rw [mul_ite, mul_zero]` | R21, R22 |
| size of a type of pairs | `rw [Fintype.card_prod, Nat.cast_mul]` | R23 |
| `(x * y)⁻¹ → x⁻¹ * y⁻¹` in `ℝ≥0∞` | `rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]` | R24 |
| swap two factors | `rw [mul_comm]` | R25 |
| unfold one round of a recursion | `rw [fy]` | R26 |
| rewrite under `fun` | `simp only [h]` | R27 |
| use a lemma, let Lean find its argument | `exact l _` | R28 |
| induction on `n` | `induction n with \| zero => ?_ \| succ n ih => ?_` | R29 |
| the only element of a type | `rw [Subsingleton.elim x y]` | R30 |
| probability under `PMF.pure` | `rw [PMF.pure_apply]` | R31 |
| number of permutations of `Fin n` | `rw [Fintype.card_perm, Fintype.card_fin]` | R32 |
| finish the numbers | `simp` | R33 |
| see the state | infoview | |
