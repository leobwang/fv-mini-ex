# H202 · Triton linear layouts: GF(2) matrices on lane ids: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E177 (GF(2) as `ZMod 2`, `*ᵥ`, `decide` on concrete
matrices).
**New here:** Triton's linear layouts as GF(2) matrices acting on the bits of an id; Mathlib's
equivalences (`≃`, `.symm`, `.surjective`, `.injective`), `finFunctionFinEquiv` (digits of a number),
bitwise XOR `^^^` on `ℕ`, `Function.Bijective`, and matrix inverses (`IsUnit`, `det`, `⁻¹`).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `Q : Prop` plays the same role for the right side of an `↔`.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[Field K]` is a
  requirement on `K` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ZMod 2` | GF(2) = {0, 1}: `+` is XOR (`1 + 1 = 0`), `*` is AND |
| `Fin (2 ^ n)` | the ids `0, …, 2^n - 1` (lane ids when `n = 5`) |
| `↑h` | `h.val`: the number behind `h : Fin k` |
| `⟨↑h ^^^ ↑h', ⋯⟩` | the id whose number is `h.val ^^^ h'.val`; `⋯` is the proof that it is `< 2^n` |
| `↑⟨x, ⋯⟩` | the number of the id `⟨x, ⋯⟩`, which is just `x`; `rw` lemmas about `x` match through it (R7) |
| `a ^^^ b` | bitwise XOR of two naturals; it binds weaker than `/` and `%`, so `a / 2 ^ i ^^^ b / 2 ^ i` is `(a / 2^i) ^^^ (b / 2^i)` |
| `x.val` (`x : ZMod 2`) | `ZMod.val x`, the number 0 or 1 behind `x`. It is the same as `↑x` (R2) |
| `α ≃ β` | an equivalence: a bijection `e` with inverse `e.symm` |
| `(bits n) h` | `bits n` applied to `h`: its bit vector, a `Fin n → ZMod 2` |
| `⇑e` | the equivalence `e` used as a plain function (inside `∘`) |
| `(bits n).symm v` | the id whose bits are `v` |
| `L *ᵥ v` | matrix times column vector. `M *ᵥ N *ᵥ v` means `M *ᵥ (N *ᵥ v)` |
| `L.mulVec` | the function `v ↦ L *ᵥ v` |
| `Pi.single i 1` | the vector with `1` at index `i`, `0` elsewhere; `M *ᵥ Pi.single i 1` is column `i` of `M` |
| `f ∘ g` | composition: `(f ∘ g) x = f (g x)`. `f ∘ g ∘ k` is `f ∘ (g ∘ k)` |
| `Function.Bijective f` | `f` is one-to-one and onto |
| `IsUnit x` | `x` has a two-sided inverse; for `M.det : ZMod 2` this means `M.det = 1` |
| `M⁻¹` | Mathlib's matrix inverse (it is `0` when `M` is not invertible, so lemmas about it need `IsUnit M.det`) |
| `case mp`, `case mpr` | the `→` and `←` goals after `constructor` on an `↔` |

---

## Part 1 · `apply_xor`

Statement: `(apply L ⟨h.val ^^^ h'.val, _⟩).val = (apply L h).val ^^^ (apply L h').val`. The layout sends the
XOR of two ids to the XOR of their images. The route: the XOR of ids is the sum of bit vectors (milestones
1 and 2), and reading a sum of bit vectors back gives the XOR of the ids (milestone 3). In between,
`L *ᵥ` distributes over the sum.

### Milestone 1 · `bits_val`: bit `i` as a number

**R1 · `finFunctionFinEquiv_symm_apply_val`** changes the **goal**. The lemma is
`↑(finFunctionFinEquiv.symm a b) = ↑a / m ^ ↑b % m`: digit `b` of `a` in base `m`. Here
`finFunctionFinEquiv : (Fin n → Fin m) ≃ Fin (m ^ n)`, so its `.symm` lists the digits. Placeholders:
`(a : Fin (3 ^ 4)) (b : Fin 4)` (base 3 in the example; base 2 in the problem).

| Before | After |
|---|---|
| `⊢ P ↑(finFunctionFinEquiv.symm a b)` | `⊢ P (↑a / 3 ^ ↑b % 3)` |

**R2 · `exact t` up to unfolding** **closes** the goal. `ZMod 2` is defined to be `Fin 2`, and `ZMod.val` on it
is defined to be the `Fin` value `↑x`. `exact` unfolds definitions before comparing, so a proof about `↑x`
proves the same statement about `x.val`, and R1 (stated with `↑`) proves milestone 1 (stated with `.val`)
as it stands. Placeholders: `(x : ZMod 2)`.

| Before | After |
|---|---|
| `h : ↑x = 1 ⊢ x.val = 1` | closed by `exact h` |

### Milestone 2 · `bits_xor`: XOR of ids = sum of bit vectors

**R3 · `apply ZMod.val_injective`** changes the **goal**. `ZMod.val_injective n : Function.Injective ZMod.val`,
and `apply` with an injectivity fact turns `x = y` into `val x = val y`. Placeholders: `(x y : ZMod 2)`.

| Before | After |
|---|---|
| `⊢ x = y` | `⊢ x.val = y.val` |

**R4 · `Pi.add_apply`** changes the **goal**: vectors add entrywise. Placeholders:
`{ι β : Type} [Add β] (f g : ι → β) (i : ι)`.

| Before | After |
|---|---|
| `⊢ P ((f + g) i)` | `⊢ P (f i + g i)` |

**R5 · `ZMod.val_add`** changes the **goal**: `(a + b).val = (a.val + b.val) % n`. Placeholders:
`(a b : ZMod 2)` (any `ZMod n` with `n ≠ 0`).

| Before | After |
|---|---|
| `⊢ P (a + b).val` | `⊢ P ((a.val + b.val) % 2)` |

**R6 · `rw [f]` with arguments left open** changes the **goal** at ONE instance. `rw` fills the open
arguments from the first match, reading the goal left to right (the left side of `=` first), then
rewrites that instance and its identical copies only. Placeholders: the toy `sq x := x * x`, `(a b : ℕ)`.

| Before | After `rw [sq]` | After `rw [sq]` again |
|---|---|---|
| `⊢ P (sq a + sq b)` | `⊢ P (a * a + sq b)` | `⊢ P (a * a + b * b)` |

In this problem: `rw [bits_val]` three times in milestone 2 (left side first, then `h`, then `h'`),
`rw [apply]` three times in `apply_xor` (left side, then `apply L h`, then `apply L h'`), and
`Equiv.symm_apply_apply` three times in milestone 3. In `convert_layout`, the two copies of
`(bits n) ((bits n).symm (Pi.single i 1))` are the SAME instance, so one `rw [Equiv.apply_symm_apply]`
cancels both.

**R7 · `Nat.xor_div_two_pow`** changes the **goal**: `(a ^^^ b) / 2 ^ i = a / 2 ^ i ^^^ b / 2 ^ i`.
Dividing by `2^i` drops the last `i` bits, and XOR works bit by bit. Placeholders: `(a b i : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ((a ^^^ b) / 2 ^ i)` | `⊢ P (a / 2 ^ i ^^^ b / 2 ^ i)` |

In milestone 2 the XOR sits inside an id: the left side is `↑⟨↑h ^^^ ↑h', ⋯⟩ / 2 ^ ↑i % 2`. `↑⟨x, ⋯⟩` is
just `x`, and `rw [Nat.xor_div_two_pow]` matches through it (the companion's second R7 example), leaving
`(↑h / 2 ^ ↑i ^^^ ↑h' / 2 ^ ↑i) % 2` without the wrapper. No `Fin.val_mk` step is needed.

**R8 · `Nat.xor_mod_two_eq`** changes the **goal**: `(a ^^^ b) % 2 = (a + b) % 2`. The last bit of a XOR is
the sum of the last bits, mod 2. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ((a ^^^ b) % 2)` | `⊢ P ((a + b) % 2)` |

**R9 · `Nat.add_mod`** changes the **goal**: `(a + b) % n = (a % n + b % n) % n`. Placeholders: `(a b n : ℕ)`.
Its left side `(?a + ?b) % ?n` also matches `(x % 2 + y % 2) % 2`, but `rw` takes the first match (R6),
which in milestone 2 is the left side of the goal.

| Before | After |
|---|---|
| `⊢ P ((a + b) % n)` | `⊢ P ((a % n + b % n) % n)` |

**W1: the last bit of a XOR.** R8, then R9; the second rewrite closes the goal:

```lean-goal
⊢ (a ^^^ b) % 2 = (a % 2 + b % 2) % 2
⊢ (a + b) % 2 = (a % 2 + b % 2) % 2
```

### Milestone 3 · `bits_symm_add`: reading a sum back

**R10 · `obtain ⟨a, rfl⟩ := e.surjective u`** changes the **context**: `e.surjective u : ∃ a, e a = u`, and the
pattern `rfl` replaces `u` by `e a` everywhere. Use it to turn a bit vector `u` into the bits of an id.
Placeholders: `{α β : Type} (e : α ≃ β) (u : β)`.

| Before | After |
|---|---|
| `u : β ⊢ P u` | `a : α ⊢ P (e a)` |

**R11 · `Equiv.symm_apply_apply`** changes the **goal**: `e.symm (e x) = x`. Placeholders:
`{α β : Type} (e : α ≃ β) (x : α)`.

| Before | After |
|---|---|
| `⊢ P (e.symm (e x))` | `⊢ P x` |

### The theorem

**R12 · `Matrix.mulVec_add`** changes the **goal**: `M *ᵥ (x + y) = M *ᵥ x + M *ᵥ y`. Placeholders:
`{m : Type} [Fintype m] (M : Matrix m m (ZMod 2)) (x y : m → ZMod 2)` (`Fin n` is a `Fintype`).

| Before | After |
|---|---|
| `⊢ P (M *ᵥ (x + y))` | `⊢ P (M *ᵥ x + M *ᵥ y)` |

---

## Part 2 · `apply_bijective_iff`

Statement: `Function.Bijective (apply L) ↔ IsUnit L.det`. `apply L` is `L.mulVec` with the equivalence
`bits n` before it and `(bits n).symm` after it. Equivalences do not change bijectivity, so the question
is about `L.mulVec` (milestone 4).

### Milestone 4 · `mulVec_bijective_iff`

**R13 · `rw [← Finite.injective_iff_bijective]`** changes the **goal**. The lemma is
`Function.Injective f ↔ Function.Bijective f` for `f : α → α` on a finite type `α`; right to left it turns
`Bijective` into `Injective`. `Fin n → ZMod 2` is finite. Placeholders: `{α : Type} [Finite α] (f : α → α)`.

| Before | After |
|---|---|
| `⊢ Function.Bijective f ↔ Q` | `⊢ Function.Injective f ↔ Q` |

**R14 · `Matrix.mulVec_injective_iff_isUnit`** changes the **goal**: over a field, `v ↦ M *ᵥ v` is one-to-one
iff `M` has an inverse. Placeholders: `{K m : Type} [Field K] [Fintype m] [DecidableEq m] (M : Matrix m m K)`
(`ZMod 2`, `ℚ` and `ℝ` are fields).

| Before | After |
|---|---|
| `⊢ Function.Injective M.mulVec ↔ Q` | `⊢ IsUnit M ↔ Q` |

**R15 · `Matrix.isUnit_iff_isUnit_det`** changes the **goal**: a matrix is invertible iff its determinant is.
Placeholders: as in R14.

| Before | After |
|---|---|
| `⊢ IsUnit M ↔ Q` | `⊢ IsUnit M.det ↔ Q` |

### The theorem

**R16 · `have e : f = g ∘ k := rfl`** changes the **context**. When `f x` is defined as `g (k x)`, the
function `f` IS `g ∘ k` by definition, so `rfl` proves it; `rw [e]` then puts the composition into the
goal. Placeholders: the toy `twice x := Nat.succ (Nat.succ x)`.

| Before | After the `have` | After `rw [e]` |
|---|---|---|
| `⊢ P twice` | `e : twice = Nat.succ ∘ Nat.succ ⊢ P twice` | `⊢ P (Nat.succ ∘ Nat.succ)` |

**R17 · `Equiv.comp_bijective`** changes the **goal**: `Bijective (e ∘ f) ↔ Bijective f`. It drops an
equivalence applied LAST (on the outside). Placeholders: `{α β γ : Type} (f : α → β) (e : β ≃ γ)`.

| Before | After |
|---|---|
| `⊢ Function.Bijective (⇑e ∘ f) ↔ Q` | `⊢ Function.Bijective f ↔ Q` |

**R18 · `Equiv.bijective_comp`** changes the **goal**: `Bijective (f ∘ e) ↔ Bijective f`. It drops an
equivalence applied FIRST (on the inside). Placeholders: `{α β γ : Type} (e : α ≃ β) (f : β → γ)`.

| Before | After |
|---|---|
| `⊢ Function.Bijective (f ∘ ⇑e) ↔ Q` | `⊢ Function.Bijective f ↔ Q` |

**W2: conjugating by an equivalence.** `e.symm ∘ f ∘ e` is `e.symm ∘ (f ∘ e)`, so R17 must come first (its
`e` is `e.symm`, its `f` is `f ∘ e`); R18 then closes the goal:

```lean-goal
⊢ Function.Bijective (⇑e.symm ∘ f ∘ ⇑e) ↔ Function.Bijective f
⊢ Function.Bijective (f ∘ ⇑e) ↔ Function.Bijective f
```

---

## Part 3 · `convert_layout`

Statement: if `IsUnit LB.det`, then `(∀ h, apply LB (apply C h) = apply LA h) ↔ C = LB⁻¹ * LA`. Triton's
`convert_layout` moves each register from its place under layout `LA` to the place holding the same
logical element under `LB`; `C = LA.invertAndCompose(LB)` is that map. Running two layouts in a row is
their product (milestone 5), so the condition is `LB * C = LA` as functions on ids, hence as matrices,
hence `C = LB⁻¹ * LA`.

### Milestone 5 · `apply_mul`

`funext h`, then `simp [apply]` does the whole proof: it unfolds `apply`, opens the `∘`
(`Function.comp_apply`), and applies R20 and R19 by itself.

**R19 · `Matrix.mulVec_mulVec`** changes the **goal**: `M *ᵥ N *ᵥ v = (M * N) *ᵥ v` (two products in a row
are one product with the product matrix). Placeholders: `{m : Type} [Fintype m] (M N : Matrix m m (ZMod 2))
(v : m → ZMod 2)`.

| Before | After |
|---|---|
| `⊢ P (M *ᵥ N *ᵥ v)` | `⊢ P ((M * N) *ᵥ v)` |

**R20 · `Equiv.apply_symm_apply`** changes the **goal**: `e (e.symm y) = y` (the order opposite to R11).
Placeholders: `{α β : Type} (e : α ≃ β) (y : β)`.

| Before | After |
|---|---|
| `⊢ P (e (e.symm y))` | `⊢ P y` |

**W3: two compositions, pointwise.** With a toy `dbl x := 2 * x` conjugated by `e : ℕ ≃ ℕ`, `funext x` gives
one goal per input, and `simp` closes it (it unfolds the `∘` and cancels `e (e.symm _)`):

```lean-goal
⊢ ((fun x => e.symm (dbl (e x))) ∘ fun x => e.symm (dbl (e x))) x = e.symm (dbl (dbl (e x)))
```

### The theorem

**R21 · `constructor` on `↔`** changes the **goal list**: `A ↔ B` becomes `A → B` (case `mp`) and `B → A`
(case `mpr`). Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R22 · `apply Matrix.ext_of_mulVec_single`** changes the **goal**: two matrices are equal when they agree
on every basis vector `Pi.single i 1`, i.e. have the same columns. Placeholders:
`{m : Type} [Fintype m] [DecidableEq m] (M N : Matrix m m (ZMod 2))`.

| Before | After |
|---|---|
| `⊢ M = N` | `⊢ ∀ (i : m), M *ᵥ Pi.single i 1 = N *ᵥ Pi.single i 1` |

To use the hypothesis `∀ h, …` on ids at the vector `Pi.single i 1`, take the id
`(bits n).symm (Pi.single i 1)`; its bits are `Pi.single i 1` (R20).

**R23 · `rw [← Function.comp_apply (f := g)] at h`** changes the **context**. `Function.comp_apply` is
`(f ∘ g) x = f (g x)`; right to left it folds `g (k x)` into `(g ∘ k) x`, so that milestone 5 can
rewrite. Placeholders: `(g k : ℕ → ℕ) (x y : ℕ)`.

| Before | After |
|---|---|
| `h : g (k x) = y ⊢ (g ∘ k) x = y` | `h : (g ∘ k) x = y ⊢ (g ∘ k) x = y` |

**R24 · `exact e.injective h`** **closes** the goal: an equivalence is one-to-one. In the problem it is
`(bits n).symm.injective`. Placeholders: `{α β : Type} (e : α ≃ β) (x y : α)`.

| Before | After |
|---|---|
| `h : e x = e y ⊢ x = y` | closed |

**R25 · `rw [← Matrix.mul_assoc]`** changes the **goal**: `A * (B * C)` becomes `A * B * C`, which is
`(A * B) * C` (`*` groups to the left), so a cancellation lemma can see `A * B`. Placeholders:
`{m : Type} [Fintype m] (A B C : Matrix m m (ZMod 2))`.

| Before | After |
|---|---|
| `⊢ P (A * (B * C))` | `⊢ P (A * B * C)` |

**R26 · `rw [Matrix.nonsing_inv_mul _ hA]`** changes the **goal**: `IsUnit A.det → A⁻¹ * A = 1`. `_` is `A`,
found from the goal; `hA : IsUnit A.det` is the hypothesis. Placeholders:
`{m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m (ZMod 2))`.

| Before | After |
|---|---|
| `⊢ P (A⁻¹ * A)` | `⊢ P 1` |

**R27 · `rw [Matrix.mul_nonsing_inv _ hA]`** changes the **goal**: `IsUnit A.det → A * A⁻¹ = 1`, the other
side. Placeholders: as in R26.

| Before | After |
|---|---|
| `⊢ P (A * A⁻¹)` | `⊢ P 1` |

**R28 · `Matrix.one_mul`, `Matrix.mul_one`** change the **goal**: `1 * A = A` and `A * 1 = A`.
Placeholders: as in R26.

| Before | After `rw [Matrix.one_mul]` | After `rw [Matrix.mul_one]` |
|---|---|---|
| `⊢ P (1 * A * 1)` | `⊢ P (A * 1)` | `⊢ P A` |

**W4: undo a left factor.** R25 → R26 → R28; the last rewrite closes the goal:

```lean-goal
⊢ A⁻¹ * (A * C) = C
⊢ A⁻¹ * A * C = C
⊢ 1 * C = C
```

**R29 · `rintro rfl h`** changes the **goal and the context**: the goal `C = t → ∀ h, Q C h` loses both
binders, `C` is replaced by the term `t` everywhere, and `h` enters the context. Placeholders:
`(a : ℕ) (Q : ℕ → ℕ → Prop) (C : ℕ)`, with `t = a + 1`.

| Before | After |
|---|---|
| `C : ℕ ⊢ C = a + 1 → ∀ (h : ℕ), Q C h` | `h : ℕ ⊢ Q (a + 1) h` |

---

## Part 4 · `swizzle_convert`

Statement: `(∀ h, apply S (apply C h) = h) ↔ C = S`, for CuTe's `Swizzle<2,0,3>` on 5-bit lane ids
(bit 0 ^= bit 3, bit 1 ^= bit 4). Use Part 3 with `LA = 1` (the identity layout) and `LB = S`. Two concrete
facts are left: `S * S = 1`, and `apply 1 h = h`.

**R30 · `decide`** **closes** an equation between concrete `ZMod 2` matrices by evaluating every entry, as
in E177. Example: the 2-bit swizzle `T := !![1,1;0,1]` satisfies `T * T = 1`. It also proves small
determinants (`T.det = 1` in the guide; 3 × 3 works too), but on the 5 × 5 `S.det = 1` it hits the
recursion limit. So get `IsUnit S.det` from `S * S = 1` (R31).

**R31 · `Matrix.isUnit_det_of_left_inverse`** **closes** `IsUnit A.det` from `B * A = 1` (a left inverse).
Placeholders: `{m : Type} [Fintype m] [DecidableEq m] (A B : Matrix m m (ZMod 2))`.

| Before | After |
|---|---|
| `hBA : B * A = 1 ⊢ IsUnit A.det` | closed by `exact Matrix.isUnit_det_of_left_inverse hBA` |

**R32 · `Matrix.one_mulVec`** changes the **goal**: `1 *ᵥ v = v`. `simp` applies it by itself, so
`intro h; simp [apply]` proves `apply 1 h = h` (R20 cancels the rest). Placeholders:
`{m : Type} [Fintype m] [DecidableEq m] (v : m → ZMod 2)`.

| Before | After |
|---|---|
| `⊢ P (1 *ᵥ v)` | `⊢ P v` |

**R33 · `simp only [h1] at hc`** changes the **context**: it rewrites inside `hc`, also under a `∀`, where
`rw` fails (see Traps). Placeholders: `(f g : ℕ → ℕ) (h1 : ∀ x, f x = x) (Q : Prop)`.

| Before | After |
|---|---|
| `hc : (∀ (x : ℕ), g x = f x) ↔ Q ⊢ (∀ (x : ℕ), g x = x) ↔ Q` | `hc : (∀ (x : ℕ), g x = x) ↔ Q ⊢ (∀ (x : ℕ), g x = x) ↔ Q` |

**R34 · `rw [hc]` with `hc : A ↔ B`** changes the **goal**: `rw` also rewrites with an `↔`, replacing the
proposition `A` by `B`. Placeholders: `(A B Q : Prop)`.

| Before | After |
|---|---|
| `hc : A ↔ B ⊢ A ↔ Q` | `⊢ B ↔ Q` |

**R35 · `rw [Matrix.inv_eq_left_inv hBA]`** changes the **goal**: `B * A = 1 → A⁻¹ = B`. Placeholders:
`{m : Type} [Fintype m] [DecidableEq m] (A B : Matrix m m (ZMod 2)) (hBA : B * A = 1)`.

| Before | After |
|---|---|
| `⊢ P A⁻¹` | `⊢ P B` |

**W5: the 2-bit swizzle undoes itself.** `have hT : T * T = 1 := by decide` (R30), then R35 closes the goal:

```lean-goal
⊢ T⁻¹ = T
```

---

## Traps

- The four spec theorems end in `:=` inside the spec; their hole is the `sorry` on the line after
  `-- END SPEC`. Replace it with `by` followed by indented tactics (the milestones already start with `:= by`).
- `simp`, `simp_all`, `aesop`, `grind`, `norm_num`, `decide`, `omega`, `linarith`, `nlinarith`,
  `positivity`, `fun_prop`, `exact?` and `try?` all fail on each of the four theorems. Only
  milestone 5 falls to `simp [apply]`.
- `simp [bits]` does not prove milestone 1: it stops at `(finFunctionFinEquiv.symm h i).val = ↑h / 2 ^ ↑i % 2`,
  with `.val` on one side and `↑` on the other. `exact` (R2) sees through that; `simp` does not.
- `rw` with an open argument rewrites only the first match (R6). Three different `bits_val` instances need
  three rewrites; the two identical copies of `(bits n) ((bits n).symm (Pi.single i 1))` need one.
- `rw [← Function.comp_apply] at hi` without `(f := apply LB)` fails: "The pattern to be substituted is a
  metavariable". The right side `?f (?g ?x)` can be any application.
- `rw [Equiv.comp_bijective]` and `rw [Equiv.bijective_comp]` work in this order only: `∘` groups to the right,
  so the outer equivalence `(bits n).symm` goes first (W2).
- `rw [h1] at hc` fails with "Did not find an occurrence of the pattern `apply 1 ?h`": every `apply 1 h` in `hc`
  sits under `∀ h`. Use `simp only [h1] at hc` (R33).
- `decide` proves `S * S = 1` but not the 5 × 5 `S.det = 1` (recursion limit; 2 × 2 and 3 × 3 determinants
  are fine). Use R31.
- Lemmas about `M⁻¹` need `IsUnit M.det`: Mathlib's `M⁻¹` is `0` for a singular `M`, and `M⁻¹ * M = 1` is false then.
- A 3-bit version of Part 4 would be provable by `revert C; decide +kernel`, which enumerates all
  2^9 = 512 matrices. With 5 bits there are 2^25 of them, and it gives up.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| digit `b` of `a` in base `m` | `finFunctionFinEquiv_symm_apply_val a b` | R1 |
| `.val` on `ZMod 2` vs `↑` on `Fin 2` | `exact` (same by definition) | R2 |
| equality in `ZMod 2` → equality of values | `apply ZMod.val_injective` | R3 |
| `(f + g) i`, `(a + b).val` | `rw [Pi.add_apply, ZMod.val_add]` | R4, R5 |
| several instances of one lemma | one `rw` per instance, left to right | R6 |
| bit `i` of a XOR | `rw [Nat.xor_div_two_pow, Nat.xor_mod_two_eq, Nat.add_mod]` | R7–R9 |
| a vector is the image of some id | `obtain ⟨a, rfl⟩ := (bits n).surjective u` | R10 |
| `e.symm (e x)`, `e (e.symm y)` | `rw [Equiv.symm_apply_apply]`, `rw [Equiv.apply_symm_apply]` | R11, R20 |
| `M *ᵥ (x + y)`, `M *ᵥ N *ᵥ v`, `1 *ᵥ v` | `Matrix.mulVec_add`, `Matrix.mulVec_mulVec`, `Matrix.one_mulVec` | R12, R19, R32 |
| bijective ↔ invertible matrix | `rw [← Finite.injective_iff_bijective, Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]` | R13–R15 |
| a function as a composition | `have e : f = g ∘ k := rfl` | R16 |
| drop equivalences around a bijection | `rw [Equiv.comp_bijective, Equiv.bijective_comp]` | R17, R18 |
| split `↔` | `constructor` | R21 |
| matrices equal column by column | `apply Matrix.ext_of_mulVec_single` | R22 |
| fold `g (k x)` into `(g ∘ k) x` | `rw [← Function.comp_apply (f := g)] at h` | R23 |
| cancel an equivalence in a hypothesis | `exact e.injective h` | R24 |
| `A⁻¹ * (A * C) = C` | `rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]` | R25, R26, R28 |
| `A * A⁻¹` | `rw [Matrix.mul_nonsing_inv _ hA]` | R27 |
| substitute `C = t` | `rintro rfl h` | R29 |
| concrete matrix product, small determinant | `decide` | R30 |
| `IsUnit A.det` from `B * A = 1` | `Matrix.isUnit_det_of_left_inverse` | R31 |
| rewrite under `∀` in a hypothesis | `simp only [h1] at hc` | R33 |
| rewrite a proposition by an `↔` | `rw [hc]` | R34 |
| `A⁻¹ = B` from `B * A = 1` | `rw [Matrix.inv_eq_left_inv hBA]` | R35 |
| see the state | infoview | |
