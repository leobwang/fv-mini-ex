# E185 · Composing rigid transforms: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `rw`, `simp only` and structures.
**New here:** Mathlib's rotation group `Matrix.specialOrthogonalGroup (Fin 3) ℝ` (SO(3)), the cast `↑` from
a rotation to its matrix, the matrix–vector product `*ᵥ`, and the way this topic models a rigid
transform: the structure `SE3` with a rotation `R` and a translation `t`, acting by `x ↦ R x + t`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[AddSemigroup α]`
  is a requirement on `α` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 3 → ℝ` | a point or vector in ℝ³: a function from the index 0, 1, 2 to its coordinate |
| `Matrix.specialOrthogonalGroup (Fin 3) ℝ` | SO(3): the 3×3 real matrices `R` with `R Rᵀ = 1` and `det R = 1`. An element is a matrix packed with the proof that it is one of these |
| `↑A.R` | the 3×3 matrix inside the rotation `A.R` (the proof is dropped) |
| `M *ᵥ v` | matrix `M` times column vector `v`. The notation needs `open Matrix` |
| `M *ᵥ N *ᵥ v` | `M *ᵥ (N *ᵥ v)`: first `N`, then `M` |
| `↑(A.R * B.R)` | multiply **in the group SO(3)**, then take the matrix |
| `↑A.R * ↑B.R` | take the two matrices, then multiply **as matrices** |
| `A.comp B`, `T.act x` | `SE3.comp A B`, `SE3.act T x` |

---

## Part 1 · `comp_act`

Statement: `(A.comp B).act x = A.act (B.act x)`. Moving `x` by the composed transform gives the same point
as moving it by `B` and then by `A`.

### Unfolding the operations

**R1 · `simp only [D₁, D₂]`** changes the **goal**: every defined name becomes its body, wherever it occurs.
It also reads a field off a structure built with `⟨…⟩`, so a projection such as `(⟨a, b⟩ : Rect).h` becomes
`b`. Placeholders: `(r : Rect) (c : ℝ)`, with the guide's structure `Rect` (fields `w h : ℝ`),
`Rect.turn r = ⟨r.h, r.w⟩` and `Rect.cut r c = c * r.h + r.w`.

| Before | After `simp only [Rect.cut, Rect.turn]` |
|---|---|
| `⊢ P (r.turn.cut c)` | `⊢ P (c * r.w + r.h)` |

### From the group SO(3) to matrices

**R2 · `rw [Submonoid.coe_mul]`** changes the **goal**: the cast of a product becomes the product of the casts.
The lemma is `↑(a * b) = ↑a * ↑b`. Placeholders: `{M : Type} [Monoid M] (S : Submonoid M) (a b : S)`. `M` has
an associative `*` with a `1`, and `S` is a subset of `M` that contains `1` and is closed under `*`. Here `M` is
the 3×3 real matrices and `S` is SO(3).

| Before | After |
|---|---|
| `⊢ P ↑(a * b)` | `⊢ P (↑a * ↑b)` |

### Matrix times vector

**R3 · `rw [Matrix.mulVec_add]`** changes the **goal**: a matrix distributes over a sum of vectors.
Placeholders: `(M : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (M *ᵥ (u + v))` | `⊢ P (M *ᵥ u + M *ᵥ v)` |

**R4 · `rw [Matrix.mulVec_mulVec]`** changes the **goal**: two matrices applied in turn become their product
applied once. Placeholders: `(M N : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (M *ᵥ N *ᵥ v)` | `⊢ P ((M * N) *ᵥ v)` |

### Regrouping a sum

**R5 · `rw [add_assoc]`** changes the **goal**. The lemma is `a + b + c = a + (b + c)`; `+` groups to the left,
so the left side is `(a + b) + c`. Placeholders: `{α : Type} [AddSemigroup α] (a b c : α)` (α has an
associative `+`; numbers and vectors `Fin 3 → ℝ` qualify). If both sides of the goal are then the same, `rw`
closes it by itself.

| Before | After |
|---|---|
| `⊢ P (a + b + c)` | `⊢ P (a + (b + c))` |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: a product of two rotations applied to a sum.** `Q` and `S` are rotations in SO(3), `u v : Fin 3 → ℝ`. The
steps are R2, R3, then `rw [← Matrix.mulVec_mulVec]` (R4 right to left) once for `u` and once for `v`. The
last one closes the goal:

```lean-goal
⊢ ↑(Q * S) *ᵥ (u + v) = ↑Q *ᵥ ↑S *ᵥ u + ↑Q *ᵥ ↑S *ᵥ v
⊢ (↑Q * ↑S) *ᵥ (u + v) = ↑Q *ᵥ ↑S *ᵥ u + ↑Q *ᵥ ↑S *ᵥ v
⊢ (↑Q * ↑S) *ᵥ u + (↑Q * ↑S) *ᵥ v = ↑Q *ᵥ ↑S *ᵥ u + ↑Q *ᵥ ↑S *ᵥ v
⊢ ↑Q *ᵥ ↑S *ᵥ u + (↑Q * ↑S) *ᵥ v = ↑Q *ᵥ ↑S *ᵥ u + ↑Q *ᵥ ↑S *ᵥ v
```

**W2: closure is built into the type.** For rotations `Q S`, the matrix `↑(Q * S)` is again in SO(3), and the
proof is `(Q * S).2`, the second half of the packed element `Q * S`. This is why `comp` can store
`A.R * B.R` as the new rotation without a separate proof.

---

## Traps

- `rw [Matrix.mulVec_mulVec]` fails before R3: on the right side `A.R` is applied to the **sum**
  `↑B.R *ᵥ x + B.t`, so no `M *ᵥ N *ᵥ v` is there yet. Distribute first.
- `rw [add_assoc]` right after unfolding fails too: neither side has the shape `a + b + c` until R3 has
  split the right side.
- `↑(A.R * B.R)` and `↑A.R * ↑B.R` are different text. If you skip R2, the last `rw` leaves a goal whose
  sides differ only there.
- `rw [SE3.act, SE3.comp]` is not enough. `rw` unfolds only the first `act` it meets, and it leaves fields
  unread, as in `{ R := …, t := … }.R`. Use `simp only` (R1).
- The order of `comp` matters: `A.comp B` applies `B` first. Its translation is `A.R *ᵥ B.t + A.t`, because
  `B.t` is written in A's frame and must be rotated before `A.t` is added.
- One `simp` call can do it all if it gets the definitions, `Matrix.mulVec_add` and `add_assoc`. It already
  knows R2 and R4. Do the steps by hand once, to see which law does what.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold operations on a structure | `simp only [SE3.act, SE3.comp]` | R1 |
| `↑(a * b)` → `↑a * ↑b` | `rw [Submonoid.coe_mul]` | R2 |
| `M *ᵥ (u + v)` → `M *ᵥ u + M *ᵥ v` | `rw [Matrix.mulVec_add]` | R3 |
| `M *ᵥ N *ᵥ v` → `(M * N) *ᵥ v` | `rw [Matrix.mulVec_mulVec]` | R4 |
| `(M * N) *ᵥ v` → `M *ᵥ N *ᵥ v` | `rw [← Matrix.mulVec_mulVec]` | W1 |
| `a + b + c` → `a + (b + c)` | `rw [add_assoc]` | R5 |
| a product of rotations is a rotation | `(Q * S).2` | W2 |
| several rewrites in one step | `rw [l₁, l₂, l₃]` | TACTIC_STATES |
| see the state | infoview | |
