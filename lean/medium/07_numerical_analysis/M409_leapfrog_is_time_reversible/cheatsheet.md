# M409 · Leapfrog is time-reversible: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `induction`, `simp`, `rw`, `have`, `intro`, pairs and `.1`/`.2`.
**New here:** Mathlib's real numbers `ℝ`, equations between functions built with `∘`, the iterate `f^[n]`, and
the Mathlib arithmetic tactics `ring_nf` and `linear_combination`.

The physics, with `q` the position, `p` the momentum, `F q` the force at `q` (mass 1) and `h` the step size:

| Map | `(q, p) ↦ (q₁, p₁)` | What the exercise proves |
|---|---|---|
| `leapfrog F h` | `m = p + h/2 · F q`, `q₁ = q + h m`, `p₁ = m + h/2 · F q₁` | a step of size `-h` undoes it, for every `F` and `h` |
| `momentumFlip` | `(q, -p)` | step, flip, step, flip returns to the start; so do `n` steps, flip, `n` steps, flip |
| `euler F h` | `q₁ = q + h p`, `p₁ = p + h F q` | for `F q = -q` and `h ≠ 0`, a step of size `-h` does **not** undo it |

Why leapfrog reverses: the last half kick uses the force at the new position `q₁`, and that is where the
reversed step starts, so its first half kick cancels it exactly. Then the drift cancels, which brings the
position back to `q`, and the last half kick cancels the first one. Euler's kick uses the force at the old
position, which the reversed step no longer has.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`have`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (for example `P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. With `P : Prop`, `P` is "whatever the goal is": the entry only adds a fact.
- Placeholders are written as Lean binders. `{α : Type}` is any type; here you will use `α = ℝ × ℝ`.
- `drift`, `undrift`, `mirror` and `decay` are small maps on `ℝ × ℝ` defined in `guide.lean`. They stand in for
  the exercise's maps.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ℝ × ℝ` | pairs of reals; here a state `(q, p)` |
| `s.1`, `s.2` | first and second component of the pair `s`: position and momentum |
| `f ∘ g` | the function `x ↦ f (g x)`: the map on the **right** acts first |
| `id` | the function that returns its argument |
| `leapfrog F h` | a function `ℝ × ℝ → ℝ × ℝ`: the step with force `F` and step size `h`, still waiting for a state |
| `f^[n]` | `f` applied `n` times (`Nat.iterate f n`); `f^[0] = id`. Not a power |
| `-h / 2 * F x` | `((-h) / 2) * F x`: `*` and `/` group to the left |
| `fun q => -q` | the force `F q = -q` (a spring of stiffness 1) |
| `case fst`, `case snd` | the goals for the first and second component, after `ext` |
| `¬∀ (s : ℝ × ℝ), …` | "not for every `s`"; it is the implication `(∀ s, …) → False` |

---

## Part 1 · `leapfrog_neg_step`

Statement: `leapfrog F (-h) ∘ leapfrog F h = id`. A step of size `h` followed by a step of size `-h` changes
nothing.

**R1 · `funext s`** changes the **goal and the context**: two functions are equal when they agree at every
argument `s`. Placeholders: `{α β : Type} (f g : α → β)`.

| Before | After |
|---|---|
| `⊢ f = g` | `s : α ⊢ f s = g s` |

**R2 · `ext`** on a pair changes the **goal list**: one goal per component. It uses `Prod.ext`. Placeholders:
`(s t : ℝ × ℝ)`. (`ext` with no name also performs R1 when the goal is an equation of functions, but then you
cannot refer to the state.)

| Before | After |
|---|---|
| `⊢ s = t` | `⊢ s.1 = t.1`, `⊢ s.2 = t.2` |

**R3 · `simp only [d, Function.comp_apply, id_eq]`** changes the **goal**. `Function.comp_apply` is
`(f ∘ g) x = f (g x)`, `id_eq` is `id x = x`, and `d` is your map, replaced by its body. A `let` in the body is
substituted, and `(a, b).1` becomes `a`. Placeholders: `(g : ℝ → ℝ) (c : ℝ) (k : ℝ × ℝ → ℝ × ℝ)`, with
`drift g c s = (x', s.2 + g x')` where `x' = s.1 + c`.

| Before | After |
|---|---|
| `⊢ P ((drift g c ∘ k) s).2 (id s).2` | `⊢ P ((k s).2 + g ((k s).1 + c)) s.2` |

**R4 · `ring_nf`** changes the **goal**: every ring expression is put in normal form, including the ones
**inside the argument of an unknown function** `F`. If the two sides become the same, it **closes** the goal.
`ring1`, the core of `ring`, does not: to it `F (x + c - c)` and `F x` are two different unknowns. `ring` tries
`ring1` first, then falls back to `ring_nf`. Placeholders: `(F : ℝ → ℝ) (x y c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (F (x + c - c))` | `⊢ P (F x)` |
| `⊢ y + F x - F (x + c - c) = y` | no goals |

**W1: `drift g c` undoes `undrift g c`** (R1, R2, R3, R4), with `undrift g c s = (s.1 - c, s.2 - g s.1)`. After R3
the two goals are

```lean-goal
⊢ s.1 - c + c = s.1
⊢ s.2 - g s.1 + g (s.1 - c + c) = s.2
```

and `ring_nf` closes both. In the second one it first turns `g (s.1 - c + c)` into `g s.1`.

---

## Part 2 · `flip_leapfrog`

Statement: `momentumFlip ∘ leapfrog F h ∘ momentumFlip ∘ leapfrog F h = id`. Step, flip the momentum, step with
the **same** `h`, flip back: you are at the start. This is what "time-reversible" means for a simulation: to run
it backwards, reverse the momenta and run the same code.

**R1–R4** as in Part 1. Give `simp only` both names, `leapfrog` and `momentumFlip`.

---

## Part 3 · `flip_leapfrog_iterate`

Statement: `momentumFlip ∘ (leapfrog F h)^[n] ∘ momentumFlip ∘ (leapfrog F h)^[n] = id`, for every number of
steps `n`. Unfolding cannot do this, because `n` is unknown. Write `L` for the step and `σ` for the flip. The run
of `n + 1` steps is `σ (L^[n] (L (σ (L (L^[n] s)))))`, the middle `L (σ (L x))` is `σ x` by Part 2, and what is
left is the case `n`.

### The one-step fact, in a form `rw` can use

**R5 · `have key : ∀ x, … := by intro x; …`** changes the **context**: it adds a general fact. `rw [key]` then
finds the `x` that fits by itself. Placeholders: `{α : Type} (f : α → α) (y : α)`, with
`key : ∀ x, f (f (f x)) = f x`.

| Before | After `have key …` | After `rw [key]` |
|---|---|---|
| `⊢ P (f (f (f y)))` | `key : ∀ (x : α), f (f (f x)) = f x ⊢ P (f (f (f y)))` | `⊢ P (f y)` |

**R6 · `have hx := congrFun H x`** changes the **context**: equal functions agree at `x`. `H` can be a theorem
proved above with its arguments, `congrFun (thm F h) x`, or the induction hypothesis. Placeholders:
`{α β : Type} (f g : α → β) (H : f = g) (x : α)`.

| Before | After |
|---|---|
| `H : f = g ⊢ P` | `hx : f x = g x ⊢ P` |

**R7 · `simp only [Function.comp_apply, id_eq] at hx`** changes the **context**: R3 on a hypothesis. Write
`at hx ⊢` to do the hypothesis and the goal together. Placeholders: `{α : Type} (f g : α → α) (x : α)`.

| Before | After |
|---|---|
| `hx : (f ∘ g) x = id x ⊢ P` | `hx : f (g x) = x ⊢ P` |

**R8 · `have h2 := congrArg f H`** changes the **context**: apply `f` to both sides of an equation.
Placeholders: `{α β : Type} (f : α → β) (a b : α) (H : a = b)`. With `f = Prod.fst` it keeps the first component
of an equation of pairs `(s t : ℝ × ℝ)`.

| Before | After |
|---|---|
| `H : a = b ⊢ P` | `h2 : f a = f b ⊢ P` |
| `H : s = t ⊢ P` | `h1 : s.1 = t.1 ⊢ P` |

**R9 · `simpa only [d, neg_neg] using h2`** **closes** the goal: it simplifies `h2` and the goal with the same
lemmas and checks that they match. `neg_neg` is `- -a = a`. Placeholders: `(a b : ℝ × ℝ)`, with `d = mirror`,
`mirror s = (-s.1, s.2)`; applying `mirror` twice changes nothing.

| Before | After |
|---|---|
| `h2 : mirror (mirror a) = mirror b ⊢ a = mirror b` | no goals |

### Induction on the number of steps

**R10 · `induction n with | zero => ?_ | succ n ih => ?_`** changes the **goal list and the context**: the base
case `P 0`, and the step `P (n + 1)` with `ih : P n`. Placeholders: `(P : ℕ → Prop) (n : ℕ)`. In your proof write
the tactics directly after each `=>`; `?_` just leaves the goal open.

| Before | After |
|---|---|
| `n : ℕ ⊢ P n` | `⊢ P 0`, `n : ℕ, ih : P n ⊢ P (n + 1)` |

Here `ih` is an equation of functions, so use it through R6.

**R11 · `simp [d]` on zero steps** **closes** the base case: `f^[0] = id` (`Function.iterate_zero`), and what is
left is `d` applied twice. Placeholders: `(f : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ)`, with `d = mirror`.

| Before | After |
|---|---|
| `⊢ (mirror ∘ f^[0] ∘ mirror) s = s` | no goals |

**R12 · `rw [Function.iterate_succ_apply' f n x]`** changes the **goal**: it peels off the **last** step. The
lemma is `f^[n + 1] x = f (f^[n] x)` (note the `'`). Its arguments `f n x` say which run to peel; leave them out
and `rw` takes the first match. Placeholders: `{α : Type} (f : α → α) (n : ℕ) (x : α)`.

| Before | After |
|---|---|
| `⊢ P (f^[n + 1] x)` | `⊢ P (f (f^[n] x))` |

**R13 · `rw [Function.iterate_succ_apply]`** changes the **goal**: it peels off the **first** step. The lemma is
`f^[n + 1] x = f^[n] (f x)` (no `'`). Placeholders as in R12.

| Before | After |
|---|---|
| `⊢ P (f^[n + 1] x)` | `⊢ P (f^[n] (f x))` |

**W2: `n` steps of `g`, then `n` steps of an `f` that undoes `g`** (R10, R12, R13, R5), given
`key : ∀ x, f (g x) = x`. In the step case the goal goes through

```lean-goal
⊢ f^[n + 1] (g^[n + 1] x) = x
⊢ f^[n + 1] (g (g^[n] x)) = x
⊢ f^[n] (f (g (g^[n] x))) = x
⊢ f^[n] (g^[n] x) = x
```

R12 peels the inner run and R13 the outer one, so that `f` and `g` become neighbours and `rw [key]` cancels them.

---

## Part 4 · `euler_not_reversible`

Statement: for `h ≠ 0` it is false that `euler F (-h) (euler F h s) = s` for every `s`, with `F q = -q`. The two
steps multiply the state by `1 + h²`, so every state except the origin is moved. One such state is enough.

`intro H` turns the goal `¬ ∀ s, …` into `False` and puts the `∀` in the context as `H`. `H (a, b)` is the equation
at the state `(a, b)`. Take its first component with **R8**, `congrArg Prod.fst (H (a, b))`, then unfold with
**R7**, `simp only [euler] at h1`.

**R14 · `apply ha`, `rw [← pow_eq_zero_iff two_ne_zero]`, `linear_combination h1`** changes, then **closes**, the
**goal** `False`. `ha : a ≠ 0` means `a = 0 → False`, so `apply ha` asks for `a = 0`. The lemma
`pow_eq_zero_iff : n ≠ 0 → (a ^ n = 0 ↔ a = 0)`, used right to left, asks for `a ^ 2 = 0` instead.
`linear_combination e * h1`, with `h1 : l = r`, checks by `ring` that the goal's left side minus its right side
equals `e * (l - r)`. Placeholders: `(a b : ℝ) (ha : a ≠ 0) (h1 : b + a * a = b)`.

| Before | After `apply ha` | After `rw [← …]` | After `linear_combination h1` |
|---|---|---|---|
| `h1 : b + a * a = b ⊢ False` | `⊢ a = 0` | `⊢ a ^ 2 = 0` | no goals |

**W3: `decay c s = (s.1 - c * s.1, s.2)` is not undone by `decay (-c)`** (R8, R7, R14). At the state `(3, 0)` the
first component gives, after R7,

| Before | After |
|---|---|
| `h1 : (decay (-c) (decay c (3, 0))).1 = (3, 0).1 ⊢ False` | `h1 : 3 - c * 3 - -c * (3 - c * 3) = 3 ⊢ False` |

that is `3 - 3c² = 3`, and `linear_combination -h1 / 3` proves `c ^ 2 = 0`.

---

## Traps

- On the momentum goals of Parts 1 and 2, `ring` closes the goal but prints "Try this: ring_nf" and says that it
  failed: only its fallback `ring_nf` worked, because `ring1` does not look inside `F (…)`. Write `ring_nf` (R4).
- `f ∘ g` applies `g` first. In `leapfrog F (-h) ∘ leapfrog F h` the step of size `h` comes first.
- `Function.iterate_succ_apply'` (last step) and `Function.iterate_succ_apply` (first step) differ by one `'`.
  If you peel both runs from the same side, the two peeled steps are not neighbours and `rw [key]` finds nothing.
- In Part 3, do not unfold `leapfrog`. The proof needs only the one-step theorem.
- `ih` and `flip_leapfrog F h` are equations of functions. `rw` with them finds nothing in a goal about a state;
  apply them to the state first (R6).
- In Part 4, the origin `(0, 0)` gives no contradiction: Euler leaves it where it is.
- `grind` and `try?` are banned: they prove the one-step theorems without showing why.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| equation of functions → at a state | `funext s` | R1 |
| equation of pairs → two equations | `ext` | R2 |
| unfold `∘`, `id`, a map | `simp only [d, Function.comp_apply, id_eq]` | R3 |
| algebra, also inside `F (…)` | `ring_nf` | R4 |
| a fact to `rw` with at any `x` | `have key : ∀ x, … := by intro x; …` | R5 |
| use `H : f = g` at `x` | `have hx := congrFun H x` | R6 |
| tidy a hypothesis | `simp only [Function.comp_apply, id_eq] at hx` | R7 |
| apply `f` to both sides | `have h2 := congrArg f H` | R8 |
| first component of `s = t` | `have h1 := congrArg Prod.fst H` | R8 |
| close with a fact up to unfolding | `simpa only [d, neg_neg] using h2` | R9 |
| induct on the step count | <code>induction n with &#124; zero => … &#124; succ n ih => …</code> | R10 |
| zero steps | `simp [d]` | R11 |
| peel the last step | `rw [Function.iterate_succ_apply' f n x]` | R12 |
| peel the first step | `rw [Function.iterate_succ_apply]` | R13 |
| `a ≠ 0` and `h1` says `a ^ 2 = 0` | `apply ha; rw [← pow_eq_zero_iff two_ne_zero]; linear_combination h1` | R14 |
