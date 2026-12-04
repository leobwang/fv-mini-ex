# M347 · CuTe composition with a strided layout: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (E001–E033) and natural-number `%` and `/` (E176: a global thread id decodes to
block `x / B` and offset `x % B`). **New here:** CuTe layouts as index functions, layout composition as
function composition `f ∘ g`, equations between functions (`funext`), cancelling a common factor in `%`
and `/`, and refuting an existential by instantiating it at two points.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `Q` is a property of a number (`Q : ℕ → Prop`).
- Placeholders are written as Lean binders. `{α : Type}` is any type; `(x y : ℕ)` are natural numbers.
- `u` (`u a b = a + 2 * b`), `slot` (`slot s x = x % s`, a ring-buffer slot) and `sq` (`sq x = x * x`)
  are small definitions made up for the guide.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `L2 s0 d0 d1` | the CuTe layout `(s0, s1):(d0, d1)` as a function ℕ → ℕ, linear index ↦ offset |
| `L2 s0 d0 d1 x` | `layout(x)`, the offset of linear index `x`: `x % s0 * d0 + x / s0 * d1` |
| `x % s0`, `x / s0` | the coordinate of `x`: inner (mode 0) and outer (mode 1); `/` rounds down, `%` is the remainder |
| `fun i => r * i` | the strided layout `(n):(r)`, index `i` ↦ offset `r·i` |
| `f ∘ g` | composition, "`f` after `g`": `(f ∘ g) x = f (g x)` (R2) |
| `(L2 (r * q) d0 d1 ∘ fun i => r * i) x` | `A(B(x))`, the composite layout at index `x` |
| `f = g` with `f g : ℕ → ℕ` | the functions agree at every input (R1) |
| `∀ i < 3, Q i` | `∀ i, i < 3 → Q i` (R8) |
| `¬∃ d, Q d` | no `d` has property `Q`; to prove it, take one and derive `False` (R7) |
| `r * x % (r * q) * d0` | `((r·x) mod (r·q))·d0`: `*` and `%` group left to right, so this is `(r * x % (r * q)) * d0` |

---

## Part 1 · `compose_strided`

Statement: for `0 < r`, the layout `(r·q, s1):(d0, d1)` composed with the stride-`r` layout
`i ↦ r·i` is the layout `(q, s1):(r·d0, d1)`, as functions. At one index `x` the left side is
`(r·x) % (r·q)·d0 + (r·x) / (r·q)·d1`; the common factor `r` comes out of the `%` and cancels in the `/`.

### Equations between functions and composition

**R1 · `funext x`** changes the **goal and the context**: two functions are equal when they agree at
every input, so the goal becomes the equation at a fresh `x`. Placeholders: `{α β : Type} (f g : α → β)`.

| Before | After |
|---|---|
| `⊢ f = g` | `x : α ⊢ f x = g x` |

**R2 · `Function.comp_apply`** changes the **goal**. The lemma is `(f ∘ g) x = f (g x)`. After R1 on an
equation `f ∘ g = h`, the left side is `(f ∘ g) x`, and nothing about `f` can be unfolded until this
rewrite turns it into `f (g x)`. Use it in a hypothesis as part of `simp only [Function.comp_apply, …] at h`
(R9). Placeholders: `{α β γ : Type} (f : β → γ) (g : α → β) (x : α)`.

| Before | After `rw [Function.comp_apply]` |
|---|---|
| `⊢ P ((f ∘ g) x)` | `⊢ P (f (g x))` |

**R3 · `simp only [u]`** changes the **goal**: every application of the defined name `u` is replaced by
its body, whatever its arguments. `rw [u]` unfolds only the occurrences with the same arguments as the
first one it finds: in Part 1 it unfolds the left `L2 (r * q) d0 d1 (r * x)` and leaves the right
`L2 q (r * d0) d1 x`. Placeholders: `(x y : ℕ)`, with the guide's `u a b = a + 2 * b`.

| Before | After |
|---|---|
| `⊢ P (u 1 x) (u y 3)` | `⊢ P (1 + 2 * x) (y + 2 * 3)` |

### Cancelling a common factor

**R4 · `Nat.mul_mod_mul_left`** changes the **goal**. The lemma is `z * x % (z * y) = z * (x % y)`: a
common factor comes out of a remainder. No hypothesis is needed (for `z = 0` both sides are 0).
Placeholders: `(z x y : ℕ)`. **Which occurrence:** `rw` rewrites the first term of the shape
`?z * ?x % (?z * ?y)`, with the same factor in front on both sides of `%`. In Part 1 that is only the
left side's `r * x % (r * q)`; the right side's `x % q` has no factor in front.

| Before | After `rw [Nat.mul_mod_mul_left]` |
|---|---|
| `⊢ P (z * x % (z * y))` | `⊢ P (z * (x % y))` |

**R5 · `Nat.mul_div_mul_left _ _ hz`** changes the **goal**. The lemma is
`0 < z → z * x / (z * y) = x / y`: a common factor cancels in a quotient. Its two explicit arguments are
`x` and `y` (write `_ _`, `rw` finds them), and the third is the proof `hz : 0 < z`. For `z = 0` the
lemma is false (`0 / 0 = 0`), which is why Part 1 assumes `hr : 0 < r`. Placeholders: `(z x y : ℕ)
(hz : 0 < z)`. As in R4, only the left side's `r * x / (r * q)` has the shape.

| Before | After `rw [Nat.mul_div_mul_left _ _ hz]` |
|---|---|
| `⊢ P (z * x / (z * y))` | `⊢ P (x / y)` |

**R6 · `ring`** **closes** an equation that holds by commutativity, associativity and distributivity
alone. A term it cannot look into, such as `m % n` or `m / n`, counts as one unknown, so it reorders
the factors and summands around it. It cannot cancel a factor inside a `%` or `/`: in Part 1 that is
R4 and R5's job. Placeholders: `(a b c m n : ℕ)`.

| Before | After |
|---|---|
| `⊢ b * (c * (m / n)) + m % n * a = a * (m % n) + c * b * (m / n)` | no goals |

**W1 · a ring-buffer slot read with stride 2.** `slot s x = x % s`: reading every second element of a
buffer of size `2·s` lands on twice the slot in a buffer of size `s`. R1, R2, R3, then R4, and the
rewrite closes the goal:

```lean-goal
⊢ (slot (2 * s) ∘ fun i => 2 * i) = fun i => 2 * slot s i
⊢ (slot (2 * s) ∘ fun i => 2 * i) x = 2 * slot s x
⊢ slot (2 * s) (2 * x) = 2 * slot s x
⊢ 2 * x % (2 * s) = 2 * (x % s)
```

---

## Part 2 · `compose_not_single_mode`

Statement: for `A = (4, 2):(1, 10)` and `B = (3):(3)`, no `d` makes `A(B(i)) = i·d` for all `i < 3`. The
offsets are `A(0) = 0`, `A(3) = 3 % 4 + 3 / 4·10 = 3` and `A(6) = 6 % 4 + 6 / 4·10 = 12`: `i = 1` forces
`d = 3`, and `i = 2` forces `2·d = 12`. After R9 the hypotheses still show the arithmetic unevaluated
(`h1 : 3 * 1 % 4 * 1 + 3 * 1 / 4 * 10 = 1 * d`); R10 evaluates it.

**R7 · `rintro ⟨k, hk⟩`** changes the **goal and the context**. `¬∃ k, Q k` means `(∃ k, Q k) → False`:
`rintro` takes the assumed witness apart into `k` and `hk : Q k`, and the goal becomes `False`.
Placeholders: `(Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ ¬∃ k, Q k` | `k : ℕ, hk : Q k ⊢ False` |

**R8 · `have h1 := hk 1 (by norm_num)`** changes the **context**: it adds the instance `i := 1` of
`hk : ∀ i < 3, Q i`. That binder is `∀ i, i < 3 → Q i`, so `hk` takes two arguments, the number `1`
and a proof of `1 < 3`, which `(by norm_num)` supplies. Placeholders: `(Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `hk : ∀ i < 3, Q i ⊢ False` | `hk : ∀ i < 3, Q i, h1 : Q 1 ⊢ False` |

**R9 · `simp only [u] at h1 h2`** changes the **context**: R3 applied inside the hypotheses `h1` and
`h2` instead of the goal. Placeholders: `(k : ℕ)`, with the guide's `u`.

| Before | After |
|---|---|
| `h1 : u 1 1 = k, h2 : u 2 1 = 2 * k ⊢ False` | `h1 : 1 + 2 * 1 = k, h2 : 2 + 2 * 1 = 2 * k ⊢ False` |

**R10 · `omega`** **closes** a goal of linear arithmetic over `ℕ` or `ℤ`, using the hypotheses; here the
goal is `False` and the hypotheses contradict each other. It evaluates `%` and `/` by numerals and
products with a numeral factor. A name it does not know, such as a folded `L2 4 1 10 …` or
`(f ∘ g) 1`, is an unknown number to it, so unfold first (R9). Placeholders: `(k : ℕ)`.

| Before | After |
|---|---|
| `h1 : 5 % 3 * 2 = k, h2 : 10 % 3 * 2 + 10 / 3 = 2 * k ⊢ False` | no goals |

**W2 · the squares 0, 1, 4 are no single stride.** `sq x = x * x`: no `k` gives `sq i = i·k` for
`i < 3`, since `i = 1` forces `k = 1` and `i = 2` forces `2·k = 4`. R7, R8 twice, R9, then R10 closes the
goal. After R7 the goal stays `False`; only the context changes:

```lean-goal
⊢ ¬∃ k, ∀ i < 3, sq i = i * k
⊢ False
```

| Step | State |
|---|---|
| R7 `rintro ⟨k, hk⟩` | `hk : ∀ i < 3, sq i = i * k ⊢ False` |
| R8 at `1`, then at `2` | `h1 : sq 1 = 1 * k, h2 : sq 2 = 2 * k ⊢ False` |
| R9 `simp only [sq] at h1 h2` | `h1 : 1 * 1 = 1 * k, h2 : 2 * 2 = 2 * k ⊢ False` |
| R10 `omega` | no goals |

---

## Traps

- `simp`, `grind`, `aesop`, `simp [L2]`, `grind [L2]` and `exact?` do not prove Part 1: none of them
  cancels the common factor `r` in `%` and `/`. After `funext x`, `simp [L2]` unfolds both sides and
  stops at `r * x % (r * q) * d0 + r * x / (r * q) * d1 = …`. Do the cancelling by hand (R4, R5).
- `simp only [L2]` right after `funext x` unfolds only the right side: the left is still
  `(L2 (r * q) d0 d1 ∘ fun i => r * i) x`, and `L2` there has three arguments, not four. Apply R2 first.
  In Part 2 the same is worse: `simp only [L2] at h1 h2` reports "`simp` made no progress"; add
  `Function.comp_apply` to the call.
- `rw [L2]` unfolds only the left `L2` (its arguments differ from the right one's); use
  `simp only [L2]` (R3).
- `rw [Nat.mul_div_mul_left]` without `hr` does not fail: it leaves a second goal `0 < r` (case `H`).
  Pass `_ _ hr`, or close that goal with `exact hr`.
- `ring` before R4 and R5 fails ("unsolved goals", with a suggestion to try `ring_nf`): to `ring`,
  `r * x % (r * q)` is one unknown, unrelated to `x % q`.
- `omega` right after the two `have`s fails ("omega could not prove the goal"): `h1` still reads
  `(L2 4 1 10 ∘ fun i => 3 * i) 1 = 1 * d`, which it treats as an unknown. Unfold first.
- `have h1 := hd 1` without the proof of `1 < 3` is accepted, but `h1` is then the implication
  `1 < 3 → (L2 4 1 10 ∘ fun i => 3 * i) 1 = 1 * d`. Supply the proof in the same line (R8).
- Instantiating at `i = 0` gives `0 = 0 * d`, which says nothing about `d`. Use `i = 1` and `i = 2`.
- Part 1's `r ∣ s0` is a sufficient condition, not CuTe's test. CuTe's `composition` (static
  assertions in `composition_impl`, `include/cute/layout.hpp`) checks a stride condition,
  `rest_stride % curr_shape == 0 or rest_stride < curr_shape`, and a shape condition,
  `rest_shape % new_shape == 0` with `new_shape = min(ceil_div(curr_shape, rest_stride), rest_shape)`.
  Part 2's `(4, 2):(1, 10) ∘ (3):(3)` passes the stride check (3 < 4) and fails the shape check
  (`new_shape = 2`, `3 % 2 = 1`): the composite visits 0, 3, 12, so it jumps from mode 0 to mode 1
  after 2 of its 3 steps and the gaps (3, then 9) differ. `(4, 2):(1, 10) ∘ (2):(3)` passes both
  (3 does not divide 4, yet the result is `(2):(3)`).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| equation of functions → equation at one input | `funext x` | R1 |
| `(f ∘ g) x` → `f (g x)` | `rw [Function.comp_apply]` | R2 |
| unfold every `u …`, whatever its arguments | `simp only [u]` | R3 |
| `z * x % (z * y)` → `z * (x % y)` | `rw [Nat.mul_mod_mul_left]` | R4 |
| `z * x / (z * y)` → `x / y` (needs `hz : 0 < z`) | `rw [Nat.mul_div_mul_left _ _ hz]` | R5 |
| equal up to the order of factors | `ring` | R6 |
| prove `¬∃ k, Q k` | `rintro ⟨k, hk⟩`, then derive `False` | R7 |
| use `hk : ∀ i < 3, Q i` at `i = 1` | `have h1 := hk 1 (by norm_num)` | R8 |
| unfold a definition (and `∘`) in hypotheses | `simp only [Function.comp_apply, <name>] at h1 h2` | R9, R2 |
| contradiction among linear facts with numerals | `omega` | R10 |
| a strided read of a `%` layout | `funext x; rw [Function.comp_apply]; simp only [slot]; rw [Nat.mul_mod_mul_left]` | W1 |
| "no single stride fits" | R7, R8 twice, R9, R10 | W2 |
| see the state | infoview | |
