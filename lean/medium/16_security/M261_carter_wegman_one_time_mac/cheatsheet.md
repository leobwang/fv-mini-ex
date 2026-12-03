# M261 · Carter-Wegman one-time MAC: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `intro`, `exact`, `rw`, `simp`, `have`, `refine`, `ring`.
E150: `ZMod p` with `[Fact p.Prime]`, unfolding a definition. **New here:** *message authentication*:
a MAC (message authentication code) lets a receiver who shares a secret key check that a message came
from the sender. Carter and Wegman's one-time MAC uses the key `k = (a, b)` and the tag
`tag k m = a * m + b` in the field `ZMod p`. The security claim is a count: after one honest pair
`(m, t)` is seen, `p` keys are still possible, and any forgery `(m', t')` with `m' ≠ m` is accepted
by exactly one of them, so it succeeds with probability `1/p` over the key (the given theorem
`forge_prob` states this ratio, end of Part 2). Technically: proving
`∃!` (unique existence), division in a field (`field_simp`, `eq_div_iff`), `linear_combination`,
and counting a `Finset` with a bijection (`Finset.card_bij'`). Uses `import Mathlib`.

The objects, all frozen in the spec:

- `p : ℕ` with `[Fact p.Prime]`: `p` is prime, so `ZMod p` (the integers mod `p`) is a field, and
  `x / y` means `x * y⁻¹`, with `y * y⁻¹ = 1` whenever `y ≠ 0`. The instance also makes `ZMod p` finite.
- A key `k : ZMod p × ZMod p` is a pair `(a, b)`; `k.1 = a`, `k.2 = b`.
- `tag k m = k.1 * m + k.2`: the tag of message `m` under key `k`.
- `Finset.univ.filter fun k => P k`: the finite set of all keys with property `P`; `.card` its size.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed.
- `P`, `Q` and `G` are "the rest of your goal". The step changes only the part shown.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[AddGroup α]` is a
  requirement on `α` (a *type class*); each entry says which familiar types meet it. `ZMod p` meets all
  of them here.
- Entries use the guide's own objects, **not** the exercise's: `gap k = k.1 - k.2` plays the role of
  `tag` for unfolding (R3, R4); W1 (exactly one `x` solves `c * x = d` when `c ≠ 0`) plays
  `pair_unique` with one unknown instead of two; W2 counts the pairs `{k | k.2 = c}` the way
  `consistent_keys` counts keys.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `inst✝ : Fact (Nat.Prime p)` | the bracket `[Fact p.Prime]`: `p` is prime. You never use it by name; it is what makes `/` and `Fintype` work on `ZMod p` |
| `k.1`, `k.2` | the first and second coordinate of the pair `k` |
| `(u, v).1` | the first coordinate of a literal pair; it computes to `u` (`exact`, `rfl` and `ring` see that) |
| `∃! k, P k` | exactly one `k` satisfies `P`: `∃ k, P k ∧ ∀ y, P y → y = k` |
| `(fun k => tag k m = t ∧ tag k m' = t') y` | the property applied to `y`, not yet computed. `intro`, `rintro` and `exact` see through it |
| `{k \| tag k m = t}` | how Lean prints `Finset.univ.filter fun k => tag k m = t`: a `Finset`, not a `Set` |
| `s.card` | the number of elements of the finite set `s` |
| `Finset.univ` | the finite set of all elements of a finite type |
| `Fintype.card (ZMod p)` | the number of elements of the type `ZMod p` (it is `p`, R14) |
| `∀ a ∈ s, P a` | `∀ a, a ∈ s → P a` |
| `case refine_1`, `case refine_2`, … | the goals for the `?_` holes of a `refine`, in order |
| `case fst`, `case snd` | after `ext` on a pair equation: the first and the second coordinate |

---

## Part 1 · `pair_unique`

Statement: for messages `m ≠ m'` (`hm`) and any tags `t t'`, exactly one key `k` has `tag k m = t` and
`tag k m' = t'`. Two equations `a * m + b = t`, `a * m' + b = t'` in two unknowns, with a nonzero
determinant `m - m'`.

### Setting up

**R1 · `have hd : x - y ≠ 0 := sub_ne_zero.mpr h`** changes the **context**: it adds `hd`. The lemma is
`sub_ne_zero : a - b ≠ 0 ↔ a ≠ b`, and `.mpr` uses an `↔` right to left. The division lemmas (R7) want
"the denominator is not `0`", not "`m ≠ m'`". Placeholders: `{α : Type} [AddGroup α] (x y : α)`
(α has `+`, `-` and `0`; `ℤ`, `ℝ`, `ZMod p` qualify).

| Before | After |
|---|---|
| `h : x ≠ y ⊢ G` | `hd : x - y ≠ 0 ⊢ G` |

**R2 · `refine ⟨w, ⟨?_, ?_⟩, ?_⟩`** changes the **goal list**: `∃! x, P x ∧ Q x` becomes three goals.
`∃!` is "there is one, and any other equals it", so you give the witness `w` now and prove the rest:
`P w`, `Q w`, and uniqueness. The inner `⟨?_, ?_⟩` splits the `∧` inside. In the exercise `w` is a
pair `(…, …)`: the key you solved for. Placeholders: `{α : Type} (P Q : α → Prop) (w : α)`.

| Before | After |
|---|---|
| `⊢ ∃! x, P x ∧ Q x` | `⊢ P w` |
| | `⊢ Q w` |
| | `⊢ ∀ (y : α), (fun x => P x ∧ Q x) y → y = w` |

### The two existence goals

**R3 · `simp only [f]`** changes the **goal**: `f` applied to arguments becomes `f`'s body. In the
exercise `f` is `tag`. Placeholders: `{p : ℕ} (k : ZMod p × ZMod p)`, with `gap k = k.1 - k.2`.

| Before | After |
|---|---|
| `⊢ P (gap k)` | `⊢ P (k.1 - k.2)` |

After R3 the first goal is a ring identity: `ring` (TACTIC_STATES) closes it. The second goal has the
`a` you chose, a quotient, multiplied back by `m'`: `ring` cannot cancel `x / y * y` (it does not know
`y ≠ 0`), so clear the division first.

**R5 · `field_simp`** changes the **goal**: an equation with `/ c` is multiplied out so that no division
is left. It must know that each denominator is not `0`; it finds `hc : c ≠ 0` in the context (in the
exercise, `hd` or `hm`). Afterwards `ring` usually finishes. Placeholders:
`{p : ℕ} [Fact p.Prime] (a b c : ZMod p) (hc : c ≠ 0)`.

| Before | After |
|---|---|
| `hc : c ≠ 0 ⊢ a / c = b` | `⊢ a = c * b` |

### Uniqueness

**R6 · `rintro y ⟨h₁, h₂⟩`** changes the **goal and the context**: it introduces the other element `y`
and splits the `∧` in its property into two hypotheses, seeing through the `(fun x => …) y`.
Placeholders: `{α : Type} (P Q G : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (y : α), (fun x => P x ∧ Q x) y → G y` | `y : α, h₁ : P y, h₂ : Q y ⊢ G y` |

**R4 · `simp only [f] at h₁ h₂`** changes the **context**: R3 inside the named hypotheses. Use it so
`h₁ h₂` speak about `k.1` and `k.2`, which `linear_combination` can combine.
Placeholders: `{p : ℕ} (k j : ZMod p × ZMod p) (c d : ZMod p)`.

| Before | After |
|---|---|
| `h₁ : gap k = c, h₂ : gap j = d ⊢ G` | `h₁ : k.1 - k.2 = c, h₂ : j.1 - j.2 = d ⊢ G` |

**R7 · `rw [eq_div_iff hc]`** changes the **goal**: `x = a / c` becomes `x * c = a`, a goal with no
division. The lemma is `eq_div_iff : b ≠ 0 → (c = a / b ↔ c * b = a)`; give it the proof that the
denominator is not `0`. Placeholders: `{p : ℕ} [Fact p.Prime] (x a c : ZMod p) (hc : c ≠ 0)`.

| Before | After |
|---|---|
| `hc : c ≠ 0 ⊢ x = a / c` | `⊢ x * c = a` |

**R8 · `linear_combination e`** **closes** an equation `lhs = rhs` when `lhs - rhs` equals
`e.lhs - e.rhs` by ring arithmetic. `e` is built from hypotheses with `+`, `-` and constant or variable
factors: `h₁ + h₂`, `h₁ - h₂`, `h₁ - c * h₂`, `-h₁`. To find `e`, ask which combination of the
hypotheses' equations, moved to one side, gives the goal moved to one side. Placeholders:
`{p : ℕ} (x y a b : ZMod p)`.

| Before | After |
|---|---|
| `h₁ : x + y = a, h₂ : x - y = b ⊢ 2 * x = a + b` | ∅ (with `linear_combination h₁ + h₂`) |

**R9 · `ext`** on a pair changes the **goal list**: `k = (u, v)` becomes one goal per coordinate (lemma
`Prod.ext`). `(u, v).1` computes to `u`, so `exact h₁` with `h₁ : k.1 = u` closes the first goal as it
stands. Placeholders: `{α β : Type} (k : α × β) (u : α) (v : β)`.

| Before | After |
|---|---|
| `⊢ k = (u, v)` | `⊢ k.1 = (u, v).1` |
| | `⊢ k.2 = (u, v).2` |

**W1** in the guide is the one-unknown version: `∃! x, c * x = d` for `c ≠ 0`. After R2 (without the
inner split, since there is no `∧`) its first goal is still uncomputed; `field_simp` deals with it:

```lean-goal
⊢ (fun x => c * x = d) (d / c)
⊢ ∀ (y : ZMod p), (fun x => c * x = d) y → y = d / c
```

---

## Part 2 · `consistent_keys`

Statement: exactly `p` keys tag `m` as `t`. Such a key `(a, b)` has `b = t - a * m`, so its first
coordinate fixes it, and every `a` occurs: the consistent keys are in bijection with `ZMod p`.

**R10 · `refine Finset.card_bij' i j ?_ ?_ ?_ ?_`** changes the **goal list**: `s.card = t.card` becomes
four goals, once you give two maps that undo each other. `i` sends an element of `s` to `t`, `j` sends
an element of `t` back; each also receives a proof of membership, which you usually ignore:
`fun a _ => …`. The four goals, in this order: `i` lands in `t`; `j` lands in `s`; `j (i a) = a`;
`i (j b) = b`. Placeholders: `{α β : Type} (s : Finset α) (t : Finset β) (i : α → β) (j : β → α)`.

| Before | After |
|---|---|
| `⊢ s.card = t.card` | `⊢ ∀ a ∈ s, i a ∈ t` |
| | `⊢ ∀ a ∈ t, j a ∈ s` |
| | `⊢ ∀ a ∈ s, j (i a) = a` |
| | `⊢ ∀ a ∈ t, i (j a) = a` |

**R11 · `Finset.mem_univ`** **closes** `x ∈ Finset.univ`: everything is in `univ`. `simp` uses it by
itself, so `simp` closes "lands in `univ`" goals. Placeholders: `{α : Type} [Fintype α]`
(α is a finite type; `ZMod p` with `p` prime qualifies).

| Before | After |
|---|---|
| `⊢ ∀ (x : α), x ∈ Finset.univ` | ∅ (with `simp`) |

**R12 · `simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk`** changes the **context**:
membership in a filtered `univ` becomes the property itself. `Finset.mem_filter : a ∈ s.filter P ↔ a ∈ s ∧ P a`;
with `s = univ` the first half is `True` (R11) and `true_and` drops it. Add your definition (`tag`) to
the list to unfold it in the same call (R4). Without `at hk`, the same call works on the goal; `simp`
with the definition often closes such a goal outright. Placeholders:
`{α : Type} [Fintype α] (f : α → ℕ) (c : ℕ) (k : α)`.

| Before | After |
|---|---|
| `hk : k ∈ {x \| f x = c} ⊢ G` | `hk : f k = c ⊢ G` |

**R13 · `rw [Finset.card_univ]`** changes the **goal**: the size of `univ` becomes `Fintype.card α`, the
size of the type. Placeholders: `{α : Type} [Fintype α]`.

| Before | After |
|---|---|
| `⊢ P Finset.univ.card` | `⊢ P (Fintype.card α)` |

**R14 · `rw [ZMod.card]`** changes the **goal**: `ZMod.card n : Fintype.card (ZMod n) = n`.
Placeholders: `{p : ℕ} [Fact p.Prime]`.

| Before | After |
|---|---|
| `⊢ P (Fintype.card (ZMod p))` | `⊢ P p` |

**W2** in the guide counts `{k | k.2 = c}`: a pair with second coordinate `c` is fixed by its first
coordinate, so `i` takes the first coordinate and `j` rebuilds `(a, c)`. The guide proves this as
`snd_card` (a card equal to `Finset.univ.card`), then rewrites with it, R13 and R14. The four goals
after R10:

```lean-goal
⊢ ∀ a ∈ {k | k.2 = c}, a.1 ∈ Finset.univ
⊢ ∀ a ∈ Finset.univ, (a, c) ∈ {k | k.2 = c}
⊢ ∀ a ∈ {k | k.2 = c}, (a.1, c) = a
⊢ ∀ a ∈ Finset.univ, (a, c).1 = a
```

### What the two counts give: `forge_prob` (given, no hole)

Nothing to fill in: the spec proves it from your two theorems. It reads the counts as a probability.
The key is uniform, so after the forger sees `(m, t)` every one of the `p` consistent keys
(`consistent_keys`) is equally likely, and the forgery `(m', t')` succeeds on exactly the keys that
accept both pairs. That set is `{k}` for the one key `pair_unique` provides, so the ratio is `1 / p`.
The counts are cast to `ℚ` (`(… : ℚ)`, printed `↑`) so that `/` is real division, not `ℕ` division.
Its proof also shows how an `∃!` is used rather than proved: `obtain ⟨k, hk, hu⟩` gives the key, the
fact that it qualifies, and the uniqueness function.

## Traps

- **`rw [← ZMod.card p]` on the original goal fails** with "motive is not type correct": the `p` on the
  right of `… = p` would be rewritten, but `p` also occurs inside the type `ZMod p` of `m` and `t`, and
  the rewritten goal no longer type-checks. Prove the bijection first, then rewrite forward:
  `Finset.univ.card` (R13), then `Fintype.card (ZMod p)` (R14).
- **`ring` does not cancel a division.** On the second existence goal, `ring` alone reports "The `ring`
  tactic failed to close the goal" and leaves terms with `(m - m')⁻¹`. Run `field_simp` (R5) first.
- **The sign in `linear_combination`.** If your combination has the wrong sign, the error is "ring
  failed, ring expressions not equal" and the leftover goal shows everything doubled, e.g.
  `⊢ t * 2 - k.1 * m * 2 - k.2 * 2 = 0`. Flip the sign (`-hk` instead of `hk`). In the third
  `card_bij'` goal the second coordinate reads `t - k.1 * m = k.2`, the reverse of the hypothesis.
- **Unfold before combining.** `linear_combination` treats `tag k m` as an unknown: without R4 (or `tag`
  in the R12 list), it fails with the same "ring failed" message.
- **`apply Finset.card_bij'` may reorder the goals.** In W2, `apply` lists "j lands in s" last. `refine
  … ?_ ?_ ?_ ?_` always gives them in the order of R10.
- **`m ≠ m'` is not `m - m' ≠ 0`.** `rw [eq_div_iff hm]` fails with "Application type mismatch": the
  lemma wants `m - m' ≠ 0`. Build that once (R1).
- `decide` and `omega` cannot help: `p` is a variable, so `ZMod p` is not a concrete finite type.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `m ≠ m'` → `m - m' ≠ 0` | `have hd : … := sub_ne_zero.mpr hm` | R1 |
| prove `∃! k, A k ∧ B k` | `refine ⟨(…, …), ⟨?_, ?_⟩, ?_⟩` | R2 |
| unfold `tag` in the goal / in hypotheses | `simp only [tag]` / `simp only [tag] at …` | R3, R4 |
| ring identity | `ring` | TACTIC_STATES |
| clear `/` in the goal | `field_simp` | R5 |
| uniqueness: the other key and its equations | `rintro k ⟨…, …⟩` | R6 |
| `x = a / c` → `x * c = a` | `rw [eq_div_iff …]` | R7 |
| goal is a sum of multiples of hypotheses | `linear_combination …` | R8 |
| equation of pairs → two coordinates | `ext` | R9 |
| `s.card = t.card` by a bijection | `refine Finset.card_bij' (fun … _ => …) (fun … _ => …) ?_ ?_ ?_ ?_` | R10 |
| `… ∈ Finset.univ` | `simp` | R11 |
| membership in a filter → the property | `simp only [Finset.mem_filter, Finset.mem_univ, true_and] at …` | R12 |
| `Finset.univ.card` → `p` | `rw [Finset.card_univ, ZMod.card]` | R13, R14 |
| see the state | infoview | |
