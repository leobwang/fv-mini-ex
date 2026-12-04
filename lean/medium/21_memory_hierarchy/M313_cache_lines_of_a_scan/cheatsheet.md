# M313 · Cache lines touched by a scan: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's finite sets of naturals
(`Finset.Ico`, `Finset.Icc`, `Finset.image`, `.card`), floor division on `ℕ` (`x / B`), and `omega` on
goals that contain products and quotients.

**The model (topic 21's memory layout).** Addresses are ℕ word addresses. A cache line holds `B > 0`
words, and address `x` lies in line `x / B`, so line `ℓ` holds the words `ℓ * B, …, ℓ * B + B - 1`. A
scan of length `L` from address `a` reads the words `a, …, a + L - 1`. `scanLines B a L` is the set of
lines it touches. In the ideal-cache model (fully associative, optimal replacement), starting from an
empty cache that holds at least one line, a scan misses exactly once per line it touches, which is why
the aligned count `L / B` is "the scan bound". A warm cache may already hold some of those lines and
miss less.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`have`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`, or `P : Prop → Prop` when the part that changes is a
  statement). The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- `G` with `g : T → G` is an arbitrary goal: those entries add a fact `h : T` to the context and leave
  the goal alone.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[Preorder α]` is
  a requirement on `α` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `x / B` | floor division on `ℕ`: the line holding address `x`. `x / 0 = 0` in Lean |
| `a + L - 1` | ℕ subtraction, which stops at `0`; it is the last address only because `L > 0` |
| `x / B * B` | the first address of `x`'s line (`/` binds first: `(x / B) * B`) |
| `Finset ℕ` | a finite set of natural numbers |
| `Finset.Ico a b` | `{a, a+1, …, b-1}`: closed at the left end, open at the right |
| `Finset.Icc a b` | `{a, a+1, …, b}`: closed at both ends, empty when `b < a` |
| `s.image f`, `Finset.image f s` | `{f x \| x ∈ s}` |
| `(· / B)`, `fun x => x / B` | the function sending an address to its line |
| `s.card` | the number of elements of `s` |
| `B ∣ a` | `B` divides `a`: `∃ c, a = B * c` (typed `\mid`, not the bar key) |
| `∃ a ∈ s, P a` | `∃ a, a ∈ s ∧ P a` |
| `∃ a_1, …` | Lean renames a bound variable to `a_1` when `a` is already taken |
| `case mp`, `case mpr` | the `→` and `←` directions after `constructor` on `↔` |
| `case zero`, `case succ` | the `0` and `n + 1` goals after `rcases m with _ \| n` |

---

## Part 1 · `scanLines_eq_Icc`

Statement: for `B > 0` and `L > 0`, the lines touched by the scan are exactly the lines from `a / B` to
`(a + L - 1) / B`. After R1 and `simp only [scanLines, R2, R3, R4]` the goal is a statement about one line
`ℓ`: some address `a_1` with `a ≤ a_1 < a + L` has `a_1 / B = ℓ`, if and only if
`a / B ≤ ℓ ≤ (a + L - 1) / B`. The direction (→) is monotonicity of `/ B`. The direction (←) is the real
work: you must name an address of the scan that lies in line `ℓ`.

### Set equation → membership

**R1 · `ext x`** changes the **goal and the context**. It uses `Finset.ext`: two finite sets are equal when
they have the same members. Placeholders: `{α : Type} (s t : Finset α)`.

| Before | After |
|---|---|
| `⊢ s = t` | `x : α ⊢ x ∈ s ↔ x ∈ t` |

**R2 · `Finset.mem_image`** changes the **goal**: `b ∈ s.image f ↔ ∃ a ∈ s, f a = b`. Placeholders:
`{α β : Type} [DecidableEq β] (f : α → β) (s : Finset α) (b : β)`; `[DecidableEq β]` means equality on `β`
can be decided, which holds for `ℕ`.

| Before | After `simp only [Finset.mem_image]` |
|---|---|
| `⊢ P (b ∈ Finset.image f s)` | `⊢ P (∃ a ∈ s, f a = b)` |

**R3 · `Finset.mem_Ico`** changes the **goal**: `x ∈ Finset.Ico a b ↔ a ≤ x ∧ x < b`. Placeholders:
`{α : Type} [Preorder α] [LocallyFiniteOrder α] (a b x : α)`; `ℕ` and `ℤ` meet both brackets.

| Before | After `simp only [Finset.mem_Ico]` |
|---|---|
| `⊢ P (x ∈ Finset.Ico a b)` | `⊢ P (a ≤ x ∧ x < b)` |

**R4 · `Finset.mem_Icc`** changes the **goal**: `x ∈ Finset.Icc a b ↔ a ≤ x ∧ x ≤ b`. Placeholders as R3.

| Before | After `simp only [Finset.mem_Icc]` |
|---|---|
| `⊢ P (x ∈ Finset.Icc a b)` | `⊢ P (a ≤ x ∧ x ≤ b)` |

Unfold the definition in the same call: `simp only [scanLines, Finset.mem_image, Finset.mem_Ico,
Finset.mem_Icc]`.

### Logic: splitting `↔`, taking `∃` apart, giving a witness

**R5 · `constructor`** on `A ↔ B` changes the **goal list**: one goal per direction (TACTIC_STATES shows
it on `∧`; on `↔` it works the same way). Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R6 · `rintro ⟨x, ⟨hq, hr⟩, rfl⟩`** changes the **context**: it introduces the hypothesis of an
implication and takes it apart along its shape (`∃` and `∧` both use `⟨…, …⟩`). The pattern `rfl` on an
equation `f x = b` substitutes: `b` disappears and every `b` becomes `f x`. For a plain `A ∧ B → …`,
write `rintro ⟨h1, h2⟩`. Placeholders: `{α β : Type} (f : α → β) (Q R : α → Prop) (P : β → Prop) (b : β)`.

| Before | After |
|---|---|
| `⊢ (∃ x, (Q x ∧ R x) ∧ f x = b) → P b` | `x : α, hq : Q x, hr : R x ⊢ P (f x)` |

**R7 · `refine ⟨w, ⟨?_, ?_⟩, ?_⟩`** changes the **goal list**: it proves an `∃` by giving the witness `w`,
and leaves one goal per condition. The brackets copy the shape `(A ∧ B) ∧ C` (TACTIC_STATES, "Structure").
Placeholders: `(Q R S : ℕ → Prop) (w : ℕ)`.

| Before | After |
|---|---|
| `⊢ ∃ x, (Q x ∧ R x) ∧ S x` | `⊢ Q w`, `⊢ R w`, `⊢ S w` |

### Floor division

**R8 · `Nat.div_le_div_right`** changes the **goal**: `x ≤ y → x / B ≤ y / B`. With `apply`, a goal about
quotients becomes one about the numerators. Placeholders: `(x y B : ℕ)`; no `0 < B` needed.

| Before | After `apply Nat.div_le_div_right` |
|---|---|
| `⊢ x / B ≤ y / B` | `⊢ x ≤ y` |

R9–R11 add facts to the **context**. R9 and R10 together give the *floor sandwich*: the first word of
`x`'s line, `x / B * B`, satisfies `x / B * B ≤ x < x / B * B + B`. R11 scales a bound on a line number
into a bound on that line's first address.

**R9 · `Nat.lt_div_mul_add`** is `0 < B → x < x / B * B + B`: `x` lies below the start of the next line.
Pass `x` by name: `Nat.lt_div_mul_add (a := x) hB`. Placeholders: `(x B : ℕ) (hB : 0 < B)`.

| Before | After `have h := Nat.lt_div_mul_add (a := x) hB` |
|---|---|
| `⊢ G` | `h : x < x / B * B + B ⊢ G` |

**R10 · `Nat.div_mul_le_self`** is `x / B * B ≤ x`. Placeholders: `(x B : ℕ)`.

| Before | After `have h := Nat.div_mul_le_self x B` |
|---|---|
| `⊢ G` | `h : x / B * B ≤ x ⊢ G` |

**R11 · `Nat.mul_le_mul_right`** is `x ≤ y → x * k ≤ y * k`. The factor `k` is explicit and comes
first. Use it to turn a bound on a line number into a bound on that line's first address. Placeholders:
`(x y k : ℕ) (hxy : x ≤ y)`.

| Before | After `have h := Nat.mul_le_mul_right k hxy` |
|---|---|
| `⊢ G` | `h : x * k ≤ y * k ⊢ G` |

**R12 · `Nat.div_eq_iff`** changes the **goal**: `0 < B → (x / B = ℓ ↔ ℓ * B ≤ x ∧ x ≤ ℓ * B + B - 1)`.
"`x` is in line `ℓ`" becomes two inequalities without division. Placeholders: `(x B ℓ : ℕ) (hB : 0 < B)`.

| Before | After `rw [Nat.div_eq_iff hB]` |
|---|---|
| `⊢ x / B = ℓ` | `⊢ ℓ * B ≤ x ∧ x ≤ ℓ * B + B - 1` |

**R13 · `omega`** **closes** goals of linear arithmetic over `ℕ` and `ℤ` (`+`, `-`, `≤`, `<`, `=`, `∧`,
`∨`, `¬`, `max`, `min`, and multiplication or division by a numeral) using the hypotheses in the
context. A product of two variables (`ℓ * B`) or a quotient by a variable (`x / B`) is not understood,
but treated as one unknown number. So give `omega` the facts about those unknowns first (R9–R11), with
the products written exactly as in the goal: `ℓ * B` and `B * ℓ` are different unknowns. Example:
from `h1 : x * B ≤ y` and `h2 : y < x * B + B`, `omega` proves `max y (x * B) - x * B < B`. A product
whose factor is a sum or difference, `(y + 1 - x) * B`, is one more unknown: see W4.

### Worked combinations (W1–W3)

**W1.** A concrete scan, checked by `decide`: the words 5…13 with 4-word lines touch lines 1, 2, 3,
that is `(Finset.Ico 5 14).image (· / 4) = Finset.Icc 1 3`. Here `a / B = 5 / 4 = 1` and
`(a + L - 1) / B = 13 / 4 = 3`.

**W2: the line of an address, by R12 then R13.** For `3 < B`, the address `ℓ * B + 3` lies in line `ℓ`:

```lean-goal
⊢ (ℓ * B + 3) / B = ℓ
⊢ ℓ * B ≤ ℓ * B + 3 ∧ ℓ * B + 3 ≤ ℓ * B + B - 1
```

**W3: Part 1's shape on a shift.** `(Finset.Icc a b).image (· + 1) = Finset.Icc (a + 1) (b + 1)`, by R1,
`simp only [R2, R4]`, R5, then R6 and R13 for (→), and R6, R7 with witness `y - 1`, R13 for (←). After R1 and
after the `simp only`:

```lean-goal
⊢ y ∈ Finset.image (fun x => x + 1) (Finset.Icc a b) ↔ y ∈ Finset.Icc (a + 1) (b + 1)
⊢ (∃ a_1, (a ≤ a_1 ∧ a_1 ≤ b) ∧ a_1 + 1 = y) ↔ a + 1 ≤ y ∧ y ≤ b + 1
```

`+ 1` has an exact inverse `- 1`; `/ B` does not, so Part 1 needs a witness chosen with care.

---

## Part 2 · `scanLines_card_le`

Statement: for `B > 0` and `L > 0`, the number of lines touched satisfies `card * B ≤ L + 2 * B - 1`.
Dividing by `B`, this says `card ≤ (L + 2 * B - 1) / B = (L + B - 1) / B + 1`, that is ⌈L / B⌉ + 1
lines (`(L + B - 1) / B` is the ceiling of `L / B` on `ℕ`). The topic states such bounds multiplied out,
without ℕ division. The hypotheses are there so that Part 1 can be used; the inequality itself also
holds for `B = 0` or `L = 0`. After Part 1 and R14 the goal is
`((a + L - 1) / B + 1 - a / B) * B ≤ L + 2 * B - 1`. Distribute the product, so that only the line
starts `(a + L - 1) / B * B` and `a / B * B` remain, then bound those two with the floor sandwich (R9,
R10) of the last and the first address.

**R14 · `Nat.card_Icc`** changes the **goal**: `(Finset.Icc a b).card = b + 1 - a`. Placeholders: `(a b : ℕ)`.

| Before | After `rw [Nat.card_Icc]` |
|---|---|
| `⊢ P (Finset.Icc a b).card` | `⊢ P (b + 1 - a)` |

**R15 · `Nat.sub_mul`** changes the **goal**: `(n - m) * k = n * k - m * k`. It holds on `ℕ` too, where
both sides stop at `0`. Placeholders: `(n m k : ℕ)`.

| Before | After `rw [Nat.sub_mul]` |
|---|---|
| `⊢ P ((n - m) * k)` | `⊢ P (n * k - m * k)` |

**R16 · `Nat.add_mul`** changes the **goal**: `(n + m) * k = n * k + m * k`. Placeholders: `(n m k : ℕ)`.
In Part 2 it leaves a `1 * B`, which `omega` reads as `B`.

| Before | After `rw [Nat.add_mul]` |
|---|---|
| `⊢ P ((n + m) * k)` | `⊢ P (n * k + m * k)` |

### Worked combination (W4)

**W4: multiply a count out before `omega`.** From `hx : 5 < x * B + B` and `hy : y * B ≤ 9`, `omega`
**fails** on the first goal below, because `(y + 1 - x) * B` is a single unknown to it. After
`rw [Nat.sub_mul, Nat.add_mul]` it succeeds:

```lean-goal
⊢ (y + 1 - x) * B ≤ 2 * B + 4
⊢ y * B + 1 * B - x * B ≤ 2 * B + 4
```

---

## Part 3 · `scanLines_card_aligned`

Statement: for `B > 0`, if `B ∣ a` and `B ∣ L` (the scan starts at a line boundary and covers whole
lines), it touches exactly `L / B` lines. No `0 < L` here: the empty scan (`L = 0`) is a case of its own.
Write `a = B * p` and `L = B * m`; split on `m`; for `m = n + 1` use Part 1, and the count becomes
`(B * p + B * (n + 1) - 1) / B + 1 - p = n + 1`.

**R17 · `Nat.add_mul_div_left`** changes the **goal**: `0 < B → (x + B * z) / B = x / B + z`. Whole lines
come out of the quotient. The product must be written `B * z` (state your `e` that way); the lemma for
`z * B` is `Nat.add_mul_div_right`. Write `rw [Nat.add_mul_div_left _ _ hB]`. Placeholders:
`(x z B : ℕ) (hB : 0 < B)`.

| Before | After |
|---|---|
| `⊢ P ((x + B * z) / B)` | `⊢ P (x / B + z)` |

**R18 · `obtain ⟨c, rfl⟩ := h`** with `h : B ∣ a` changes the **context**: `B ∣ a` unfolds to
`∃ c, a = B * c`, and `rfl` replaces `a` by `B * c` everywhere (then `a` is gone, so later write `_` where
you would have written `a`). Placeholders: `(B a : ℕ) (h : B ∣ a)`.

| Before | After |
|---|---|
| `h : B ∣ a ⊢ P a` | `c : ℕ ⊢ P (B * c)` |

**R19 · `rcases m with _ | n`** changes the **goal list and the context**: `m : ℕ` is replaced by `0` in
one goal and by `n + 1` in the other. Placeholders: `(m : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `m : ℕ ⊢ P m` | `⊢ P 0`, `n : ℕ ⊢ P (n + 1)` |

In the `0` goal, `simp [scanLines]` knows that `Finset.Ico x (x + B * 0)` is empty (W5).

**R20 · `Nat.mul_div_cancel_left`** changes the **goal**: `0 < B → B * m / B = m`. Write
`rw [Nat.mul_div_cancel_left m hB]`. Placeholders: `(B m : ℕ) (hB : 0 < B)`. With `_` in place of `m`,
one `rw` rewrites only the first such quotient it finds; Part 3's goal has two (`B * p / B` and
`B * (n + 1) / B`), so write it twice or name each `m`.

| Before | After |
|---|---|
| `⊢ P (B * m / B)` | `⊢ P m` |

**R21 · `Nat.mul_pos`** proves `0 < B * m` from `0 < B` and `0 < m`; `apply` leaves the two factors as
goals. Use it as the `0 < L` argument of Part 1: `Nat.mul_pos hB (by omega)`. Placeholders: `(B m : ℕ)`.

| Before | After `apply Nat.mul_pos` |
|---|---|
| `⊢ 0 < B * m` | `⊢ 0 < B`, `⊢ 0 < m` |

**R22 · `Nat.mul_add_one`** changes the **goal**: `B * (n + 1) = B * n + B`. Placeholders: `(B n : ℕ)`.

| Before | After `rw [Nat.mul_add_one]` |
|---|---|
| `⊢ P (B * (n + 1))` | `⊢ P (B * n + B)` |

**R23 · `Nat.mul_add`** changes the **goal**: `B * (p + n) = B * p + B * n`. Placeholders: `(B p n : ℕ)`.

| Before | After `rw [Nat.mul_add]` |
|---|---|
| `⊢ P (B * (p + n))` | `⊢ P (B * p + B * n)` |

R22 and R23 expand every product into the unknowns `B * p`, `B * n` and `B`, so `omega` (R13) can then
compare both sides.

**R24 · `Nat.div_eq_of_lt`** changes the **goal**: `x < B → x / B = 0`. The last partial line contributes
nothing. Write `rw [Nat.div_eq_of_lt hx]`, or `Nat.div_eq_of_lt (by omega)`. Placeholders:
`(x B : ℕ) (hx : x < B)`.

| Before | After |
|---|---|
| `⊢ P (x / B)` | `⊢ P 0` |

**W5.** `((Finset.Ico x (x + B * 0)).image f).card = B * 0 / B` is closed by `simp`.

---

## Traps

- `omega` reads a product whose factor is a sum or a difference, `(y + 1 - x) * B`, as one unknown, and
  then fails on a true goal (W4). Distribute it first (R15, R16).
- `omega` treats `ℓ * B` and `B * ℓ` as two unrelated unknowns. Write products in one order (R17 wants
  `B * z`; R9 and R10 produce `x / B * B`).
- `a + L - 1` is ℕ subtraction. It is the last address only because `L > 0`; with `L = 0` it would be
  `a - 1` (or `0`). That is why Part 1 assumes `0 < L` (Part 2 inherits it) and Part 3 treats `m = 0`
  apart.
- The first word of line `ℓ`, `ℓ * B`, can lie before `a` when `ℓ` is the first line and `a` is not
  aligned. Clamp your witness at `a` with `max`; `omega` handles `max` (R13's example).
- `rw [e]` needs the left side of `e` to appear literally in the goal: state `e` with `a + L - 1` exactly
  as the goal prints it.
- `Nat.mul_le_mul_right k h` takes the factor first; `Nat.lt_div_mul_add` needs `(a := x)` to say which
  number it is about.
- After `obtain ⟨p, rfl⟩ := ha`, the name `a` no longer exists. Pass `_` to Part 1 instead.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| set equation → membership | `ext ℓ` | R1 |
| membership → inequalities | `simp only [scanLines, Finset.mem_image, Finset.mem_Ico, Finset.mem_Icc]` | R2–R4 |
| split `↔` | `constructor` | R5 |
| take `∃ x, (A ∧ B) ∧ f x = b` apart | `rintro ⟨x, ⟨h1, h2⟩, rfl⟩` | R6 |
| give a witness, one goal per condition | `refine ⟨w, ⟨?_, ?_⟩, ?_⟩` | R7 |
| `x ≤ y` gives `x / B ≤ y / B` | `Nat.div_le_div_right h` | R8 |
| floor sandwich | `Nat.lt_div_mul_add (a := x) hB`, `Nat.div_mul_le_self x B` | R9, R10 |
| scale a bound by `B` | `Nat.mul_le_mul_right B h` | R11 |
| `x / B = ℓ` → two inequalities | `rw [Nat.div_eq_iff hB]` | R12 |
| linear arithmetic, products as unknowns | `omega` | R13 |
| count an interval | `rw [Nat.card_Icc]` | R14 |
| distribute `(n + 1 - m) * B` | `rw [Nat.sub_mul, Nat.add_mul]` | R15, R16 |
| `(x + B * z) / B` → `x / B + z` | `rw [Nat.add_mul_div_left _ _ hB]` | R17 |
| use `B ∣ a` | `obtain ⟨p, rfl⟩ := ha` | R18 |
| case `m = 0` / `m = n + 1` | `rcases m with _ \| n` | R19 |
| `B * m / B` → `m` (once per quotient) | `rw [Nat.mul_div_cancel_left m hB]` | R20 |
| `0 < B * m` | `Nat.mul_pos hB hm` | R21 |
| expand `B * (n + 1)`, `B * (p + n)` | `rw [Nat.mul_add_one, Nat.mul_add]` | R22, R23 |
| `x / B` → `0` when `x < B` | `rw [Nat.div_eq_of_lt h]` | R24 |
| see the state | infoview | |
