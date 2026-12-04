# M321 · Tiled matmul: traffic, reuse and the best tile: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and M313's floor division (`x / b`, `Nat.div_eq_iff`,
`omega` with products as unknowns), which R12 and R13 repeat. **New here:** finite sets of pairs and
triples (`×ˢ`, `Finset.filter`, `Finset.range`, `{a}`), sums over a `Finset` (`∑ I ∈ s, f I`) and
their closed forms, set equality by membership of a triple, and comparing quotients with different
divisors (`Nat.div_le_div_left`).

**The model (topic 21's ideal-cache model, specialised to matrix multiply).** `C = A * B` for n × n
matrices. Positions are pairs (row, column) of naturals below `n`. A tile size `b` with `0 < b` and
`b ∣ n` cuts each matrix into `q = n / b` tiles per side; `tile b I J` is the set of the `b * b`
positions in tile-row `I` and tile-column `J`, that is rows `I * b … I * b + b - 1` and columns
`J * b … J * b + b - 1`. The **output-stationary schedule** keeps one C-tile on chip: for each output
tile `(I, J)`, and for each `K < q`, it loads A-tile `(I, K)` and B-tile `(K, J)` from slow memory and
accumulates their product into the C-tile; after the `K` loop it stores the C-tile once. `traffic n b`
counts the words moved (each word loaded or stored counts 1; nothing else is counted). `steps n b`
is the set of inner-loop iterations `(I, J, K)`, and `loadsA n b i k` counts those that load A's
element `(i, k)`. The schedule needs three tiles on chip at once, `3 * b ^ 2` words, so `Fits n M b`
says `b` is a usable tile size for an SRAM of `M` words.

What the three parts mean. The multiply does `2 * n ^ 3` flops (one multiply and one add per triple
`(i, j, k)`). Part 1 gives `traffic = 2 * n ^ 3 / b + n ^ 2` words, so the **arithmetic intensity**
(flops per word moved) is `2 * n ^ 3 / traffic = 2 * b * n / (2 * n + b)`, which grows with `b` and is
close to `b` for `b ≪ n`. Part 2 is the reason: element `(i, k)` of A is used `n` times (once per
output column `j`) but loaded only `n / b` times, so each load serves `b` multiply-adds. Part 3: the
largest tile that fits in SRAM moves the fewest words. This is the traffic of one fixed schedule, not
a lower bound over all schedules (the Hong–Kung bound is not proved here).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `simp only`, `have` or `obtain`. It says what
changes (**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows
the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`, or `P : Prop → Prop` when the part that changes is
  a statement). The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- `G` with `g : T → G` is an arbitrary goal: those entries add a fact `h : T` to the context and leave
  the goal alone.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as
  `[DecidablePred p]` is a requirement (a *type class*); each entry says what meets it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Finset (ℕ × ℕ)` | a finite set of pairs of naturals: here, matrix positions (row, column) |
| `s ×ˢ t` | the product set `{(x, y) \| x ∈ s, y ∈ t}` |
| `(I, J, K)`, `ℕ × ℕ × ℕ` | a triple; it is the pair `(I, (J, K))`, since `×` nests to the right |
| `t.1`, `t.2.2` | the first and the third component of a triple `t = (I, J, K)` |
| `Finset.range m` | `{0, 1, …, m - 1}` |
| `Finset.Ico a b` | `{a, a+1, …, b-1}`: closed at the left end, open at the right |
| `{a}` | the one-element set |
| `∑ I ∈ s, f I` | the sum of `f I` over `I ∈ s` |
| `∑ _x ∈ s, c` | a sum whose terms do not depend on the index |
| `m • c` | `c` added `m` times (`smul`); on `ℕ` it is `m * c` (R7) |
| `{t ∈ s \| p t}` | `s.filter p`, the members of `s` that satisfy `p` (printed so when `p` is a `fun`) |
| `Finset.filter p s` | the same set, printed so when `p` is a name: predicate first, then the set |
| `s.card` | the number of elements of `s` |
| `b ∣ n` | `b` divides `n`: `∃ q, n = b * q` (typed `\mid`) |
| `x / b` | floor division on `ℕ`; `x / b * b` is `(x / b) * b` |
| `n ^ 3` | `n * n * n` |

---

## Part 1 · `traffic_mul`

Statement: for `0 < b` with `b ∣ n`, `traffic n b * b = 2 * n ^ 3 + n ^ 2 * b`. Write `n = b * q`.
Every tile has `b * b` words. The schedule has `q * q * q` steps, each loading `2 * (b * b)` words, and
`q * q` stores of `b * b` words. The statement is multiplied by `b` so that it needs no division.

**R1 · `obtain ⟨q, rfl⟩ := h`** with `h : b ∣ n` changes the **context**: `b ∣ n` unfolds to
`∃ q, n = b * q`, and `rfl` replaces `n` by `b * q` everywhere; `n` is gone afterwards.
Placeholders: `(b n : ℕ) (h : b ∣ n) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : b ∣ n ⊢ P n` | `q : ℕ ⊢ P (b * q)` |

**R2 · `Finset.card_product`** changes the **goal**: `(s ×ˢ t).card = s.card * t.card`. Placeholders:
`{α β : Type} (s : Finset α) (t : Finset β)`.

| Before | After |
|---|---|
| `⊢ P (s ×ˢ t).card` | `⊢ P (s.card * t.card)` |

**R3 · `Nat.card_Ico`** changes the **goal**: `(Finset.Ico a b).card = b - a`. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Finset.Ico a b).card` | `⊢ P (b - a)` |

**R4 · `Nat.add_sub_cancel_left`** changes the **goal**: `x + m - x = m`. After R3 a tile side is
`I * b + b - I * b`, and this makes it `b`. Placeholders: `(x m : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (x + m - x)` | `⊢ P m` |

**R5 · `Finset.sum_const`** changes the **goal**: a sum of a term that does not depend on the index is
`s.card • c`. Once the tile cards are `b * b`, every `∑` in `traffic` is of this kind, the innermost
first. Placeholders: `{ι : Type} (s : Finset ι) (c : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ _x ∈ s, c)` | `⊢ P (s.card • c)` |

**R6 · `Finset.card_range`** changes the **goal**: `(Finset.range m).card = m`. Placeholders: `(m : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Finset.range m).card` | `⊢ P m` |

**R7 · `smul_eq_mul`** changes the **goal**: `m • c = m * c`. Placeholders: `(m c : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (m • c)` | `⊢ P (m * c)` |

Give R2–R7 together with the definitions to one `simp only`; it rewrites inside the sums and applies
each lemma as often as it fits: `simp only [traffic, tile, Finset.card_product, Nat.card_Ico,
Nat.add_sub_cancel_left, Finset.sum_const, Finset.card_range, smul_eq_mul]`.

**R8 · `Nat.mul_div_cancel_left`** changes the **goal**: `0 < b → b * q / b = q`. Write
`rw [Nat.mul_div_cancel_left q hb]`; `rw` rewrites every copy of the same term `b * q / b` at once.
Placeholders: `(b q : ℕ) (hb : 0 < b)`.

| Before | After |
|---|---|
| `⊢ P (b * q / b)` | `⊢ P q` |

The goal is then an identity of commutative-ring expressions in `q` and `b`: `ring` (TACTIC_STATES,
"Closing") closes it.

**W1: Part 1's counting on a vector cut into segments.** The segments `Finset.Ico (I * b) (I * b + b)`,
`I < m / b`, of a vector of `m` words with `b ∣ m` hold `m` words in all: R1, `simp only` with R3–R7,
then R8 and `ring`. After the `simp only` and after R8:

```lean-goal
⊢ b * q / b * b = b * q
⊢ q * b = b * q
```

---

## Part 2 · `loadsA_eq`

Statement: for `0 < b`, `b ∣ n` and `i, k < n`, `loadsA n b i k = n / b`: the schedule loads each
element of A exactly `n / b` times. Element `(i, k)` lies in A-tile `(I, K)` exactly when
`I = i / b` and `K = k / b`, so the steps that load it are `(i / b, J, k / b)`, one for each `J < n / b`.
In Lean: prove that tile test once (`mem`), show the filtered set is the product
`{i / b} ×ˢ Finset.range (n / b) ×ˢ {k / b}` (`e`), and count the product.

### Proving a fact for every value; tile membership

**R9 · `intro x y`** changes the **goal and the context**: for a goal `∀ x y, Q x y` it names two
arbitrary values and leaves `Q x y` to prove. On `A → B` it moves `A` into the context. Use it to
prove a `have mem : ∀ I K, …` once and then use it at every `I` and `K`. Placeholders:
`(Q : ℕ → ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (x y : ℕ), Q x y` | `x y : ℕ ⊢ Q x y` |

**R10 · `Finset.mem_product`** changes the **goal**: `p ∈ s ×ˢ t ↔ p.1 ∈ s ∧ p.2 ∈ t`. For a pair
written out, `simp only` also reduces `(x, y).1` to `x`. Placeholders:
`{α β : Type} (s : Finset α) (t : Finset β) (x : α) (y : β)`.

| Before | After `simp only [Finset.mem_product]` |
|---|---|
| `⊢ P ((x, y) ∈ s ×ˢ t)` | `⊢ P (x ∈ s ∧ y ∈ t)` |

**R11 · `Finset.mem_Ico`** changes the **goal**: `x ∈ Finset.Ico a b ↔ a ≤ x ∧ x < b`. Placeholders:
`(a b x : ℕ)`.

| Before | After `simp only [Finset.mem_Ico]` |
|---|---|
| `⊢ P (x ∈ Finset.Ico a b)` | `⊢ P (a ≤ x ∧ x < b)` |

**R12 · `Nat.div_eq_iff`** changes the **goal**: `0 < b → (x / b = I ↔ I * b ≤ x ∧ x ≤ I * b + b - 1)`.
"`x` is in tile `I`" becomes two inequalities without division (M313's R12). In `mem` there are two
such equations, `i / b = I` and `k / b = K`, so write it twice: `rw [Nat.div_eq_iff hb,
Nat.div_eq_iff hb]`. Placeholders: `(x b I : ℕ) (hb : 0 < b)`.

| Before | After `rw [Nat.div_eq_iff hb]` |
|---|---|
| `⊢ P (x / b = I)` | `⊢ P (I * b ≤ x ∧ x ≤ I * b + b - 1)` |

**R13 · `omega`** **closes** goals of linear arithmetic over `ℕ` and `ℤ`, including `∧`, `∨`, `↔` and
`¬` between such facts, using the hypotheses in the context. A product of two variables (`I * b`) or a
quotient by a variable (`x / b`) is treated as one unknown number, the same unknown wherever it
appears written the same way. So it proves the tile test after R12, and the set equation in `e` once
`hI` and `hK` are in context. Example (its state is the `mem` goal after R12 for one index):

```lean-goal
⊢ I * b ≤ x ∧ x < I * b + b ↔ I * b ≤ x ∧ x ≤ I * b + b - 1
```

**R14 · `Nat.div_lt_div_of_lt_of_dvd`** adds to the **context**: `b ∣ n → x < n → x / b < n / b`. A
row below `n` lies in a tile-row below `n / b`. Placeholders: `(x n b : ℕ) (hbn : b ∣ n) (hx : x < n)`.

| Before | After `have h := Nat.div_lt_div_of_lt_of_dvd hbn hx` |
|---|---|
| `⊢ G` | `h : x / b < n / b ⊢ G` |

### Sets of triples: equality by membership

**R15 · `ext ⟨x, y, z⟩`** changes the **goal and the context**. It uses `Finset.ext`: two finite sets
are equal when they have the same members. The pattern takes the member apart into its three parts
(a triple is `(x, (y, z))`). Placeholders: `(s t : Finset (ℕ × ℕ × ℕ))`.

| Before | After |
|---|---|
| `⊢ s = t` | `x y z : ℕ ⊢ (x, y, z) ∈ s ↔ (x, y, z) ∈ t` |

**R16 · `Finset.mem_filter`** changes the **goal**: `a ∈ s.filter p ↔ a ∈ s ∧ p a`. Lean prints
`s.filter p` as `Finset.filter p s` (predicate first) when `p` is a name, as below, and as
`{t ∈ s | p t}` when `p` is a `fun`, as in `loadsA` and W3. Placeholders: `(s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]`
(`p` can be decided for each element, as `(i, k) ∈ tile …` can).

| Before | After `simp only [Finset.mem_filter]` |
|---|---|
| `⊢ P (a ∈ Finset.filter p s)` | `⊢ P (a ∈ s ∧ p a)` |

**R17 · `Finset.mem_range`** changes the **goal**: `x ∈ Finset.range m ↔ x < m`. Placeholders: `(x m : ℕ)`.

| Before | After `simp only [Finset.mem_range]` |
|---|---|
| `⊢ P (x ∈ Finset.range m)` | `⊢ P (x < m)` |

**R18 · `Finset.mem_singleton`** changes the **goal**: `x ∈ {a} ↔ x = a`. Placeholders: `(x a : ℕ)`.

| Before | After `simp only [Finset.mem_singleton]` |
|---|---|
| `⊢ P (x ∈ {a})` | `⊢ P (x = a)` |

In `e`, one call does it all, with your `mem` as a rewrite rule (it fires at `I := t.1`, `K := t.2.2`):
`simp only [steps, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
mem]`. `simp only [mem]` rewrites with an `↔` the same way it rewrites with `=`.

**R19 · `Finset.card_singleton`** changes the **goal**: `({a} : Finset α).card = 1`. Placeholders:
`{α : Type} (a : α)`.

| Before | After |
|---|---|
| `⊢ P {a}.card` | `⊢ P 1` |

After `rw [loadsA, e]` the goal is the card of the product; R2 twice (the product nests:
`{i / b} ×ˢ (Finset.range (n / b) ×ˢ {k / b})`), R19 twice and R6 leave `1 * (n / b * 1) = n / b`,
which R13 closes.

**W2: the 1-D tile test, R11, R12, then R13.** A segment `Finset.Ico (I * b) (I * b + b)` holds `x`
exactly when `x / b = I`. After R11 and after R12:

```lean-goal
⊢ I * b ≤ x ∧ x < I * b + b ↔ x / b = I
⊢ I * b ≤ x ∧ x < I * b + b ↔ I * b ≤ x ∧ x ≤ I * b + b - 1
```

**W3: a filtered grid is a product.** `{t ∈ Finset.range 4 ×ˢ Finset.range 3 | t.1 = 2}` is
`{2} ×ˢ Finset.range 3`, so its card is `3`. Set equation by `ext ⟨x, y⟩` (R15 on pairs), then
`simp only` with R16, R10, R17, R18, then R13. Then a set `s` with `e : s = {2} ×ˢ Finset.range 3`
is counted by `rw [e]`, R2, R19, R6. After `ext`, after the `simp only`, and after `rw [e]`:

```lean-goal
⊢ (x, y) ∈ {t ∈ Finset.range 4 ×ˢ Finset.range 3 | t.1 = 2} ↔ (x, y) ∈ {2} ×ˢ Finset.range 3
⊢ (x < 4 ∧ y < 3) ∧ x = 2 ↔ x = 2 ∧ y < 3
⊢ ({2} ×ˢ Finset.range 3).card = 3
```

---

## Part 3 · `largest_tile_best`

Statement: if `b` fits (`Fits n M b`) and every tile size that fits is at most `b` (`hmax`), then
`traffic n b ≤ traffic n c` for every `c` that fits. Plan: Part 1 divided back by `d` gives
`traffic n d = 2 * n ^ 3 / d + n ^ 2` for every usable `d`; the `n ^ 2` term (the stores of C) does
not depend on `d`, and `2 * n ^ 3 / d` shrinks as `d` grows. `hmax` on `c` gives `c ≤ b`.

**R20 · `obtain ⟨h1, h2, -⟩ := h`** changes the **context**: `h`, an `∧` of three facts, is replaced
by its parts. It sees through a definition whose body is an `∧` (like `Fits`), and `-` drops a part
you do not need (the SRAM bound is used only through `hmax`). Placeholders: a definition
`Usable d m := 0 < d ∧ d ∣ m ∧ d ≤ 8`, `(d m : ℕ) (h : Usable d m)`.

| Before | After |
|---|---|
| `h : Usable d m ⊢ G` | `h1 : 0 < d, h2 : d ∣ m ⊢ G` |

Use `hmax c hc` **before** taking `hc` apart, or rebuild it with `⟨hc0, hcn, hcM⟩`.

**R21 · `Nat.eq_div_of_mul_eq_left`** adds to the **context**: `d ≠ 0 → T * d = N → T = N / d`. It
divides a multiplied-out equation back. Part 1 at `d` is such an equation; its `d ≠ 0` is
`(by omega)` from `0 < d`. Placeholders: `(T N d : ℕ) (hd : 0 < d) (hT : T * d = N)`.

| Before | After `have h := Nat.eq_div_of_mul_eq_left (by omega) hT` |
|---|---|
| `⊢ G` | `h : T = N / d ⊢ G` |

**R22 · `Nat.add_mul_div_right`** changes a **hypothesis**: `0 < d → (x + y * d) / d = x / d + y`. The
part that is a multiple of `d` comes out of the quotient. `rw [lemma] at h` rewrites `h` instead of
the goal. The product must be written `y * d`, as Part 1 writes `n ^ 2 * b`. Write
`rw [Nat.add_mul_div_right _ _ hd] at h`. Placeholders: `(x y d T : ℕ) (hd : 0 < d)`.

| Before | After |
|---|---|
| `h : T = (x + y * d) / d ⊢ G` | `h : T = x / d + y ⊢ G` |

**R23 · `Nat.div_le_div_left`** adds to the **context**: `c ≤ d → 0 < c → a / d ≤ a / c`. A larger
divisor gives a smaller quotient. Name the numerator, `Nat.div_le_div_left (a := 2 * n ^ 3) hle hc0`:
the two hypotheses do not mention it, so Lean cannot infer it. Placeholders: `(a c d : ℕ) (hcd : c ≤ d) (hc : 0 < c)`.

| Before | After `have h := Nat.div_le_div_left (a := a) hcd hc` |
|---|---|
| `⊢ G` | `h : a / d ≤ a / c ⊢ G` |

R13 then closes the goal: `2 * n ^ 3 / b` and `2 * n ^ 3 / c` are two unknowns to it, and `h` orders
them.

**W4: a cost `60 / d + 7`.** From `hT : T * d = 60 + 7 * d`, R21 then R22 give `T = 60 / d + 7`; and
for `c ≤ d`, R23 with `(a := 60)` then R13 give `60 / d + 7 ≤ 60 / c + 7`. The two goals (R21, R22
and R23 change only the context: `h` goes from `T = (60 + 7 * d) / d` to `T = 60 / d + 7`, then
`h : 60 / d ≤ 60 / c` appears):

```lean-goal
⊢ T = 60 / d + 7
⊢ 60 / d + 7 ≤ 60 / c + 7
```

---

## Traps

- `Finset.sum_const` (R5) fires only on a sum whose term does not mention the index. In `traffic` the
  terms mention `I`, `J`, `K` until the tile cards are rewritten to `b * b`; give all the lemmas to one
  `simp only` so it works from the inside out.
- After `obtain ⟨q, rfl⟩ := hbn` the name `n` is gone and the goal says `b * q`; every `n / b` is now
  `b * q / b` (R8).
- A triple `(I, J, K)` is `(I, (J, K))`: its third component is `t.2.2`, and a product of three sets
  `s ×ˢ t ×ˢ u` is `s ×ˢ (t ×ˢ u)`, so `Finset.card_product` is needed twice.
- `Finset.mem_singleton` gives `I = i / b`, while `mem` gives `i / b = I`. They are different
  statements to `simp`, but `omega` treats both as the same equation between unknowns.
- `Nat.div_eq_iff` (R12) needs `0 < b`; with `b = 0` every `x / 0` is `0`.
- `hmax` needs a whole `Fits n M c`: use it before you take `hc` apart with `-`.
- `Nat.div_le_div_left` has its numerator implicit, and nothing in `hle hc0` fixes it: without
  `(a := …)` the `have` fails with "don't know how to synthesize implicit argument `a`".
- ℕ division: `(2 * n ^ 3 + n ^ 2 * d) / d = 2 * n ^ 3 / d + n ^ 2` holds because the second term is
  a multiple of `d` (R22), not because `/` distributes over `+` in general (it does not on `ℕ`).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use `b ∣ n` | `obtain ⟨q, rfl⟩ := hbn` | R1 |
| count tiles and sums | `simp only [traffic, tile, Finset.card_product, Nat.card_Ico, Nat.add_sub_cancel_left, Finset.sum_const, Finset.card_range, smul_eq_mul]` | R2–R7 |
| `b * q / b` → `q` (every copy) | `rw [Nat.mul_div_cancel_left q hb]` | R8 |
| ring identity | `ring` | TACTIC_STATES |
| prove a fact for all `I K` | `have mem : ∀ I K, … := by intro I K; …` | R9 |
| pair / interval membership | `simp only [Finset.mem_product, Finset.mem_Ico]` | R10, R11 |
| `x / b = I` → two bounds | `rw [Nat.div_eq_iff hb]` | R12 |
| linear arithmetic, `↔` included | `omega` | R13 |
| `x < n` → `x / b < n / b` | `Nat.div_lt_div_of_lt_of_dvd hbn hx` | R14 |
| set of triples equation | `ext ⟨I, J, K⟩` | R15 |
| filter / range / singleton membership | `simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]` | R16–R18 |
| `{a}.card` → `1` | `rw [Finset.card_singleton]` | R19 |
| take `Fits` apart | `obtain ⟨h0, hd, -⟩ := h` | R20 |
| `T * d = N` → `T = N / d` | `Nat.eq_div_of_mul_eq_left (by omega) hT` | R21 |
| `(x + y * d) / d` → `x / d + y` in `h` | `rw [Nat.add_mul_div_right _ _ hd] at h` | R22 |
| bigger divisor, smaller quotient | `Nat.div_le_div_left (a := a) hcd hc` | R23 |
| see the state | infoview | |
