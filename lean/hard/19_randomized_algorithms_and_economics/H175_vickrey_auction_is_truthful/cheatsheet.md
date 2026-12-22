# H175 · Vickrey auction with n bidders: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033. E159 (the second-price auction with two bidders) is a good
warm-up. **New here:** the maximum of a function over a finite set (`Finset.sup`), functions changed at
one point (`Function.update`), choosing a largest or smallest element of a finite set, `∃!`, and these
conventions:

- **Quasi-linear utility** is value minus price for the winner and `0` for everyone else.
- **Second price:** the winner pays the highest bid among the others, not his own bid. `price b i` is
  defined for every `i`, winner or not. A bidder without rivals has price `0`.
- **Dominant strategy:** bidding `v` is at least as good as any bid `x`, for every list `b` of bids of
  the others. The bid `b i` itself does not matter, because `Function.update` overwrites it.
- **Ties** go to the lowest index. That is why `Wins` has `<` for lower indices and `≤` for higher ones.
- **Types:** bids and values are in `ℕ` (cents), utility is in `ℤ`, so an overpaying winner has a
  negative utility.

**Holes:** in the two spec theorems, replace `sorry` with `by`, and write the tactics indented below it.
The milestones already have their `by`. They are optional: change or delete them if your plan differs.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`). The step changes only the part inside `P (…)`. In
  entries that act on a hypothesis, the goal is a plain `G : Prop`, because it does not change.
- `{ι : Type}` is any type, for you `Fin n`. `[DecidableEq ι]` means that equality on `ι` can be
  computed; `Fin n` qualifies.
- An entry whose lemma is a *term* is shown as `have hne := …`. You can also put the term directly
  where it is needed, as in `rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Finset.univ` | the finite set of all elements of `Fin n` |
| `Finset.univ.erase i` | all elements except `i` |
| `s.sup f` | the maximum of `f` over the finite set `s`; `0` if `s` is empty |
| `Function.update b i x` | the function that is `x` at `i` and `b j` at every other `j` |
| `Function.update b i x j` | that function applied to `j` |
| `∀ j < i, b j < x` | short for `∀ j, j < i → b j < x` |
| `↑v - ↑(price b i)` | a subtraction in `ℤ`; `↑` casts a natural number into `ℤ` |
| `{j \| ∀ (k : Fin n), b k ≤ b j}` | the finite set `Finset.univ.filter fun j => ∀ k, b k ≤ b j` |
| `id w ≤ id x'` | the same as `w ≤ x'`; `id` is the identity function |
| `(fun i => Wins b i) y` | the same as `Wins b y`; it disappears after `intro` |
| `x'`, `left✝` | a bound variable with a prime; a hypothesis whose name you cannot type |

---

## Part 1 · `price_update`

Statement: `price (Function.update b i x) i = price b i`. Your own bid does not change the price you
face. Both sides are maxima over the same set, and the two functions agree on that set.

**R1 · `unfold D`** changes the **goal**: the defined name `D` is replaced by its body, everywhere.
Placeholders: `(a c : ℕ)`; the guide's own definition is `def bump (a c : ℕ) : ℕ := min a c + 1`.

| Before | After |
|---|---|
| `⊢ P (bump a c)` | `⊢ P (min a c + 1)` |

**R2 · `apply Finset.sup_congr rfl`** changes the **goal**: for two maxima to be equal, it is enough that
the functions agree on the set. The `rfl` says that both maxima run over the same set. Placeholders:
`{ι : Type} (s : Finset ι) (f g : ι → ℕ)`.

| Before | After |
|---|---|
| `⊢ s.sup f = s.sup g` | `⊢ ∀ a ∈ s, f a = g a` |

It also works when the goal shows a name you defined for `s.sup f`, such as `price b i`. So `unfold price`
(R1) is optional here; it only makes the two maxima visible.

**R3 · `intro j hj`** changes the **goal and the context**: the variable of a `∀` and its hypothesis move
into the context, under the names you give. Placeholders: `{ι : Type} (A B : ι → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (j : ι), A j → B j` | `j : ι, hj : A j ⊢ B j` |

**R4 · `Finset.ne_of_mem_erase hj`** adds to the **context**: an element of `s.erase i` is not `i`.
Placeholders: `{ι : Type} [DecidableEq ι] (s : Finset ι) (i j : ι)`; the step is
`have hne := Finset.ne_of_mem_erase hj`.

| Before | After |
|---|---|
| `hj : j ∈ s.erase i ⊢ G` | `hj : j ∈ s.erase i, hne : j ≠ i ⊢ G` |

**R5 · `rw [Function.update_of_ne hne]`** changes the **goal**: away from `i`, the updated function is the
old one. The hypothesis must read `j ≠ i`, with the point you look at on the left. Placeholders:
`{ι : Type} [DecidableEq ι] (f : ι → ℕ) (i j : ι) (x : ℕ) (hne : j ≠ i)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f i x j)` | `⊢ P (f j)` |

`rw` tries `rfl` at the end, so it closes the goal by itself when both sides have become equal.

**W1: the same argument for a sum.** The sum over everyone but `i` ignores a change at `i`. Its first step
is `apply Finset.sum_congr rfl`, the twin of R2; then R3, R4 and R5.

| After | State |
|---|---|
| the start | `⊢ ∑ j ∈ Finset.univ.erase i, Function.update f i x j = ∑ j ∈ Finset.univ.erase i, f j` |
| `sum_congr`, R3 | `j : Fin n, hj : j ∈ Finset.univ.erase i ⊢ Function.update f i x j = f j` |

---

## Part 2 · `wins_iff_threshold`

Statement: bidder `i` wins with the bid `x` exactly when every lower-numbered bid is `< x` and every
higher-numbered bid is `≤ x`. The right side mentions `b` only at rivals. Start with R1.

**R6 · `rw [Function.update_self]`** changes the **goal**: at `i` itself the updated function has the new
value. It rewrites all copies at once. Placeholders: as in R5.

| Before | After |
|---|---|
| `⊢ P (Function.update f i x i)` | `⊢ P x` |

**R7 · `refine and_congr ?_ ?_`** changes the **goal list**: two `∧` are equivalent when their first parts
are and their second parts are. Placeholders: `(A B C D : Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ B ↔ C ∧ D` | `⊢ A ↔ C`, `⊢ B ↔ D` |

**R8 · `refine forall₂_congr fun j hj => ?_`** changes the **goal and the context**: when both sides start
with the same `∀ j` and the same hypothesis, fix both and compare what is left. Placeholders:
`{ι : Type} (A B C : ι → Prop)`.

| Before | After |
|---|---|
| `⊢ (∀ (j : ι), A j → B j) ↔ ∀ (j : ι), A j → C j` | `j : ι, hj : A j ⊢ B j ↔ C j` |

**R9 · `hj.ne`, `hj.ne'`** add to the **context**: from `<` you get `≠`. Without the prime the smaller side
stays on the left; the prime swaps the sides. Placeholders: `{n : ℕ} (i j : Fin n)`; the steps are
`have h1 := hj.ne` and `have h2 := hj.ne'`.

| Before | After |
|---|---|
| `hj : j < i ⊢ G` | `hj : j < i, h1 : j ≠ i, h2 : i ≠ j ⊢ G` |

---

## Part 3 · `lose_means_high_rival`

Statement: if the bid `v` loses, then `v ≤ price b i`. Contrapositive: if every rival bids less than `v`,
then `v` wins.

**R10 · `by_contra hc`** changes the **goal and the context**: the negation of the goal becomes a
hypothesis, and the goal becomes `False`. Placeholders: `(a c : ℕ)`.

| Before | After |
|---|---|
| `⊢ a ≤ c` | `hc : ¬a ≤ c ⊢ False` |

**R11 · `apply h`** with `h : ¬A` changes the **goal**: `¬A` means `A → False`, so to reach `False` it is
enough to prove `A`. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `h : ¬A ⊢ False` | `h : ¬A ⊢ A` |

**R12 · `rw [e]`, `rw [e] at h`** with `e : A ↔ B` change the **goal** or the **context**: `A` is replaced
by `B`. A theorem that states an `↔`, such as milestone 2, can be used in this way. Placeholders:
`(A B G : Prop)`.

| Step | Before | After |
|---|---|---|
| `rw [e]` | `e : A ↔ B ⊢ A` | `e : A ↔ B ⊢ B` |
| `rw [e] at h` | `e : A ↔ B, h : A ⊢ G` | `e : A ↔ B, h : B ⊢ G` |

**R13 · `Finset.le_sup hj`** adds to the **context**: each value is at most the maximum. State the type in
the `have`; Lean needs it to know which function `f` you mean. The type may use a name you defined for
`s.sup f`. Placeholders: `{ι : Type} (s : Finset ι) (f : ι → ℕ) (j : ι)`; the step is
`have hle : f j ≤ s.sup f := Finset.le_sup hj`.

| Before | After |
|---|---|
| `hj : j ∈ s ⊢ G` | `hj : j ∈ s, hle : f j ≤ s.sup f ⊢ G` |

**R14 · `Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩`** adds to the **context**: a membership in
`Finset.univ.erase i`. The lemma is `a ∈ s.erase b ↔ a ≠ b ∧ a ∈ s`; `.mpr` uses it from right to left, and
`Finset.mem_univ j` proves `j ∈ Finset.univ`. Placeholders: `{n : ℕ} (i j : Fin n)`; the step is
`have hmem := …`.

| Before | After |
|---|---|
| `hj : j ≠ i ⊢ G` | `hj : j ≠ i, hmem : j ∈ Finset.univ.erase i ⊢ G` |

**R15 · `omega`** **closes** a goal that follows from the context by linear arithmetic over `ℕ` and `ℤ`,
casts `ℕ → ℤ` included. It also reads `<`, `≤` and `=` between elements of `Fin n`. It treats a term such as
`price b i` as an unknown number. It uses `¬a ≤ p`, but skips statements that are not arithmetic, such as
`Wins …` or a `∀`. Placeholders: `(a c p : ℕ)`, and `{n : ℕ} (i j : Fin n)` in the last row.

| Goal | Closed by |
|---|---|
| `hc : ¬a ≤ p, hle : c ≤ p ⊢ c < a` | `omega` |
| `h1 : a ≤ p ⊢ ↑a - ↑p ≤ 0` | `omega` |
| `hj : j < i, hle : i ≤ j ⊢ False` | `omega` |

**R16 · `refine ⟨fun j hj => ?_, fun j hj => ?_⟩`** changes the **goal list and the context**: it splits an
`∧` of two `∀` and names the variables in one step. A part you can prove at once may replace a `?_`.
Placeholders: `{ι : Type} (A B C D : ι → Prop)`.

| Before | After |
|---|---|
| `⊢ (∀ (j : ι), A j → B j) ∧ ∀ (j : ι), C j → D j` | `j : ι, hj : A j ⊢ B j`, `j : ι, hj : C j ⊢ D j` |

It also works when the goal is a defined name such as `Wins b w`, without `unfold`.

**R17 · `h.le`** adds to the **context**: `<` gives `≤`. For a compound term use parentheses, as in
`(key j hj).le`. Placeholders: `(a c : ℕ)`; the step is `have hle := h.le`.

| Before | After |
|---|---|
| `h : a < c ⊢ G` | `h : a < c, hle : a ≤ c ⊢ G` |

**W2: from a failed `∀` to a large maximum.** `h : ¬∀ j ∈ s, f j ≤ c`, and the goal is `c < s.sup f`.
R10, R11, R3, R13, then R15:

| After | State |
|---|---|
| R10 | `h : ¬∀ j ∈ s, f j ≤ c, hc : ¬c < s.sup f ⊢ False` |
| R11 | `hc : ¬c < s.sup f ⊢ ∀ j ∈ s, f j ≤ c` |
| R3, R13 | `hc : ¬c < s.sup f, j : ι, hj : j ∈ s, hle : f j ≤ s.sup f ⊢ f j ≤ c` |

---

## Part 4 · `win_means_price_le`

Statement: if the bid `x` wins, then `price b i ≤ x`. No winner pays more than his bid. R3, R4, R12 and R17
are used again.

**R18 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: a hypothesis `A ∧ B` is replaced by its two parts.
On an `∃` it gives the witness and its properties. Placeholders: `(A B : Prop)`, and `{ι : Type}
(A B : ι → Prop)` in the second row.

| Step | Before | After |
|---|---|---|
| `obtain ⟨h1, h2⟩ := h` | `h : A ∧ B ⊢ G` | `h1 : A, h2 : B ⊢ G` |
| `obtain ⟨w, h1, h2⟩ := h` | `h : ∃ w, A w ∧ B w ⊢ G` | `w : ι, h1 : A w, h2 : B w ⊢ G` |

**R19 · `apply Finset.sup_le`** changes the **goal**: a maximum is at most `c` when every value is. It also
works when the goal shows a name you defined for `s.sup f`, such as `price b i`. Placeholders:
`{ι : Type} (s : Finset ι) (f : ι → ℕ) (c : ℕ)`.

| Before | After |
|---|---|
| `⊢ s.sup f ≤ c` | `⊢ ∀ b ∈ s, f b ≤ c` |

The `b` in the new goal is only a bound variable that Lean names, as is `a` in R2; `intro j hj` renames it.

**R20 · `rcases lt_or_gt_of_ne hne with hlt | hgt`** changes the **goal list and the context**: two different
elements are ordered one way or the other. Placeholders: `{n : ℕ} (i j : Fin n) (hne : j ≠ i)`.

| Before | After |
|---|---|
| `hne : j ≠ i ⊢ G` | `hlt : j < i ⊢ G`, `hgt : i < j ⊢ G` |

---

## Part 5 · `truthful`

Statement: `util v (Function.update b i x) i ≤ util v (Function.update b i v) i`. With the value `v`, the
bid `x` never earns more than the bid `v`. After R1 and two rewrites with milestone 1, both sides contain
the same number `↑v - ↑(price b i)`, and the bids decide only which `if` branch is taken.

**R21 · `split_ifs with hp hq hq`** changes the **goal list and the context**: each `if` is replaced by one
of its values, and the condition or its negation is added. Two `if`s give four goals. Names are handed out
in goal order: `hp` for the first condition, then `hq` for the second one, once where `p` holds and once
where it fails. Placeholders: `(p q : Prop) [Decidable p] [Decidable q] (s t : ℤ)`.

| Before | After |
|---|---|
| `⊢ (if p then s else 0) ≤ if q then t else 0` | `hp : p, hq : q ⊢ s ≤ t`, `hp : p, hq : ¬q ⊢ s ≤ 0`, `hp : ¬p, hq : q ⊢ 0 ≤ t`, `hp : ¬p, hq : ¬q ⊢ 0 ≤ 0` |

**W3: an `if` with a cast subtraction.** A late fee `c` is taken off a deposit `a`, and
`hfee : late → c ≤ a`. Split (R21), add the fact that fits the case with `have`, then R15:

| After | State |
|---|---|
| the start | `⊢ 0 ≤ if late then ↑a - ↑c else ↑a` |
| R21, first goal | `hl : late ⊢ 0 ≤ ↑a - ↑c` |
| `have h1 := hfee hl` | `hl : late, h1 : c ≤ a ⊢ 0 ≤ ↑a - ↑c` |

---

## Part 6 · `exists_first_max`

Statement: among the bidders whose bid is maximal, there is one with the lowest index. First show that some
bidder has a maximal bid, then take the smallest element of the set of all such bidders.

**R22 · `Finset.exists_max_image s f hs`** adds to the **context** an element `m` of `s` where `f` is
largest. `hs : s.Nonempty` is required, and `⟨a, ha⟩` with `ha : a ∈ s` proves it. For `Finset.univ` over
`Fin n` with `[NeZero n]`, the element `0` exists: `⟨0, Finset.mem_univ 0⟩`. Placeholders:
`{ι : Type} (s : Finset ι) (f : ι → ℕ)`; the step is
`obtain ⟨m, hms, hm⟩ := Finset.exists_max_image s f hs`.

| Before | After |
|---|---|
| `hs : s.Nonempty ⊢ G` | `hs : s.Nonempty, m : ι, hms : m ∈ s, hm : ∀ x' ∈ s, f x' ≤ f m ⊢ G` |

**R23 · `Finset.exists_min_image s id hs`** adds to the **context** the smallest element of `s`: it is R22
for a minimum, with the identity function `id`. Write `_` for `s` when `hs` already determines it.
Placeholders: `{n : ℕ} (s : Finset (Fin n))`; the step is
`obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image s id hs`.

| Before | After |
|---|---|
| `hs : s.Nonempty ⊢ G` | `hs : s.Nonempty, w : Fin n, hw : w ∈ s, hmin : ∀ x' ∈ s, id w ≤ id x' ⊢ G` |

`exact hmin j hj` proves `w ≤ j`, because `id w` and `w` are equal by computation.

**R24 · `Finset.mem_filter`** says `x ∈ s.filter p ↔ x ∈ s ∧ p x`. `.mpr ⟨hx, hp⟩` builds a membership, and
`(Finset.mem_filter.mp hw).2` reads the property out of one. Both add to the **context** when used with
`have`. Placeholders: `{ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (x : ι)`. Lean prints
`s.filter p` as `{x ∈ s | p x}`.

| Step | Before | After |
|---|---|---|
| `have hmem := Finset.mem_filter.mpr ⟨hx, hp⟩` | `hx : x ∈ s, hp : p x ⊢ G` | `hx : x ∈ s, hp : p x, hmem : x ∈ Finset.filter p s ⊢ G` |
| `have h1 := (Finset.mem_filter.mp hw).2` | `hw : x ∈ Finset.filter p s ⊢ G` | `hw : x ∈ Finset.filter p s, h1 : p x ⊢ G` |

---

## Part 7 · `unique_winner`

Statement: `∃! i, Wins b i`. Every auction with at least one bidder has exactly one winner. This also shows
that `Wins` can be satisfied, so `truthful` is not a statement about winners that never exist.

**R25 · `refine ⟨w, hw, ?_⟩`** on `∃!` changes the **goal**: `∃! i, A i` needs a witness `w`, a proof of
`A w`, and a proof that every `y` with `A y` equals `w`. The last one stays as the goal. Placeholders:
`{ι : Type} (A : ι → Prop) (w : ι)`.

| Before | After |
|---|---|
| `hw : A w ⊢ ∃! i, A i` | `hw : A w ⊢ ∀ (y : ι), (fun i => A i) y → y = w` |

**R26 · `rcases lt_trichotomy y w with h | h | h`** changes the **goal list and the context**: one goal each
for `<`, `=` and `>`. Placeholders: `{n : ℕ} (y w : Fin n)`.

| Before | After |
|---|---|
| `⊢ G` | `h : y < w ⊢ G`, `h : y = w ⊢ G`, `h : w < y ⊢ G` |

**R27 · `h.1 j`, `h.2 j`** add to the **context**: when `h` is a defined name for `A ∧ B`, `h.1` and `h.2`
are its parts, and you can apply them to values and hypotheses. No `unfold` is needed. Placeholders:
`{ι : Type} (f g : ι → ℕ) (c : ℕ) (j : ι)`; the guide's own definition is
`Separates f g c := (∀ j, f j < c) ∧ ∀ j, c ≤ g j`, and the steps are `have h1 := h.1 j` and
`have h2 := h.2 j`.

| Before | After |
|---|---|
| `h : Separates f g c ⊢ G` | `h : Separates f g c, h1 : f j < c, h2 : c ≤ g j ⊢ G` |

If a part also has a hypothesis, as in `∀ j, j < i → …`, pass its proof next: `h.1 j hj`.

**W4: exactly one nearest shop.** `d j` is the distance to shop `j`, and all distances differ
(`hd : ∀ i j, d i = d j → i = j`). Existence comes from `Finset.exists_min_image`, then R25, R3, and each
of the two shops used against the other. R15 turns the two comparisons into `d y = d w`, which `hd` needs:

| After | State |
|---|---|
| existence | `w : Fin n, hw : ∀ x' ∈ Finset.univ, d w ≤ d x' ⊢ ∃! i, ∀ (j : Fin n), d i ≤ d j` |
| R25, R3 | `y : Fin n, hy : ∀ (j : Fin n), d y ≤ d j ⊢ y = w` |
| both comparisons | `h1 : d y ≤ d w, h2 : d w ≤ d y ⊢ y = w` |

---

## Traps

- **`hj.ne` or `hj.ne'`.** `Function.update_of_ne` wants `j ≠ i`. With `hj : i < j`, `hj.ne` is `i ≠ j`, and
  `rw` reports "Did not find an occurrence of the pattern `Function.update ?f j ?v i`". Use `hj.ne'`.
- **`unfold price`, not `rw [price]`.** `rw [price]` unfolds only the first form it finds and leaves
  `… = price b i` on the right.
- **`rw` rewrites one instance.** Milestone 1 is needed at the bid `x` and at the bid `v`. One
  `rw [price_update]` fixes only the first, so write it twice.
- **State the type of `Finset.le_sup`.** `have hle := Finset.le_sup hmem` fails with "typeclass instance
  problem is stuck", because Lean cannot guess the function.
- **`omega` does not look inside definitions.** If `hle` says `b j ≤ (Finset.univ.erase i).sup b` and `hc`
  speaks about `price b i`, `omega` sees two unrelated numbers and fails. State `hle` with `price b i`; Lean
  accepts the same proof.
- **`split_ifs` needs visible `if`s.** Before `unfold util` it fails with "no if-then-else conditions to
  split".
- **`omega` ignores `Wins …`.** In the two mixed goals it fails until you add what winning or losing with
  `v` says about the price.
- **Which bid goes into the milestone?** In both mixed goals you compare the price with the *value* `v`, so
  use the hypothesis about the bid `v`. The one about `x` compares the price with `x`, which does not help.
- **One-shot automation.** `simp`, `aesop`, `grind`, `omega`, `exact?` and `try?` all fail on both spec
  theorems, so expect to do the case analysis yourself.
- **Trying an example.** Outside the SPEC regions you can write `#eval price ![3, 7, 7, 2] 1`, which prints
  `7`. Here `![3, 7, 7, 2]` is the function `Fin 4 → ℕ` with these values at `0`, `1`, `2` and `3`. In that
  auction `decide (Wins ![3, 7, 7, 2] i)` is `true` only for `i = 1`: the tie goes to the lower index.
  Delete the line afterwards.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| replace a name by its body | `unfold D` | R1 |
| equal maxima over the same set | `apply Finset.sup_congr rfl` | R2 |
| name a variable and its hypothesis | `intro j hj` | R3 |
| `j ∈ s.erase i` gives `j ≠ i` | `Finset.ne_of_mem_erase hj` | R4 |
| an update read elsewhere / at `i` | `rw [Function.update_of_ne hne]` / `rw [Function.update_self]` | R5, R6 |
| `A ∧ B ↔ C ∧ D` | `refine and_congr ?_ ?_` | R7 |
| `↔` under the same `∀ j` and hypothesis | `refine forall₂_congr fun j hj => ?_` | R8 |
| `<` gives `≠` / `≤` | `hj.ne`, `hj.ne'` / `hj.le` | R9, R17 |
| proof by contradiction | `by_contra hc`, then `apply h` | R10, R11 |
| use an `↔` | `rw [e]`, `rw [e] at h` | R12 |
| one value ≤ the maximum | `have hle : f j ≤ s.sup f := Finset.le_sup hj` | R13 |
| `j ≠ i` gives `j ∈ Finset.univ.erase i` | `Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩` | R14 |
| linear arithmetic in `ℕ`, `ℤ`, `Fin n` | `omega` | R15 |
| split `(∀ …) ∧ ∀ …` | `refine ⟨fun j hj => ?_, fun j hj => ?_⟩` | R16 |
| take an `∧` or `∃` apart | `obtain ⟨h1, h2⟩ := h` | R18 |
| the maximum ≤ a bound | `apply Finset.sup_le` | R19 |
| `j ≠ i`: below or above | `rcases lt_or_gt_of_ne hne with hlt \| hgt` | R20 |
| two `if`s | `split_ifs with hp hq hq` | R21 |
| a largest value / a smallest element | `Finset.exists_max_image s f hs` / `Finset.exists_min_image s id hs` | R22, R23 |
| membership in a filter | `Finset.mem_filter.mpr ⟨hx, hp⟩`, `(Finset.mem_filter.mp hw).2` | R24 |
| exactly one | `refine ⟨w, hw, ?_⟩` | R25 |
| compare two indices | `rcases lt_trichotomy y w with h \| h \| h` | R26 |
| use one part of a defined `∧` | `h.1 j hj`, `h.2 j hj` | R27 |
