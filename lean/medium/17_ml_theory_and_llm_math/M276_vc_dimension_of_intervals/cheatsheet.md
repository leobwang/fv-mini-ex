# M276 · Intervals on the line have VC dimension 2: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `intro` (E003), `obtain` and `.mp`/`.mpr`
on an `↔` (E005), anonymous constructors `⟨_, _⟩` for `∃` (E007), `omega` (E011), `by_cases` (E013) and
`<;>` (E031). From the Mathlib tour: `linarith` (E035), `norm_num` (E036), set-builder membership
`{x | p x}` (E040) and `by_contra` (E065, which teaches the `!` form). **New here:** shattering and
VC dimension, defined in the problem itself (Mathlib's `Finset.vcDim` measures a finite family of
finsets, and the intervals form an infinite class); the smallest and largest element of a finset (`Finset.min'`, `Finset.max'`); removing
an element (`Finset.erase`) and counting what is left; and the `rfl` pattern in `obtain`.

Why it matters: the VC dimension of a hypothesis class is the size of the largest finite set it can
label in every possible way (shatter). For a finite hypothesis class `H` (a set of
concepts) with `|H|` members, sample-complexity bounds grow with `log |H|`; for infinite classes such as
thresholds and intervals the VC dimension takes the place of `log |H|`. Intervals have VC dimension 2: Part 1
shatters a 2-point set, Part 2 shows that no 3-point set is shattered.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `have`, `obtain` or `exact`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof
state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P`, `Q`, `R` are "the rest of your goal" (`P : ℕ → Prop`, `Q : (ℝ → Prop) → Prop`, `R : ℝ → Prop`).
  The step changes only the part inside them. `G : Prop` is any goal; an entry that only adds a
  hypothesis shows the new hypothesis and leaves `⊢ G` alone.
- "no goals" means the tactic closed the goal.
- The guide uses its own objects in place of the exercise's:

| Guide | Plays the role of |
|---|---|
| `AllSub S P` (every subset of `S` has `P`) | `Shatters intervals S`, for R1 (`intro` through a defined name) |
| `rays = {c \| ∃ a, c = fun x => a ≤ x}` (half-lines `[a, ∞)`) | `intervals` (two endpoints instead of one) |
| `{5}`, `{2, 5}` and the half-line `fun x => 3 ≤ x` | `{0, 1}` and your chosen interval |
| `s` | `S` |
| `a`, `b` in R13; `p`, `q` in R18 and W3 | the min `m` and the max `M` |
| `b` in R9, R11, R12, R15, R18 and W3 | the third point `b` |
| `lo` and the bound `7` | the interval's endpoints `lo`, `hi` |

- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ℝ → Prop` | a concept: a yes/no property of a real number, here "x lies in the interval" |
| `Set (ℝ → Prop)` | a class of concepts, such as all intervals |
| `{c \| ∃ a b, c = fun x => a ≤ x ∧ x ≤ b}` | the set of all `c` that are some closed interval `[a, b]` |
| `Finset ℝ`, `{0, 1}` | a finite set of reals; `{0, 1}` is the finset with the two points 0 and 1 |
| `T ⊆ S` | `T` is a subset of `S` |
| `∀ T ⊆ S, …`, `∃ c ∈ C, …` | `∀ T, T ⊆ S → …` and `∃ c, c ∈ C ∧ …` |
| `∀ x ∈ S, c x ↔ x ∈ T` | for every `x` in `S`, `c x ↔ x ∈ T`: `↔` binds tighter than the `∀ x ∈ S,` prefix |
| `(fun x => lo ≤ x ∧ x ≤ hi) b` | `lo ≤ b ∧ b ≤ hi`, not yet simplified (R17) |
| `S.card` | the number of elements of `S` |
| `S.Nonempty` | `S` has at least one element |
| `S.min' hne`, `S.max' hne` | the smallest and the largest element of `S`; `hne : S.Nonempty` proves they exist |
| `S.min' ⋯` | the same min; Lean hides the proof argument as `⋯` |
| `S.erase a` | `S` without `a` |
| `a✝ : T ⊆ {0, 1}` | a hypothesis you did not name (`intro T _`); you cannot refer to it, and you do not need it |
| `case pos`, `case neg` | the two goals made by `by_cases`: the fact holds, or it does not |

---

## Part 1 · `intervals_shatter_two_points`

Statement: `Shatters intervals {0, 1}`. For each of the four subsets `T` of `{0, 1}` (`{0, 1}`, `{0}`, `{1}`,
`∅`) there is an interval `[a, b]` that contains exactly the points of `T` among 0 and 1.

**R1 · `intro T hT`** changes the **context and the goal**. `∀ T ⊆ S, P T` is `∀ T, T ⊆ S → P T`, so `intro`
takes two names. It looks through a defined name whose body is a `∀`, such as `AllSub S P` (or
`Shatters intervals {0, 1}`), without an `unfold`. Placeholders: `(S : Finset ℝ) (P : Finset ℝ → Prop)`.
Write `intro T _` when you will not use the subset fact.

| Before | After |
|---|---|
| `⊢ AllSub S P` | `T : Finset ℝ, hT : T ⊆ S ⊢ P T` |

**R2 · `by_cases h : a ∈ T`** changes the **goal list**: one goal becomes two, one with `h : a ∈ T` and one
with `h : a ∉ T`. Placeholders: `(a : ℝ) (T : Finset ℝ)`. Two splits in a row with `<;>` give four goals,
one per combination.

| Before | After |
|---|---|
| `⊢ G` | `h : a ∈ T ⊢ G`, `h : a ∉ T ⊢ G` |

**R3 · `refine ⟨fun x => 2 ≤ x, ⟨2, rfl⟩, ?_⟩`** changes the **goal**. `∃ c ∈ C, Q c` asks for three things:
the witness, a proof that it lies in `C`, and `Q` of it. Membership in `{c | ∃ a, c = …}` is the `∃`
itself, so `⟨2, rfl⟩` proves it: take `a := 2`, and `c = fun x => 2 ≤ x` holds by `rfl`. For intervals
the proof has two numbers, `⟨a, b, rfl⟩`. Placeholders: `(Q : (ℝ → Prop) → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ c ∈ rays, Q c` | `⊢ Q fun x => 2 ≤ x` |

**R4 · `simp`** changes the **goal**: a bounded `∀` over a literal finset becomes one conjunct per point,
and each `(fun x => …) p` is applied. Placeholders: `(T : Finset ℝ)`.

| Before | After |
|---|---|
| `⊢ ∀ x ∈ {2, 5}, (fun x => 3 ≤ x) x ↔ x ∈ T` | `⊢ (3 ≤ 2 ↔ 2 ∈ T) ∧ (3 ≤ 5 ↔ 5 ∈ T)` |

**R5 · `norm_num [h2, h5]`** **closes** that check in one step. It does what `simp` does in R4, uses the
membership facts `h2`, `h5` for the right sides, and decides the numeral comparisons on the left.
Placeholders: `(T : Finset ℝ) (h2 : (2 : ℝ) ∉ T) (h5 : (5 : ℝ) ∈ T)`.

| Before | After |
|---|---|
| `h2 : 2 ∉ T, h5 : 5 ∈ T ⊢ ∀ x ∈ {2, 5}, (fun x => 3 ≤ x) x ↔ x ∈ T` | no goals |

`simp [h2, h5]` in its place stops at a numeral comparison over `ℝ`, which `norm_num` then closes:

```lean-goal
⊢ 2 < 3 ∧ 3 ≤ 5
```

**W1: half-lines cut out both subsets of `{5}`** (R1, R2, then R3 and R5 in each case). The start goal is

```lean-goal
⊢ ∀ T ⊆ {5}, ∃ c ∈ rays, ∀ x ∈ {5}, c x ↔ x ∈ T
```

After R1 (`intro T _`) and R2 (`by_cases h : (5 : ℝ) ∈ T`) there are two goals, and both have the same form

```lean-goal
⊢ ∃ c ∈ rays, ∀ x ∈ {5}, c x ↔ x ∈ T
```

They differ only in the hypothesis: `case pos` has `h : 5 ∈ T` (take `fun x => 5 ≤ x`), `case neg` has
`h : 5 ∉ T` (take `fun x => 6 ≤ x`, which starts to the right of 5). The exercise is the same with two points, so four cases, and with intervals; for `T = ∅` an
interval with `a > b` is empty.

---

## Part 2 · `shattered_card_le_two`

Statement: if intervals shatter `S`, then `S.card ≤ 2`. The idea: let `m` and `M` be the smallest and
largest points of `S`. Any interval that holds `m` and `M` holds every point between them. If `S` had a
third point `b`, then `m < b < M`, and the subset `T = {m, M}` could not be cut out.

### Setting up the contradiction

**R6 · `by_contra hc`** changes the **goal and the context**: the goal becomes `False`, and its negation
becomes a hypothesis. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ n ≤ 2` | `hc : ¬n ≤ 2 ⊢ False` |

**R7 · `have hne : s.Nonempty := Finset.card_pos.mp (by omega)`** changes the **context**. The lemma is
`Finset.card_pos : 0 < s.card ↔ s.Nonempty`; `.mp` uses it left to right, and `omega` proves `0 < s.card`
from `hc`. Placeholders: `(s : Finset ℝ) (hc : ¬s.card ≤ 2)`.

| Before | After |
|---|---|
| `hc : ¬s.card ≤ 2 ⊢ G` | `hne : s.Nonempty ⊢ G` |

**R8 · `Finset.min'_mem s hne`, `Finset.max'_mem s hne`** change the **context**: the min and the max are
elements of `s`. Placeholders: `(s : Finset ℝ) (hne : s.Nonempty)`.

| Before | After `have hm := …`, `have hM := …` |
|---|---|
| `hne : s.Nonempty ⊢ G` | `hm : s.min' hne ∈ s, hM : s.max' hne ∈ s ⊢ G` |

**R9 · `Finset.min'_le s b hb`, `Finset.le_max' s b hb`** change the **context**: every element lies between
the min and the max. Lean prints the proof argument as `⋯`; it is the same min and max. Placeholders:
`(s : Finset ℝ) (hne : s.Nonempty) (b : ℝ) (hb : b ∈ s)`.

| Before | After `have h1 := …`, `have h2 := …` |
|---|---|
| `hb : b ∈ s ⊢ G` | `h1 : s.min' ⋯ ≤ b, h2 : b ≤ s.max' ⋯ ⊢ G` |

### A third point

**R10 · `rw [Finset.card_erase_of_mem ha]`** changes the **goal**. The lemma is
`Finset.card_erase_of_mem : a ∈ s → (s.erase a).card = s.card - 1`. After it, `omega` can use `hc`;
before it, `omega` treats `(s.erase a).card` as an unrelated number and fails. Placeholders:
`(s : Finset ℝ) (a : ℝ) (ha : a ∈ s) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (s.erase a).card` | `⊢ P (s.card - 1)` |

**R11 · `obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne hs a`** changes the **context**. The lemma is
`Finset.exists_mem_ne : 1 < s.card → ∀ a, ∃ b ∈ s, b ≠ a`: a finset with two or more elements has one
that is not `a`. Applied to `s.erase m` with `a := M`, it gives a point that is neither `m` nor `M`.
Placeholders: `(s : Finset ℝ) (hs : 1 < s.card) (a : ℝ)`.

| Before | After |
|---|---|
| `hs : 1 < s.card ⊢ G` | `b : ℝ, hb : b ∈ s, hba : b ≠ a ⊢ G` |

**R12 · `rw [Finset.mem_erase] at hb`** changes the **context**: `Finset.mem_erase : b ∈ s.erase a ↔ b ≠ a ∧ b ∈ s`.
Then `hb.1 : b ≠ a` and `hb.2 : b ∈ s`. Placeholders: `(s : Finset ℝ) (a b : ℝ)`.

| Before | After |
|---|---|
| `hb : b ∈ s.erase a ⊢ G` | `hb : b ≠ a ∧ b ∈ s ⊢ G` |

**W3: an element other than `p` and `q`, in a finset of at least 3 naturals** (R10 and `omega` for the
size fact, then R11, R12):

| State | |
|---|---|
| `hs : 3 ≤ s.card, hp : p ∈ s ⊢ ∃ b ∈ s, b ≠ p ∧ b ≠ q` | start |
| `hcard : 1 < (s.erase p).card ⊢ ∃ b ∈ s, b ≠ p ∧ b ≠ q` | after `have hcard … := by rw [Finset.card_erase_of_mem hp]; omega` |
| `hb : b ∈ s.erase p, hbq : b ≠ q ⊢ ∃ b ∈ s, b ≠ p ∧ b ≠ q` | after R11 |
| `hb : b ≠ p ∧ b ∈ s, hbq : b ≠ q ⊢ ∃ b ∈ s, b ≠ p ∧ b ≠ q` | after R12; `exact ⟨b, hb.2, hb.1, hbq⟩` closes it |

### The subset that cannot be cut out

**R13 · `rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]`** changes the **goal**: a two-element
finset is a subset when both elements are members. `{a, b}` is `insert a {b}`, so the first lemma
splits off `a` and the second handles `{b}`. Placeholders: `(s : Finset ℝ) (a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ {a, b} ⊆ s` | `⊢ a ∈ s ∧ b ∈ s` |

**R14 · `obtain ⟨c, ⟨a, rfl⟩, hc⟩ := h`** changes the **context**. `h : ∃ c ∈ rays, Q c` gives a concept `c`,
a proof that `c = fun x => a ≤ x` for some `a`, and `Q c`. The pattern `rfl` uses that equation to
replace `c` everywhere, so `c` disappears and `hc` talks about the half-line itself. For intervals the
pattern is `⟨c, ⟨lo, hi, rfl⟩, hcut⟩`. Placeholders: `(Q : (ℝ → Prop) → Prop)`.

| Before | After |
|---|---|
| `h : ∃ c ∈ rays, Q c ⊢ G` | `a : ℝ, hc : Q fun x => a ≤ x ⊢ G` |

**R15 · `have h := (hc b hb).mpr hbT`** changes the **context**. `hc b hb` is the `↔` at the point `b`;
`.mpr` reads it right to left (`b ∈ T` gives `R b`), `.mp` left to right (`R b` gives `b ∈ T`).
Placeholders: `(R : ℝ → Prop) (s T : Finset ℝ) (b : ℝ)`.

| Before | After |
|---|---|
| `hc : ∀ x ∈ s, R x ↔ x ∈ T, hb : b ∈ s, hbT : b ∈ T ⊢ G` | `h : R b ⊢ G` |

**R16 · `by simp`** proves `p ∈ {p, q}` (and `q ∈ {p, q}`) where a membership proof is expected, for
example as the argument of `.mpr` in R15. Placeholders: `(p q : ℝ)`.

| Before | After `have h : p ∈ ({p, q} : Finset ℝ) := by simp` |
|---|---|
| `⊢ G` | `h : p ∈ {p, q} ⊢ G` |

**R17 · `h1.1` and `linarith`** work through an unsimplified `(fun x => …) a`. `h1.1` takes the first half of
`h1 : (fun x => lo ≤ x ∧ x ≤ 7) a`, which is `lo ≤ a`, and `linarith` reads the goal `(fun x => lo ≤ x) b`
as `lo ≤ b`. After R14 and R15 your facts look exactly like `h1`. To prove a goal `(fun x => lo ≤ x ∧ x ≤ hi) b`,
give both halves: `⟨by linarith …, by linarith …⟩`. Placeholders: `(lo a b : ℝ) (hab : a ≤ b)`.

| Before | After `have h1 : … := ha` | After `have h := h1.1` |
|---|---|---|
| `ha : lo ≤ a ∧ a ≤ 7 ⊢ (fun x => lo ≤ x) b` | `h1 : (fun x => lo ≤ x ∧ x ≤ 7) a ⊢ (fun x => lo ≤ x) b` | `h : lo ≤ a ⊢ (fun x => lo ≤ x) b` |

Then `linarith` closes the goal from `h` and `hab : a ≤ b`.

**R18 · `simp [hbp, hbq] at h`** **closes** the goal. `simp` turns `h : b ∈ {p, q}` into `b = p ∨ b = q`, then
uses `hbp`, `hbq` to make both sides false; a hypothesis that becomes `False` closes any goal.
Placeholders: `(b p q : ℝ)`.

| Before | After |
|---|---|
| `hbp : b ≠ p, hbq : b ≠ q, h : b ∈ {p, q} ⊢ False` | no goals |

**W2: half-lines do not cut out `{2}` from `{2, 5}`** (R14, then R15 with R16 twice, R17, and `simp at h5`).
A half-line that holds 2 holds 5, so 5 would be in `{2}`:

| State | |
|---|---|
| `⊢ ¬∀ T ⊆ {2, 5}, ∃ c ∈ rays, ∀ x ∈ {2, 5}, c x ↔ x ∈ T` | start; `intro h` gives `⊢ False` |
| `a : ℝ, hc : ∀ x ∈ {2, 5}, (fun x => a ≤ x) x ↔ x ∈ {2} ⊢ False` | after `obtain ⟨c, ⟨a, rfl⟩, hc⟩ := h {2} (by simp)` |
| `h2 : (fun x => a ≤ x) 2 ⊢ False` | after `have h2 := (hc 2 (by simp)).mpr (by simp)` |
| `h5 : 5 ∈ {2} ⊢ False` | after `have h5 := (hc 5 (by simp)).mp (by linarith)`; `simp at h5` closes it |

The exercise needs one more idea than W2: a half-line is cut by one point, an interval by two, so the
point that cannot be left out is a third one, strictly between the min and the max.

---

## Traps

- For `T = ∅` you need an interval that holds neither point. `[a, b]` with `a > b` is empty, and the
  definition of `intervals` allows it (`⟨1, 0, rfl⟩`).
- `simp` leaves comparisons of numerals over `ℝ` such as `2 < 3` open (R5); `norm_num` closes them. With
  only the numerals 0 and 1, as in Part 1, `simp [h0, h1]` happens to get through too; with other numerals
  it can stop as in R5, so `norm_num` is the safe choice.
- `omega` fails on `1 < (S.erase m).card` until you rewrite with `Finset.card_erase_of_mem` (R10): it does
  not know what `erase` does to the size.
- `by_contra hc` already uses the name `hc`. Call the cut-out fact from `h {m, M} hsub` something else
  (`hcut`); otherwise the first `hc` is shadowed and prints as `hc✝`.
- `linarith` does not take `h1 : (fun x => lo ≤ x ∧ x ≤ hi) m` apart. Hand it the half it needs:
  `linarith [h1.1]` (R17). Without it, both halves of the interval proof fail.
- `push_neg` is deprecated at the pinned Mathlib. You do not need it: `omega` reads `¬S.card ≤ 2`
  directly.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take the subset in `∀ T ⊆ S, …` | `intro T hT` / `intro T _` | R1 |
| split on membership, both points | `by_cases h0 : (0 : ℝ) ∈ T <;> by_cases h1 : (1 : ℝ) ∈ T` | R2 |
| give an interval and prove it is one | `refine ⟨fun x => a ≤ x ∧ x ≤ b, ⟨a, b, rfl⟩, ?_⟩` | R3 |
| `∀ x ∈ {p, q}, R x` → `R p ∧ R q` | `simp` | R4 |
| check the points, numerals included | `norm_num [h0, h1]` | R5 |
| prove by contradiction | `by_contra hc` | R6 |
| `S.Nonempty` from a size bound | `Finset.card_pos.mp (by omega)` | R7 |
| min and max are in `S` | `Finset.min'_mem S hne`, `Finset.max'_mem S hne` | R8 |
| `min ≤ b ≤ max` | `Finset.min'_le S b hb`, `Finset.le_max' S b hb` | R9 |
| size of `S.erase a` | `rw [Finset.card_erase_of_mem ha]` | R10 |
| an element other than `a` | `obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne hs a` | R11 |
| unpack `b ∈ s.erase a` | `rw [Finset.mem_erase] at hb` | R12 |
| `{a, b} ⊆ s` | `rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]` | R13 |
| unpack `∃ c ∈ intervals, …` | `obtain ⟨c, ⟨lo, hi, rfl⟩, hcut⟩ := h T hT` | R14 |
| use the `↔` at one point | `(hcut x hx).mpr hxT`, `(hcut x hx).mp hcx` | R15 |
| `p ∈ {p, q}` | `by simp` | R16 |
| first half of `(fun x => A x ∧ B x) a` | `h1.1` | R17 |
| prove `(fun x => lo ≤ x ∧ x ≤ hi) b` | `⟨by linarith …, by linarith …⟩` | R17 |
| `b ∈ {p, q}` with `b ≠ p`, `b ≠ q` | `simp [hbp, hbq] at h` | R18 |
