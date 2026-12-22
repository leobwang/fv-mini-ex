# M237 · Little's law on a finite sample path: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `def`, `have`, `rw`, `simp only`, `omega`.
**New here:** finite sets (`Finset`) and their sizes, a count written as a sum of ones and zeros, swapping two
finite sums, and cancelling a denominator in ℚ.

`grind` and `try?` are banned here: once Part 1 is stated, `try?` finds a one-line `grind` proof of Part 2, and
the point of Part 2 is to use Part 1 and cancel by hand. Neither of them proves Part 1.

## The model in one paragraph

Customer `i` arrives in cycle `a i` and has left by cycle `d i`. It is in the system in the cycles `t` with
`a i ≤ t` and `t < d i`, which are `d i - a i` cycles. We watch the cycles `0, …, T-1`. Nobody leaves before
arriving (`a i ≤ d i`), and everybody has left when we stop watching (`d i ≤ T`). A customer with `a i = d i`
stays 0 cycles: it is never seen in the system, but it is one of the `n`.

An example with two customers, `a = (0, 2)`, `d = (3, 5)` and `T = 5`:

| Cycle `t` | 0 | 1 | 2 | 3 | 4 | stay |
|---|---|---|---|---|---|---|
| customer 0 | 1 | 1 | 1 | 0 | 0 | 3 |
| customer 1 | 0 | 0 | 1 | 1 | 1 | 3 |
| in the system | 1 | 1 | 2 | 1 | 1 | |

The bottom row adds up to 6 (`area`), and so does the last column (`totalStay`). The averages are L = 6/5
customers in the system, λ = 2/5 arrivals per cycle and W = 3 cycles per customer, and 6/5 = 2/5 · 3.

This is Little's law for one recorded run, called a *sample path*. It needs no probability. The version in
queueing textbooks is about long-run averages. It follows from this one when the few customers still present at
time `T` no longer matter.

## How to read an entry

Each entry is one tactic, or one lemma used with `rw` or `simp only`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before and
after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal", for example `P : ℕ → Prop`. The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- "no goals" means the tactic closed the goal.
- Both files say `open Finset`, so `sum_comm` below is `Finset.sum_comm`, and so on.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Finset ι` | a finite set with elements of type `ι` |
| `range T` | the finite set of numbers `0, 1, …, T-1` |
| `Ico b c` | the finite set of numbers `t` with `b ≤ t` and `t < c` |
| `{t ∈ range T \| p t}` | the elements of `range T` that satisfy `p` |
| `{i \| a i ≤ x ∧ x < d i}` | the customers `i` in the system in cycle `x`; here a finite set |
| `#s`, `#({…})` | the number of elements of a finite set |
| `∑ i, f i` | the sum of `f i` over all customers `i : Fin n` |
| `∑ x ∈ range T, f x` | the sum of `f x` over the cycles `0, …, T-1` |
| `if p then 1 else 0` | 1 when `p` holds, 0 when it does not |
| `d i - a i` | subtraction on ℕ, which stops at 0. Here `a i ≤ d i`, so it is the true length of the stay |
| `i_1` | a bound variable that Lean named itself, because `i` was taken. After R5 it is a cycle |
| `x✝ : i ∈ univ` | "`i` is one of all the customers". You do not need it |
| `↑n`, `↑(area a d T)` | the natural number, read as a rational number |

---

## Part 1 · `area_eq`

Statement: if `a i ≤ d i` and `d i ≤ T` for every customer, then `area a d T = totalStay a d`. The number in
the system, added up over the cycles, is the time spent in the system, added up over the customers.

The proof is *double counting*: add up the table above by columns, then by rows.

### Swapping the order of counting

**R1 · `simp only [f]`** changes the **goal**: the name of a definition is replaced by its body, everywhere, also
inside a sum. Give several names at once: `simp only [f, g]`. In the guide, `twice x` is defined as `x + x`.
Placeholders: `(s : Finset ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x ∈ s, twice x)` | `⊢ P (∑ x ∈ s, (x + x))` |

**R2 · `simp only [card_filter]`** changes the **goal**: the number of elements that satisfy `p` becomes a sum
with a 1 for each of them. Placeholders: `{ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p]`. The
bracket says that Lean can compute whether `p i` holds; comparisons of natural numbers qualify.

| Before | After |
|---|---|
| `⊢ P #({i ∈ s \| p i})` | `⊢ P (∑ i ∈ s, if p i then 1 else 0)` |

**R3 · `rw [sum_comm]`** changes the **goal**: in a sum of sums, the outer and the inner sum trade places. This
works because neither set depends on the other variable. Placeholders:
`{ι κ : Type} (s : Finset ι) (t : Finset κ) (f : ι → κ → ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x ∈ s, ∑ y ∈ t, f x y)` | `⊢ P (∑ y ∈ t, ∑ x ∈ s, f x y)` |

**R4 · `refine sum_congr rfl fun i _ => ?_`** changes the **goal** and the **context**: to show that two sums
over the same set are equal, show that their terms are equal. `rfl` says "the same set", and `i` is the name you
choose for the element. Placeholders: `{ι : Type} (s : Finset ι) (f g : ι → ℕ)`.

| Before | After |
|---|---|
| `⊢ ∑ i ∈ s, f i = ∑ i ∈ s, g i` | `i : ι ⊢ f i = g i` |

**R5 · `rw [← card_filter]`** changes the **goal**: R2 backwards. A sum of ones and zeros becomes a count.
Placeholders: as in R2.

| Before | After |
|---|---|
| `⊢ P (∑ i ∈ s, if p i then 1 else 0)` | `⊢ P #({i ∈ s \| p i})` |

**W1: the same relation, counted two ways.** Take any relation `r x y` between the elements of two finite sets.
R2 turns both sides into sums of sums, and after R3 the two sides are the same:

```lean-goal
⊢ ∑ x ∈ s, #({y ∈ t | r x y}) = ∑ y ∈ t, #({x ∈ s | r x y})
⊢ (∑ x ∈ s, ∑ i ∈ t, if r x i then 1 else 0) = ∑ x ∈ t, ∑ i ∈ s, if r i x then 1 else 0
```

In the exercise the right side is not a count, so R4 has to follow.

### Recognizing an interval

**R6 · `ext t`** changes the **goal** and the **context**: two finite sets are equal when they have the same
elements. Placeholders: `(A B : Finset ℕ)`.

| Before | After |
|---|---|
| `⊢ A = B` | `t : ℕ ⊢ t ∈ A ↔ t ∈ B` |

**R7 · `simp only [mem_filter, mem_range, mem_Ico]`** changes the **goal**: each `t ∈ …` becomes the condition it
stands for. Each lemma handles one kind of set. Placeholders:
`(s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (m b c t : ℕ)`.

| Lemma | Before | After |
|---|---|---|
| `mem_filter` | `⊢ P (t ∈ {x ∈ s \| p x})` | `⊢ P (t ∈ s ∧ p t)` |
| `mem_range` | `⊢ P (t ∈ range m)` | `⊢ P (t < m)` |
| `mem_Ico` | `⊢ P (t ∈ Ico b c)` | `⊢ P (b ≤ t ∧ t < c)` |

**R8 · `have hi := h i`** changes the **context**: it adds the case `i` of a fact that holds for all.
Placeholders: `{ι : Type} (Q : ι → Prop) (h : ∀ j, Q j) (i : ι)`.

| Before | After |
|---|---|
| `⊢ G` | `hi : Q i ⊢ G` |

**R9 · `omega`** **closes** a goal about `+`, `-`, `<`, `≤` and `=` on ℕ or ℤ, also when these are joined by `∧`
and `↔`. It uses the hypotheses in the context that have this form. Placeholders: `(x b m : ℕ)`.

| Before | After |
|---|---|
| `hb : b ≤ m ⊢ x < m ∧ x < b ↔ x < b` | no goals |

**R10 · `rw [Nat.card_Ico]`** changes the **goal**: the interval from `b` to `c`, without `c`, has `c - b`
elements. Placeholders: `(b c : ℕ)`.

| Before | After |
|---|---|
| `⊢ P #(Ico b c)` | `⊢ P (c - b)` |

**W2: a filtered `range` is a smaller `range`.** For `b ≤ m`, this is proved with R6, R7 and
R9:

```lean-goal
⊢ {x ∈ range m | x < b} = range b
⊢ x ∈ {x ∈ range m | x < b} ↔ x ∈ range b
⊢ x < m ∧ x < b ↔ x < b
```

With this fact as `hR`, `rw [hR]` replaces the set in a larger goal, and `card_range` counts:

```lean-goal
⊢ #({x ∈ range m | x < b}) = b
⊢ #(range b) = b
```

---

## Part 2 · `littles_law`

Statement: with at least one customer and the same assumptions as before, `L a d T = lam n T * W a d`. The
average number in the system is the arrival rate times the average stay.

R1 unfolds the three averages. The other two steps are new.

**R11 · `rw [key x h]`** changes the **goal**: it uses a theorem you have already stated, `key`, for the argument
`x`. The theorem has an assumption, so its proof `h` is given too. The rewrite also works under a cast `↑`.
Placeholders: `(f g : ℕ → ℕ) (Q : ℕ → Prop) (key : ∀ x, Q x → f x = g x) (hx : Q x)`, and the step is
`rw [key x hx]`.

| Before | After |
|---|---|
| `⊢ P ↑(f x)` | `⊢ P ↑(g x)` |

**R12 · `field_simp`** **closes** an equation of fractions when cancelling is enough. Otherwise it clears the
denominators and leaves the rest. It may cancel a denominator only if it can show that it is not 0. For a cast
`↑k` it finds this by itself from `hk : 0 < k` in the context. Placeholders: `(x : ℚ) (k : ℕ)`.

| Before | After |
|---|---|
| `hk : 0 < k ⊢ x / ↑k * ↑k = x` | no goals |

**W3: an average times the number of boxes.** `perBox items boxes` is defined as `items / boxes` in ℚ. R1, then
R12:

```lean-goal
⊢ perBox items boxes * ↑boxes = ↑items
⊢ ↑items / ↑boxes * ↑boxes = ↑items
```

---

## Traps

- The spec theorems end in `:=`, and the hole is the `sorry` after `-- END SPEC`. Replace it with `by` and
  indented tactics.
- `rw [card_filter]` fails in step 2: "Did not find an occurrence of the pattern". The count stands inside a
  sum and mentions the summation variable `x`, and `rw` cannot rewrite there. `simp only` can.
- `rw [sum_comm]` before R2 fails with the same message: a count is not yet a sum.
- Do not put `sum_comm` in a `simp only` list. Swapping twice gives back the first goal, so `simp` can go on
  forever: "Possibly looping simp theorem", then "maximum recursion depth has been reached".
- R4 before R3 fails: "typeclass instance problem is stuck". The two sums run over different sets, cycles and
  customers, so there are no terms to compare.
- `rw [Nat.card_Ico]` before `rw [hI]` fails: Lean does not see by itself that the filtered set is an interval.
- The lemma is `Nat.card_Ico`. `Finset.card_Ico` gives "Unknown constant".
- In the proof of `hI`, leave out R8 and `omega` fails. Its counterexample has `t` at least `T` and below `d i`: a
  customer who is still there after we stop watching. `omega` does not use `h`, because `h` is a `∀` statement.
- `omega` right after `ext t` fails too: it does not know what `t ∈ …` means. Use R7 first.
- In Part 2, do not unfold `area`. The theorem of Part 1 is about the name `area a d T`, so after unfolding,
  `rw [area_eq a d T h]` finds nothing.
- `rw [area_eq]` without arguments works, but adds a second goal: the assumption `∀ i, a i ≤ d i ∧ d i ≤ T`.
- `ring` does not finish Part 2. It does not know that `↑n * (↑n)⁻¹ = 1`, which needs `n ≠ 0`.
- There is no assumption `0 < T`. For `T = 0`, both sides are 0, because Lean defines `x / 0 = 0`.
- `hn : 0 < n` is there for `field_simp`. Without it, `field_simp` cannot cancel `↑n` and leaves
  `↑(totalStay a d) / ↑T = ↑(totalStay a d) * ↑n / (↑T * ↑n)`. The law also holds for `n = 0`: both sides are 0.
- Of the two parts of `h`, only `d i ≤ T` is needed. With one customer, `a = (0)`, `d = (3)` and `T = 2`, `area`
  is 2 but `totalStay` is 3. The part `a i ≤ d i` only describes the model: if `d i < a i`, the customer is
  never in the system, and `d i - a i` is 0 on ℕ.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold definitions, also in a sum | `simp only [area, totalStay, inSystem]` | R1 |
| a count → a sum of ones and zeros | `simp only [card_filter]` | R2 |
| swap two sums | `rw [sum_comm]` | R3 |
| equal sums from equal terms | `refine sum_congr rfl fun i _ => ?_` | R4 |
| a sum of ones and zeros → a count | `rw [← card_filter]` | R5 |
| equality of finite sets | `ext t` | R6 |
| `t ∈ …` → a condition | `simp only [mem_filter, mem_range, mem_Ico]` | R7 |
| one case of a `∀` fact | `have hi := h i` | R8 |
| linear facts on ℕ | `omega` | R9 |
| the size of an interval | `rw [Nat.card_Ico]` | R10 |
| use the first theorem | `rw [area_eq a d T h]` | R11 |
| cancel in fractions | `field_simp` | R12 |
| see the state | infoview | |
