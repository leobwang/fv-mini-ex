# M293 · Count-min sketch never underestimates: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** induction over a fold whose start value
changes, counting in a list (`List.count`, `List.countP`), and the minimum over a finite set (`Finset.inf'`).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`/`apply`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- To rewrite in a hypothesis `h1` instead of the goal, add `at h1` to the same `rw`.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[DecidableEq α]` is a
  requirement on `α` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `h r y` | the column of item `y` in row `r` |
| `C r j` | the counter in row `r`, column `j` of the table `C` |
| `List.foldl f b xs`, `xs.foldl f b` | start with `b` and apply `f` for each item of `xs`, from left to right |
| `fun x x_1 => 0` | the all-zero table (Lean picks the names of unused variables) |
| `List.count x s`, `s.count x` | how many items of `s` are equal to `x` |
| `List.countP p s`, `s.countP p` | how many items `y` of `s` have `p y = true` |
| `decide q` | the Boolean value of the proposition `q`. You type `s.countP (fun y => q y)`; Lean inserts `decide` |
| `a == b` | the Boolean equality test, not the proposition `a = b` |
| `Finset.univ.inf' ⋯ f` | the smallest value of `f` over all elements of a finite type. `⋯` is a hidden proof that the type has an element |
| `[NeZero d]` | `d ≠ 0`, so there is at least one row |
| `h✝`, `a✝` | a hypothesis without a name you can type; `intro` and `split_ifs with` give names |

---

## Part 1 · `foldl_counter`

Statement: `s.foldl (addItem h) C r j = C r j + s.countP (fun y => h r y = j)`. After every item of `s` has been
added to a table `C`, the counter in row `r`, column `j` is its old value plus the number of items `y` of `s` that
`h r` sends to column `j`. `addItem h C y` is the table `C` after one item `y`: 1 more in column `h r y` of every
row `r`.

Each theorem ends in `:=`, so a tactic proof starts with `by`: replace `sorry` with `by`, and write the tactics
indented below it.

### Induction on a list, with a start value that changes

**R1 · `induction xs generalizing b with …`** changes the **goal list and the context**: one goal for `[]` and one
for `x :: xs`, which also gets the induction hypothesis `ih`. Because of `generalizing b`, `ih` holds for every `b`.
Without it, `ih` speaks only about the `b` of your goal (W2). Placeholders:
`{α β : Type} (Q : List α → β → Prop) (xs : List α) (b : β)`.

```lean
induction xs generalizing b with
| nil => …
| cons x xs ih => …
```

| Before | After (`nil`) | After (`cons`) |
|---|---|---|
| `⊢ Q xs b` | `⊢ Q [] b` | `x : α, xs : List α, ih : ∀ (b : β), Q xs b ⊢ Q (x :: xs) b` |

**R2 · `rw [List.foldl_nil]`** changes the **goal**: folding over the empty list gives the start value.
Placeholders: `{α β : Type} (f : β → α → β) (b : β)`, here with `P : β → Prop`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f b [])` | `⊢ P b` |

**R3 · `rw [List.foldl_cons]`** changes the **goal**: the first item is processed, and the fold goes on from
the new value `f b x`. Placeholders: `{α β : Type} (f : β → α → β) (b : β) (x : α) (xs : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f b (x :: xs))` | `⊢ P (List.foldl f (f b x) xs)` |

**R4 · `rw [List.countP_nil]`, `rw [add_zero]`** change the **goal**: the empty list has no items to count,
and `n + 0 = n`. Placeholders: `{α : Type} (p : α → Bool) (n : ℕ)`.

| Before | After `rw [List.countP_nil]` | After `rw [add_zero]` |
|---|---|---|
| `⊢ P (n + List.countP p [])` | `⊢ P (n + 0)` | `⊢ P n` |

**R5 · `rw [List.countP_cons]`** changes the **goal**: the count over `x :: xs` is the count over `xs`, plus 1
if `x` passes the test. Placeholders: `{α : Type} (p : α → Bool) (x : α) (xs : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.countP p (x :: xs))` | `⊢ P (List.countP p xs + if p x = true then 1 else 0)` |

**R6 · `rw [ih]`** with `ih : ∀ b, F b = G b` changes the **goal**. `rw` finds the right `b` itself, here
`b := f b x`. A theorem you proved earlier works the same way: `rw [foldl_counter]`. Placeholders:
`{α β : Type} (F G : β → ℕ) (f : β → α → β) (b : β) (x : α)`.

| Before | After |
|---|---|
| `ih : ∀ (b : β), F b = G b ⊢ P (F (f b x))` | `⊢ P (G (f b x))` |

### Definitions and `if`

**R7 · `unfold d`** changes the **goal**: a defined name is replaced by its body, with the arguments filled in.
Placeholders: `bump`, defined by
`def bump (k : ℕ) (C : ℕ → ℕ) : ℕ → ℕ := fun j => if k = j then C j + 5 else C j`; `(k j : ℕ) (C : ℕ → ℕ)`.

| Before | After |
|---|---|
| `⊢ P (bump k C j)` | `⊢ P (if k = j then C j + 5 else C j)` |

**R8 · `simp only [decide_eq_true_eq]`** changes the **goal**. The lemma is `(decide q = true) = q`: the test
`decide q = true` becomes the proposition `q`. Inside an `if` you need `simp only`; `rw` fails there (Traps).
Placeholders: `(q : Prop) [Decidable q] (a b : ℕ)`. `Decidable q` means that Lean can compute whether `q` holds;
equations in `ℕ` and `Fin w` qualify.

| Before | After |
|---|---|
| `⊢ P (if decide q = true then a else b)` | `⊢ P (if q then a else b)` |

**R9 · `split_ifs`** changes the **goal list and the context**: one goal per case, with the condition or its
negation as a hypothesis. Several `if`s with the same condition are split together. `split_ifs with hq` names
the hypothesis; plain `split_ifs` leaves it unnamed, which is fine if you never type its name. Placeholders:
`(q : Prop) [Decidable q] (a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (if q then a else b)` | `hq : q ⊢ P a`, `hq : ¬q ⊢ P b` |

**R10 · `omega`** **closes** a linear goal over `ℕ` or `ℤ` (sums, multiplication by numerals, `=`, `≤`, `<`).
It treats any other term, such as `F j` or a count, as an unknown number. Placeholders: `(F : ℕ → ℕ) (j n : ℕ)`.

| Before | After |
|---|---|
| `⊢ F j + 1 + n = F j + (n + 1)` | no goals |

### Worked combinations (W1, W2, on a fold that is not the exercise's)

`addTwice acc n` is `acc + 2 * n`. Folding it over a list of numbers adds twice their sum.

**W1: the start value is arbitrary.** The statement is
`xs.foldl addTwice acc = acc + 2 * xs.sum`, proved with `induction xs generalizing acc with`. In the `cons`
case, the steps are R3, R6, R7 and `rw [List.sum_cons]`; R10 closes the last goal:

```lean-goal
⊢ List.foldl addTwice acc (n :: xs) = acc + 2 * (n :: xs).sum
⊢ List.foldl addTwice (addTwice acc n) xs = acc + 2 * (n :: xs).sum
⊢ addTwice acc n + 2 * xs.sum = acc + 2 * (n :: xs).sum
⊢ acc + 2 * n + 2 * xs.sum = acc + 2 * (n :: xs).sum
⊢ acc + 2 * n + 2 * xs.sum = acc + 2 * (n + xs.sum)
```

**W2: the start value is fixed to 0.** After R3 the induction hypothesis is about the start value `0`, but the
goal is about `addTwice 0 n`, so `rw [ih]` fails. Prove the general statement first (W1), then use it.

| `cons` case after R3 |
|---|
| `ih : List.foldl addTwice 0 xs = 2 * xs.sum ⊢ List.foldl addTwice (addTwice 0 n) xs = 2 * (n :: xs).sum` |

---

## Part 2 · `never_under`

Statement: `s.count x ≤ estimate h (build h s) x`. The estimate is never below the true count, whatever the hash
functions are. The SKELETON asks for a helper theorem first: what `foldl_counter` says about `build h s r j`. Write
it above the SKELETON comment, outside the `BEGIN SPEC`/`END SPEC` regions. Its proof is R7, `rw [foldl_counter]`, R11.

The estimate is a minimum over the rows, so show the bound for each row separately. By the helper, the counter of a
row is a count over `s`, and then both sides are counts over the same list.

**R11 · `rw [zero_add]`** changes the **goal**: `0 + n = n`. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (0 + n)` | `⊢ P n` |

**R12 · `apply Finset.le_inf'`** changes the **goal**: `a` is at most the minimum if it is at most every value.
Then `intro i _` takes one index; `_` skips the name of `i ∈ S`, which you do not need. Placeholders:
`{ι : Type} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℕ) (a : ℕ)`. `Finset ι` is the type of finite sets.

| Before | After `apply Finset.le_inf'` | After `intro i _` |
|---|---|---|
| `⊢ a ≤ S.inf' hS f` | `⊢ ∀ b ∈ S, a ≤ f b` | `i : ι ⊢ a ≤ f i` |

**R13 · `rw [List.count_eq_countP]`** changes the **goal**: counting the copies of `a` is counting the items that
pass the test `x == a`. Placeholders: `{α : Type} [DecidableEq α] (a : α) (xs : List α)` (`DecidableEq`: equality
can be computed; `ℕ` and `Fin n` qualify, and the exercise assumes it for `U`).

| Before | After |
|---|---|
| `⊢ P (List.count a xs)` | `⊢ P (List.countP (fun x => x == a) xs)` |

**R14 · `apply List.countP_mono_left`** changes the **goal**: one count is at most another over the same list if
every item that passes the first test passes the second. Then `intro x hx hp`. Placeholders:
`{α : Type} (p q : α → Bool) (xs : List α)`.

| Before | After `apply` | After `intro x hx hp` |
|---|---|---|
| `⊢ List.countP p xs ≤ List.countP q xs` | `⊢ ∀ x ∈ xs, p x = true → q x = true` | `x : α, hx : x ∈ xs, hp : p x = true ⊢ q x = true` |

**R15 · `beq_iff_eq`, `decide_eq_true_eq`** change the **context** or the **goal**: a Boolean test `= true`
becomes a proposition. `beq_iff_eq` is `(a == b) = true ↔ a = b`; `decide_eq_true_eq` is the lemma of R8, and
outside an `if` plain `rw` is enough. Placeholders: `{α : Type} [DecidableEq α] (a b : α) (q : Prop) [Decidable q]`.

| Before | After `rw [beq_iff_eq] at hab` | After `rw [decide_eq_true_eq]` |
|---|---|---|
| `hab : (a == b) = true ⊢ decide q = true` | `hab : a = b ⊢ decide q = true` | `hab : a = b ⊢ q` |

**W3: comparing two counts.** In a list of numbers, the copies of 7 are at most as many as the odd numbers. The
steps are R13, R14 with `intro n hn h7`, then R15 twice; `omega` closes the last goal:

```lean-goal
⊢ List.count 7 xs ≤ List.countP (fun n => decide (n % 2 = 1)) xs
⊢ List.countP (fun x => x == 7) xs ≤ List.countP (fun n => decide (n % 2 = 1)) xs
⊢ ∀ x ∈ xs, (x == 7) = true → decide (x % 2 = 1) = true
⊢ decide (n % 2 = 1) = true
⊢ n % 2 = 1
```

---

## Part 3 · `exact_of_no_collision`

Statement: if no other item of `s` shares the column of `x` in row `r`, then `estimate h (build h s) x = s.count x`.
One such row is enough. `never_under` gives one inequality. For the other, the minimum is at most the counter of
row `r`, and that counter counts only copies of `x`. R13–R15 are used again, now in the other direction.

**R16 · `apply le_antisymm`** changes the **goal list**: an equation becomes two inequalities. Placeholders:
`(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ a ≤ b`, `⊢ b ≤ a` |

**R17 · `have h1 : minimum ≤ f i := Finset.inf'_le _ (Finset.mem_univ i)`, then `apply le_trans h1`** changes the
**context**, then the **goal**. `Finset.inf'_le` says that a minimum is at most each value. It needs a proof that
`i` is in the set, and `Finset.mem_univ i` proves that for `Finset.univ`, the set of all elements. `le_trans` is
`a ≤ b → b ≤ c → a ≤ c`; given `h1`, it leaves the second inequality. Placeholders:
`{ι : Type} [Fintype ι]` (ι is finite; `Fin d` qualifies), `(f : ι → ℕ) (i : ι) (b : ℕ)`.

| Before | After `have h1 …` | After `apply le_trans h1` |
|---|---|---|
| `⊢ Finset.univ.inf' hS f ≤ b` | `h1 : Finset.univ.inf' hS f ≤ f i ⊢ Finset.univ.inf' hS f ≤ b` | `⊢ f i ≤ b` |

The type you write after `h1 :` may use a defined name for the minimum; Lean unfolds it to check the proof (W4).

**R18 · `by_contra hne`** changes the **goal and the context**: assume the negated goal and derive `False`.
Placeholders: `(q : Prop)`. `a ≠ b` means `a = b → False`, so a hypothesis `g : a ≠ b` applied to a proof
`e : a = b` proves `False`: `exact g e`.

| Before | After |
|---|---|
| `⊢ q` | `hne : ¬q ⊢ False` |

**W4: a minimum is `b` if every value is at least `b` and one value is `b`.** `cheapest price` is
the minimum of `price : Fin n → ℕ`. R16 gives two goals. The first uses R17 at the index `k` with
`hk : price k = b`; the second uses R7 and R12.

| Before | After R16 |
|---|---|
| `hb : ∀ (i : Fin n), b ≤ price i, hk : price k = b ⊢ cheapest price = b` | `⊢ cheapest price ≤ b`, `⊢ b ≤ cheapest price` |

---

## Traps

- `induction s with` without `generalizing C` gives an `ih` about the table `C` only. After R3 the fold starts from
  `addItem h C y`, and `rw [ih]` reports "Did not find an occurrence of the pattern" (R1, W2).
- `rw [decide_eq_true_eq]` on a condition inside an `if` fails with "motive is not type correct". Use
  `simp only [decide_eq_true_eq]` (R8).
- Without R8, `split_ifs` treats `q` and `decide q = true` as two conditions and gives four goals. `omega` cannot
  close the two contradictory ones.
- Unfold `addItem` before `split_ifs`. Otherwise `omega` sees the updated counter as an unknown number and fails.
- `split_ifs ; omega` runs `omega` on the first goal only. Write `split_ifs <;> omega`.
- `have h1 := Finset.inf'_le _ (Finset.mem_univ r)` without a type fails with "typeclass instance problem is
  stuck": Lean cannot tell which function the minimum is over. Write the inequality after `h1 :` (R17).
- `rw [helper]` needs a counter `build h s r j` in the goal. The goal `estimate h (build h s) x ≤ …` shows none, so
  use R12 or R17 first.
- No single call of `simp`, `aesop` or `omega` proves any of the three theorems. `grind` and `try?` are banned
  because `grind` finishes the cases of an induction by itself, and those cases are the exercise.
- Going through the list from the front needs `generalizing C`. Induction from the end, `induction s using
  List.reverseRecOn`, does not: there the last step of the fold is `addItem` applied to the finished table. That
  route is also valid, but it needs lemmas about `++`, which the entries here do not cover.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a list, any start value | `induction xs generalizing b with`, then `\| nil => …` and `\| cons x xs ih => …` | R1 |
| fold over `[]` / over `x :: xs` | `rw [List.foldl_nil]` / `rw [List.foldl_cons]` | R2, R3 |
| count over `[]` / over `x :: xs` | `rw [List.countP_nil, add_zero]` / `rw [List.countP_cons]` | R4, R5 |
| use `ih : ∀ b, …` or a proved theorem | `rw [ih]` / `rw [foldl_counter]` | R6 |
| replace a name by its definition | `unfold d` | R7 |
| `decide q = true → q` inside an `if` | `simp only [decide_eq_true_eq]` | R8 |
| split `if`s and finish with arithmetic | `split_ifs <;> omega` | R9, R10 |
| `0 + n → n` | `rw [zero_add]` | R11 |
| `a ≤ minimum` | `apply Finset.le_inf'`, then `intro i _` | R12 |
| `minimum ≤ f i` | `have h1 : … := Finset.inf'_le _ (Finset.mem_univ i)` | R17 |
| `count → countP` | `rw [List.count_eq_countP]` | R13 |
| compare two counts | `apply List.countP_mono_left`, then `intro x hx hp` | R14 |
| Boolean test → proposition | `rw [beq_iff_eq] at h` / `rw [decide_eq_true_eq]` | R15 |
| equation → two inequalities | `apply le_antisymm` | R16 |
| go through an inequality | `apply le_trans h1` | R17 |
| assume the opposite | `by_contra hne` | R18 |
| see the state | infoview | |
