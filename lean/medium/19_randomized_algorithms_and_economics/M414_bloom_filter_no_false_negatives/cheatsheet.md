# M414 · A Bloom filter has no false negatives: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** induction over a fold whose start value
changes, functions changed at one place (`Function.update`), the list of all indices (`List.finRange`), and
Boolean tests on lists (`List.all`, `List.any`).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal. `P : Prop → Prop` means that the part itself is a proposition, for example one side of an `↔`.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[DecidableEq ι]` is a
  requirement on `ι` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `B j` | bit `j` of the filter `B`, a `Bool` |
| `B j = true` | the proposition "bit `j` is set". `↔` and `∨` connect propositions, so the `= true` is written out |
| `h i x` | the bit position that hash function `i` gives to the key `x` |
| `List.foldl f b xs`, `xs.foldl f b` | start with `b` and apply `f` for each item of `xs`, from left to right |
| `Function.update B a v` | the function `B`, except that its value at `a` is `v` |
| `List.finRange k` | the list of all elements of `Fin k`: `0, 1, …, k - 1` |
| `l.all p`, `l.any p` | the Boolean tests "every item passes `p`" and "some item passes `p`" |
| `∃ x ∈ l, q x` | short for `∃ x, x ∈ l ∧ q x`. A proof is `⟨x, proof of x ∈ l, proof of q x⟩` |
| `x_1` | a bound variable that Lean renamed because `x` is already in the context. Its name can come from a lemma (after R5, for example), so read its type from the place where it stands: in `h x_1 x` it is a hash index, in `h i x_1` a key |
| `a✝` | a hypothesis without a name you can type; `intro` gives names |

The definitions in words:

- A filter is a function `B : Fin m → Bool`: one bit for each of the `m` positions. `empty` has all bits `false`.
- `h : Fin k → α → Fin m` holds the `k` hash functions: `h i x` is the position that hash function `i` gives to the
  key `x : α`.
- `addKey h B x` writes `true` at the `k` positions of `x`, one after the other.
- `build h s` does this for each key of the list `s`, starting from `empty`.
- `query h B x` tests whether all `k` positions of `x` are `true`. A key that is not in `s` can also pass, when other
  keys have set all its positions (a *false positive*). A key of `s` always passes: no *false negatives*.

---

## Part 0 · your helper theorems

The SKELETONs describe three helpers. Write them outside the `BEGIN SPEC`/`END SPEC` regions, each above the
theorem that uses it. Helper 1 is about the fold inside `addKey` (over hash indices), helper 2 about the fold
inside `build` (over keys), and helper 3 is helper 2 for the start filter `empty`.

### Induction on a list, with a start value that changes

**R1 · `induction xs with …`** changes the **goal list and the context**: one goal for `[]` and one for
`x :: xs`, which also gets the induction hypothesis `ih`. The goal starts with `∀ b`, so `ih` holds for every
`b`. Write `intro b` inside each case, not before `induction`. Placeholders:
`{α β : Type} (Q : List α → β → Prop) (xs : List α)`.

```lean
induction xs with
| nil => …
| cons x xs ih => …
```

| Before | After (`nil`) | After (`cons`) |
|---|---|---|
| `⊢ ∀ (b : β), Q xs b` | `⊢ ∀ (b : β), Q [] b` | `x : α, xs : List α, ih : ∀ (b : β), Q xs b ⊢ ∀ (b : β), Q (x :: xs) b` |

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

**R4 · `rw [ih]`** with `ih : ∀ b, F b ↔ G b` changes the **goal**. `rw` uses an `↔` like an equation, and it
finds the right `b` itself, here `b := f b x`. A theorem you proved earlier works the same way:
`rw [my_helper]`. Placeholders: `{α β : Type} (F G : β → Prop) (f : β → α → β) (b : β) (x : α)`.

| Before | After |
|---|---|
| `ih : ∀ (b : β), F b ↔ G b ⊢ P (F (f b x))` | `⊢ P (G (f b x))` |

**R5 · `rw [List.exists_mem_cons_iff]`** changes the **goal**: some item of `a :: l` has the property iff `a`
has it or some item of `l` has it. Placeholders: `{α : Type} (p : α → Prop) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (∃ x ∈ a :: l, p x)` | `⊢ P (p a ∨ ∃ x ∈ l, p x)` |

### Reading a function after one write

**R6 · `by_cases hq : q`** changes the **goal list and the context**: the same goal twice, once with `q` and
once with `¬q`. Placeholders: `(q G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hq : q ⊢ G`, `hq : ¬q ⊢ G` |

**R7 · `rw [Function.update_self]`** changes the **goal**: reading the place that was written gives the new
value. The two places must be the same term, so rewrite with an equation such as `hj : h i x = j` first.
Placeholders: `{ι β : Type} [DecidableEq ι] (f : ι → β) (a : ι) (v : β)` (`DecidableEq`: equality can be
computed; `ℕ` and `Fin m` qualify).

| Before | After |
|---|---|
| `⊢ P (Function.update f a v a)` | `⊢ P v` |

**R8 · `rw [Function.update_of_ne hne]`** changes the **goal**: reading any other place gives the old value. The
lemma is `b ≠ a → Function.update f a v b = f b`: the place you read comes first. If you have
`hab : ¬a = b` (the same as `a ≠ b`), `Ne.symm hab` is the proof of `b ≠ a`. Placeholders as in R7, and `(b : ι)`.

| Before | After `rw [Function.update_of_ne (Ne.symm hab)]` |
|---|---|
| `hab : ¬a = b ⊢ P (Function.update f a v b)` | `⊢ P (f b)` |

**R9 · `simp`, `simp [hq]`** change the **goal** or close it. `simp` removes the trivial parts of `∨` and `∃`:
`true = true` and `a = a` are true, `false = true` is false, and nothing is in `[]`. Give it `hq : ¬q` to remove
`q` as well. If both sides of the `↔` are then the same, the goal is closed. To see through a definition, name
it: `simp [d]`. Placeholders: `{α : Type} (A B q : Prop) (p : α → Prop) (a : ℕ)`.

| Before | Write | After |
|---|---|---|
| `⊢ A ↔ A ∨ ∃ x ∈ [], p x` | `simp` | no goals |
| `⊢ true = true ∨ A ↔ B ∨ a = a ∨ A` | `simp` | no goals |
| `hq : ¬q ⊢ B ∨ A ↔ B ∨ q ∨ A` | `simp [hq]` | no goals |
| `⊢ P (false = true ∨ A)` | `simp` | `⊢ P A` |

### Worked combinations (W1–W3, on objects that are not the exercise's)

`alarm on n` is `on || decide (100 < n)`: an alarm that stays on once a reading is above 100.
The fact `alarm_iff` says `alarm on n = true ↔ on = true ∨ 100 < n`.

**W1: the start value is arbitrary.** The statement is
`∀ on, xs.foldl alarm on = true ↔ on = true ∨ ∃ t ∈ xs, 100 < t`. The `cons` case after `intro on`, then R3, R4,
`rw [alarm_iff]` and R5; `rw [or_assoc]` (R12) makes both sides the same, and `rw` then closes the goal:

```lean-goal
⊢ List.foldl alarm on (n :: xs) = true ↔ on = true ∨ ∃ t ∈ n :: xs, 100 < t
⊢ List.foldl alarm (alarm on n) xs = true ↔ on = true ∨ ∃ t ∈ n :: xs, 100 < t
⊢ (alarm on n = true ∨ ∃ t ∈ xs, 100 < t) ↔ on = true ∨ ∃ t ∈ n :: xs, 100 < t
⊢ ((on = true ∨ 100 < n) ∨ ∃ t ∈ xs, 100 < t) ↔ on = true ∨ ∃ t ∈ n :: xs, 100 < t
⊢ ((on = true ∨ 100 < n) ∨ ∃ t ∈ xs, 100 < t) ↔ on = true ∨ 100 < n ∨ ∃ x ∈ xs, 100 < x
```

**W2: the start value is fixed to `false`.** After R3 the induction hypothesis is about the start value
`false`, but the goal is about `alarm false n`, so `rw [ih]` fails. Prove the general statement first (W1), then
use it.

| `cons` case after R3 |
|---|
| `ih : List.foldl alarm false xs = true ↔ ∃ t ∈ xs, 100 < t ⊢ List.foldl alarm (alarm false n) xs = true ↔ ∃ t ∈ n :: xs, 100 < t` |

**W3: one write, then a read.** `price : ℕ → ℕ` is a price table, and the goal is
`0 < Function.update price a 5 b ↔ 0 < price b ∨ a = b`. Split on `a = b` (R6). In the first case use `rw [hab]`
and R7, in the second R8. R9 closes both.

| Case after R6 | After `rw [hab]`, or R8 | After R7 |
|---|---|---|
| `hab : a = b ⊢ 0 < Function.update price a 5 b ↔ 0 < price b ∨ a = b` | `⊢ 0 < Function.update price b 5 b ↔ 0 < price b ∨ b = b` | `⊢ 0 < 5 ↔ 0 < price b ∨ b = b` |
| `hab : ¬a = b ⊢ 0 < Function.update price a 5 b ↔ 0 < price b ∨ a = b` | `⊢ 0 < price b ↔ 0 < price b ∨ a = b` | |

---

## Part 1 · `addKey_apply`

Statement: `addKey h B x j = true ↔ B j = true ∨ ∃ i, h i x = j`. After adding `x`, bit `j` is set iff it was set
before or some hash function sends `x` to `j`. Helper 1 says this for a fold over any list of hash indices, and
`addKey` is that fold for the list of all indices.

The theorem ends in `:=`, so a tactic proof starts with `by`: replace `sorry` with `by`, and write the tactics
indented below it.

**R10 · `unfold d`** changes the **goal**: a defined name is replaced by its body, with the arguments filled in.
Placeholders: `bump`, defined by `def bump (a : ℕ) (f : ℕ → ℕ) : ℕ → ℕ := Function.update f a 5`;
`(a b : ℕ) (f : ℕ → ℕ)`.

| Before | After |
|---|---|
| `⊢ P (bump a f b)` | `⊢ P (Function.update f a 5 b)` |

**R11 · `simp only [List.mem_finRange, true_and]`** changes the **goal**: every `i : Fin k` is in
`List.finRange k`, so the condition `i ∈ List.finRange k` becomes `True`, and `True ∧ q` becomes `q`.
Placeholders: `(k : ℕ) (p : Fin k → Prop)`. Plain `simp` does this too.

| Before | After |
|---|---|
| `⊢ P (∃ i ∈ List.finRange k, p i)` | `⊢ P (∃ i, p i)` |

---

## Part 2 · `no_false_negatives`

Statement: if `x ∈ s`, then `query h (build h s) x = true`. Helper 2 is the induction of Part 0 once more, now
over the keys, with `addKey_apply` for one step. Helper 3 then says which bits of `build h s` are set: the
positions of the keys in `s`. The query reads only positions of `x`, and `x` is one of these keys.

**R12 · `rw [or_assoc]`** changes the **goal**: it regroups `∨` to the right. Placeholders: `(a b c : Prop)`.

| Before | After |
|---|---|
| `⊢ P ((a ∨ b) ∨ c)` | `⊢ P (a ∨ b ∨ c)` |

**R13 · `rw [List.all_eq_true]`, then `intro x hx`** changes the **goal**, then the **context**: a test on the
whole list becomes a statement about each item. Write `intro x _` if you do not need `x ∈ l`. Placeholders:
`{α : Type} (p : α → Bool) (l : List α)`.

| Before | After `rw` | After `intro x hx` |
|---|---|---|
| `⊢ l.all p = true` | `⊢ ∀ x ∈ l, p x = true` | `x : α, hx : x ∈ l ⊢ p x = true` |

**R14 · `exact ⟨a, ha, b, rfl⟩`** **closes** nested `∃` goals. The parts are, in order: the item `a`, the proof
`ha : a ∈ l`, the second value `b`, and the proof of the equation. `rfl` proves an equation whose two sides are
the same. With `refine` and `?_` you see what is left for the last part. Placeholders:
`{α β γ : Type} (f : β → α → γ) (l : List α) (a : α) (b : β) (ha : a ∈ l)`.

| Before | After `refine ⟨a, ha, b, ?_⟩` |
|---|---|
| `ha : a ∈ l ⊢ ∃ x ∈ l, ∃ y, f y x = f b a` | `⊢ f b a = f b a` |

---

## Part 3 · `build_eq_union`

Statement: `build h s j = s.any fun x => build h [x] j`. Bit `j` of the filter of `s` is the OR, over the keys `x`
of `s`, of bit `j` of the filter of the one-key list `[x]`. Turn the equation of Booleans into an `↔`, then use
helper 3 on both sides.

**R15 · `rw [Bool.eq_iff_iff]`** changes the **goal**: two Booleans are equal iff they are `true` in the same
cases. Placeholders: `(a b : Bool)`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ a = true ↔ b = true` |

**R16 · `rw [List.any_eq_true]`** changes the **goal**: the test "some item passes" becomes an `∃`.
Placeholders: `{α : Type} (p : α → Bool) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (l.any p = true)` | `⊢ P (∃ x ∈ l, p x = true)` |

**R17 · `simp only [lemma]`** changes the **goal**. It rewrites with the lemma everywhere, also under `∃ x` and
`∀ x`, where `rw` fails (Traps). The second step removes the one-element list: `List.mem_singleton` is
`x ∈ [a] ↔ x = a`, and `exists_eq_left` is `(∃ x, x = a ∧ p x) ↔ p a`. Placeholders:
`{α : Type} (F p : α → Prop) (l : List α) (hF : ∀ a, F a ↔ ∃ x ∈ [a], p x)`.

| Before | After `simp only [hF]` | After `simp only [List.mem_singleton, exists_eq_left]` |
|---|---|---|
| `⊢ P (∃ a ∈ l, F a)` | `⊢ P (∃ a ∈ l, ∃ x ∈ [a], p x)` | `⊢ P (∃ a ∈ l, p a)` |

**W4: an equation between two Boolean tests.** Testing each one-element list `[x]` is the same as testing each
`x`. The steps are R15, R16 for the left side, R16 for the right side, then R17 with `List.any_eq_true` for the
test under `∃ x`. The second half of R17 closes the last goal:

```lean-goal
⊢ xs.any p = xs.any fun x => [x].any p
⊢ xs.any p = true ↔ (xs.any fun x => [x].any p) = true
⊢ (∃ x ∈ xs, p x = true) ↔ (xs.any fun x => [x].any p) = true
⊢ (∃ x ∈ xs, p x = true) ↔ ∃ x ∈ xs, [x].any p = true
⊢ (∃ x ∈ xs, p x = true) ↔ ∃ x ∈ xs, ∃ x_1 ∈ [x], p x_1 = true
```

---

## Traps

- A helper about the start filter `empty` only cannot be proved by this induction: after R3 the fold starts from
  `addKey h empty x`, and `rw [ih]` reports "Did not find an occurrence of the pattern" (W2). Put `∀ B` in the
  statement.
- The same message with a goal that still starts with `∀ (B : …)` means that you skipped `intro B`: `rw` cannot
  rewrite under `∀`.
- `rw` cannot rewrite under `∃ x` either. When `build h [x] j` stands under `∃ x`, `rw` with your helper reports
  "Did not find an occurrence of the pattern". Use `simp only` (R17).
- `rw [Function.update_of_ne hj]` with `hj : ¬h i x = j` fails: it looks for a read at `h i x`, but the goal reads
  at `j`. Turn `hj` around: `Ne.symm hj` (R8).
- `rw [Function.update_self]` fails while the two places are written differently (`h i x` and `j`), even if
  `hj : h i x = j` is in the context. Do `rw [hj]` first (R7).
- A bare `simp` in the case `hj : ¬h i x = j` reports "`simp` made no progress": it does not look at the context.
  Write `simp [hj]` (R9).
- In helper 3, `simp` without the definition of the all-`false` filter stops at `empty j = true → …`. Write
  `simp [empty]`.
- `rw` does not look inside your definitions. `unfold` `addKey`, `build` or `query` before you use a fact about
  `foldl` or `all`.
- `rw [List.any_eq_true]` needs `… = true` in the goal. In `build_eq_union` the goal is an equation of two Booleans
  at first, so R15 comes before R16.
- One-shot automation (`simp`, `aesop`, `grind`, `try?`) proves none of the three theorems: the facts about the
  folds need inductions with more general statements.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a list | `induction xs with`, then `\| nil => …` and `\| cons x xs ih => …` | R1 |
| fold over `[]` / over `x :: xs` | `rw [List.foldl_nil]` / `rw [List.foldl_cons]` | R2, R3 |
| use `ih : ∀ b, …` or a helper theorem | `rw [ih]` / `rw [my_helper]` | R4 |
| `∃` over `a :: l` | `rw [List.exists_mem_cons_iff]` | R5 |
| is it the place just written? | `by_cases hj : a = b` | R6 |
| read the written place / another place | `rw [hj, Function.update_self]` / `rw [Function.update_of_ne (Ne.symm hj)]` | R7, R8 |
| clean up `∨` and close the `↔` | `simp` / `simp [hj]` | R9 |
| replace a name by its definition | `unfold d` | R10 |
| `∃ i ∈ List.finRange k → ∃ i` | `simp only [List.mem_finRange, true_and]` | R11 |
| `(a ∨ b) ∨ c → a ∨ b ∨ c` | `rw [or_assoc]` | R12 |
| `l.all p = true` | `rw [List.all_eq_true]`, then `intro x hx` | R13 |
| prove nested `∃` | `exact ⟨a, ha, b, rfl⟩` | R14 |
| equation of Booleans → `↔` | `rw [Bool.eq_iff_iff]` | R15 |
| `l.any p = true` | `rw [List.any_eq_true]` | R16 |
| rewrite under `∃ x` / `∀ x` | `simp only [lemma]` | R17 |
| `∃ x ∈ [a], p x → p a` | `simp only [List.mem_singleton, exists_eq_left]` | R17 |
| see the state | infoview | |
