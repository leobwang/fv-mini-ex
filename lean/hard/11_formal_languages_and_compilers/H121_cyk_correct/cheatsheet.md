# H121 · The CYK table is correct: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `inductive`, `induction` and `cases`. M200
(Chomsky normal form) is good preparation: it has the same `CNF` and `Gen`. Nothing is imported from it.
**New here:** proofs about a search written with `List.any`, segments of a list (`take`, `drop`), and splitting
a proof of an inductive predicate whose argument is not a variable (`generalize`).

**The model.**

- **A grammar** `g : CNF N T` is two lists of rules and a start symbol. `(A, B, C) ∈ g.bin` is the rule
  `A → B C`, and `(A, a) ∈ g.term` is the rule `A → a`. No rule produces the empty word.
- **`Gen g A w`** says that the nonterminal `A` generates the word `w`. A proof of it is a parse tree. It has
  two constructors: `Gen.term A a h` for a word of one letter, and `Gen.bin A B C u v h hB hC` for `u ++ v`,
  where `hB : Gen g B u` and `hC : Gen g C v`.
- **`table g w n len i A : Bool`** is the entry for the segment of `len` letters from position `i`, when the rows
  `1` to `n` are filled. CYK is dynamic programming: a program stores the rows. Here `table` is a recursive
  function, so it recomputes shorter rows instead of storing them. The values are the same, and the proof
  is only about the values.
- **`len ≤ n` is a hypothesis of the theorem.** An entry for a segment longer than `n` can be `false` although
  the segment is generated.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), gives
the lemma's statement and the types of the placeholders, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal. A lemma used with `rw` on the goal also works on a hypothesis: `rw [lemma] at h`.
- `Q` is a goal that the step does not touch. `k` is a hypothesis that only finishes the example.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `List.drop i w` | `w.drop i`: the word without its first `i` letters |
| `List.take len (List.drop i w)` | `(w.drop i).take len`: the segment of `len` letters from position `i` |
| `w[i]?` | the letter at position `i`: `some a`, or `none` after the end |
| `o.toList` | an optional value as a list: `[a]` for `some a`, and `[]` for `none` |
| `List.range len` | the list `[0, 1, …, len - 1]` |
| `l.any fun x => …` | `true` if some element of `l` passes the test |
| `match x with \| (X, a) => …` | the test `fun (X, a) => …` before it is given a pair |
| `x.1`, `x.2.1`, `x.2.2` | the parts of a triple `x`, here `A`, `B` and `C` of a rule; `simp only` (R24) writes a `match` on `x` this way |
| `X == A`, `b && c`, `decide p` | `Bool` versions of `X = A`, "and", and the proposition `p` |
| `min a b` | the smaller of `a` and `b` |
| `¬len ≤ n` | `¬(len ≤ n)` |
| `a✝`, `h✝` | a value or hypothesis without a usable name, for example an old `h` that a new `h` replaced |

---

## Part 1 · `gen_ne_nil` (milestone 1)

Statement: a generated word is not empty. The guide's inductive predicate is `Threes n`, "`n` is a sum of one or
more threes", with constructors `three : Threes 3` and `add a b ha hb : Threes (a + b)`.

**R1 · `induction h with`** on a proof `h : Threes n` changes the **goal list**: one goal per constructor. Each
argument of the constructor that is itself a `Threes` gives one induction hypothesis. Placeholders:
`(Q : ℕ → Prop) (n : ℕ) (h : Threes n)`.

| Before | After |
|---|---|
| `h : Threes n ⊢ Q n` | `⊢ Q 3`, `iha : Q a, ihb : Q b ⊢ Q (a + b)` |

**R2 · `List.cons_ne_nil a l`** **closes** the goal `a :: l ≠ []`. The word `[a]` is `a :: []`, so there `l` is
`[]`. Placeholders: `{α : Type} (a : α) (l : List α)`.

**R3 · `List.append_ne_nil_of_left_ne_nil h t`** changes the **goal**: `s ++ t` is not empty because `s` is not.
Placeholders: `{α : Type} (s t : List α) (h : s ≠ [])`.

| Before | After |
|---|---|
| `⊢ s ++ t ≠ []` | `⊢ s ≠ []` |

---

## Part 2 · `segment_split` (milestone 2)

Statement: for `k ≤ len`, a segment is its first `k` letters followed by the segment of `len - k` letters that
starts at position `i + k`.

**R4 · `obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h`** changes the **context and the goal**. The lemma is
`a ≤ n → ∃ m, n = a + m`. The pattern `rfl` replaces `n` by `a + m` everywhere, so subtraction becomes easy.
Placeholders: `(a n : ℕ) (P : ℕ → Prop) (h : a ≤ n)`.

| Before | After |
|---|---|
| `h : a ≤ n ⊢ P n` | `m : ℕ, h : a ≤ a + m ⊢ P (a + m)` |

**R5 · `rw [List.take_add]`** changes the **goal**: the first `a + b` elements are the first `a`, then the next
`b`. Placeholders: `{α : Type} (l : List α) (a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.take (a + b) l)` | `⊢ P (List.take a l ++ List.take b (List.drop a l))` |

**R6 · `rw [List.drop_drop]`** changes the **goal**: leaving out `a` and then `b` elements is leaving out `a + b`.
Placeholders: `{α : Type} (l : List α) (a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.drop b (List.drop a l))` | `⊢ P (List.drop (a + b) l)` |

**R7 · `rw [Nat.add_sub_cancel_left]`** changes the **goal**. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (a + b - a)` | `⊢ P b` |

---

## Part 3 · `segment_one` (milestone 3)

Statement: the segment of length 1 at position `i` is `[a]` exactly when `w[i]? = some a`.

**R8 · `rw [List.take_one]`** changes the **goal**: the list of the first element becomes the optional first
element `l.head?`, turned into a list. Placeholders: `{α : Type} (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.take 1 l)` | `⊢ P l.head?.toList` |

**R9 · `rw [List.head?_drop]`** changes the **goal**: the first element after leaving out `i` elements is the one at
position `i`. Placeholders: `{α : Type} (l : List α) (i : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.drop i l).head?` | `⊢ P l[i]?` |

**R10 · `cases e with`** changes the **goal list**: one goal per constructor of the type of `e`. The term `e` need
not be a variable. For an `Option` the cases are `| none` and `| some b`; for a list variable they are `| nil`
and `| cons b l`. Placeholders: `{α : Type} (l : List α) (i : ℕ)`, with `e` the term `l[i]?`.

| Before | After |
|---|---|
| `⊢ P l[i]?` | `⊢ P none`, `b : α ⊢ P (some b)` |

---

## Part 4 · `split_of_gen` (milestone 4)

Statement: let `u ++ v` be the segment `(w.drop i).take len`, with `u` and `v` generated. Then
`0 < u.length < len`, `u` is the segment of its own length at `i`, and `v` is the rest of the segment.

**R11 · `List.length_pos_iff`** is `0 < l.length ↔ l ≠ []`. With `rw` it changes the **goal**. If you already have
`h : l ≠ []`, the term `List.length_pos_iff.mpr h` is the proof of `0 < l.length`. Placeholders:
`{α : Type} (l : List α)`.

| Before | After |
|---|---|
| `⊢ 0 < l.length` | `⊢ l ≠ []` |

**R12 · `have hl := congrArg List.length h`** changes the **context**: equal lists have equal lengths.
Placeholders: `{α : Type} (s t : List α) (h : s = t)`.

| Before | After |
|---|---|
| `h : s = t ⊢ Q` | `h : s = t, hl : s.length = t.length ⊢ Q` |

**R13 · `List.length_append`, `List.length_take`, `List.length_drop`, `List.length_singleton`** change the
**goal**: a length becomes a number. `take a` gives at most `a` elements, and fewer if the list is shorter; this
is the `min`. Placeholders: `{α : Type} (l s t : List α) (x : α) (a b : ℕ)`.

| Before | Step | After |
|---|---|---|
| `⊢ P (s ++ t).length` | `rw [List.length_append]` | `⊢ P (s.length + t.length)` |
| `⊢ P (List.take a (List.drop b l)).length` | `rw [List.length_take]` | `⊢ P (min a (List.drop b l).length)` |
| `⊢ P (min a (List.drop b l).length)` | `rw [List.length_drop]` | `⊢ P (min a (l.length - b))` |
| `⊢ P [a].length` | `rw [List.length_singleton]` | `⊢ P 1` |

**R14 · `omega`** **closes** a goal of linear arithmetic over `ℕ` and `ℤ`. It uses every arithmetic hypothesis,
and it knows `min`, subtraction in `ℕ` and `3 ∣ n`. Hypotheses that contradict each other close any goal. It
does not know what `take` does to a length: use R13 first.

| State that `omega` closes |
|---|
| `hy : 0 < y, hl : x + y = min a (c - b) ⊢ x < a` |
| `h1 : 1 ≤ n, h0 : n ≤ 0 ⊢ Q` |

**R15 · `h.le`** for `h : a < b` is the proof of `a ≤ b`. With `have` it changes the **context**; you can also
write it directly as the argument of a lemma that asks for `≤`. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `h : a < b ⊢ Q` | `h : a < b, h' : a ≤ b ⊢ Q` |

**R16 · `obtain ⟨h₁, h₂⟩ := List.append_inj h hl`** changes the **context**. The lemma is
`s₁ ++ t₁ = s₂ ++ t₂ → s₁.length = s₂.length → s₁ = s₂ ∧ t₁ = t₂`: without the second premise the two lists
could be cut in different places. Placeholders: `{α : Type} (s₁ t₁ s₂ t₂ : List α)`.

| Before | After |
|---|---|
| `h : s₁ ++ t₁ = s₂ ++ t₂, hl : s₁.length = s₂.length ⊢ Q` | `h₁ : s₁ = s₂, h₂ : t₁ = t₂ ⊢ Q` |

**W6: an equation of lists gives an equation of numbers.** For `h : l ++ r = [7] ++ List.take 5 l`, R12 and R13
give `hl : l.length + r.length = 1 + min 5 l.length`. Then `omega` closes the goal:

```lean-goal
⊢ r.length ≤ 6
```

---

## Part 5 · `table_correct`

Statement: for `1 ≤ len ≤ n` and `i + len ≤ w.length`, the entry `table g w n len i A` is `true` exactly when `A`
generates the segment `(w.drop i).take len`.

### Following the program

**R17 · `induction b generalizing m with`** changes the **goal list**: a goal for `0` and one for `b + 1`. The
induction hypothesis holds for **every** `m`. A hypothesis that mentions `b` or `m` becomes a premise of `ih`.
Several variables are listed one after the other: `generalizing m x y`. Placeholders:
`(Q R : ℕ → ℕ → Prop) (b m : ℕ) (h : R b m)`.

| Before | After |
|---|---|
| `h : R b m ⊢ Q b m` | `h : R 0 m ⊢ Q 0 m`, `ih : ∀ (m : ℕ), R b m → Q b m, h : R (b + 1) m ⊢ Q (b + 1) m` |

**R18 · `rw [f]`** for a definition `f` changes the **goal**: it replaces a call by the body of the equation that
matches. The guide's `mod2 : ℕ → ℕ → ℕ` has the equations `mod2 0 m = m` and
`mod2 (b + 1) m = if m ≤ 1 then m else mod2 b (m - 2)`. Placeholders: `(b m : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (mod2 (b + 1) m)` | `⊢ P (if m ≤ 1 then m else mod2 b (m - 2))` |

**R19 · `by_cases h : p`** changes the **goal list**: once with `h : p`, once with `h : ¬p`. Placeholders:
`(p G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : p ⊢ G`, `h : ¬p ⊢ G` |

**R20 · `rw [if_pos h]`, `rw [if_neg h]`** change the **goal**: an `if` becomes the branch that `h` selects.
Placeholders: `{α : Type} (p : Prop) [Decidable p] (x y : α)`. `[Decidable p]` says that Lean can compute whether
`p` holds; `≤` and `=` on `ℕ` qualify.

| Before | Step | After |
|---|---|---|
| `h : p ⊢ P (if p then x else y)` | `rw [if_pos h]` | `⊢ P x` |
| `h : ¬p ⊢ P (if p then x else y)` | `rw [if_neg h]` | `⊢ P y` |

**R21 · `subst h`** changes the **context and the goal**: for `h : n = 3` with a variable `n`, it writes `3` for `n`
everywhere. Placeholders: `(n : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : n = 3 ⊢ P n` | `⊢ P 3` |

**W2: a function with a bound on its steps.** `mod2 b m = m % 2` when `m ≤ b`. The function calls itself with
`m - 2`, so the induction needs `generalizing m` (R17). After R18, R19 and R20 the second case is

```lean-goal
⊢ mod2 b (m - 2) = m % 2
```

and `ih` at `m - 2` applies, because `omega` proves its premise `m - 2 ≤ b`.

### Searches with `any`

**R22 · `obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h`** changes the **context**. The lemma is
`l.any p = true ↔ ∃ x, x ∈ l ∧ p x = true`. From left to right it gives you an element that passes the test. For a
list of pairs, write `⟨⟨x, y⟩, hx, hp⟩` to split the pair at the same time, and `⟨⟨x, y, z⟩, hx, hp⟩` for triples.
Placeholders: `{α β : Type} (p : α → Bool)`.

| Before | After |
|---|---|
| `h : l.any p = true ⊢ Q` | `x : α, hx : x ∈ l, hp : p x = true ⊢ Q` |
| `h : l.any p = true ⊢ Q` | `x : α, y : β, hx : (x, y) ∈ l, hp : p (x, y) = true ⊢ Q` |

**R23 · `refine List.any_eq_true.mpr ⟨x, hx, ?_⟩`** changes the **goal**: from right to left, you choose the element
`x`, prove `x ∈ l`, and have to show that `x` passes the test. Placeholders: `{α : Type} (l : List α) (x : α)`.

| Before | After |
|---|---|
| `hx : x ∈ l ⊢ l.any p = true` | `hx : x ∈ l ⊢ p x = true` |

**R24 · `simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]`** changes the **goal**, or a hypothesis with
`at h`: a `Bool` test becomes propositions. `&&` becomes `∧`, `==` becomes `=`, and `decide p` becomes `p`. You need
only the names for the operators that occur. Placeholders: `(p : Prop) [Decidable p] (x y : ℕ) (b : Bool)`.

| Before | After |
|---|---|
| `⊢ (decide p && (x == y && b)) = true` | `⊢ p ∧ x = y ∧ b = true` |

`&&` groups to the left, so `a && b && c` becomes `(a ∧ b) ∧ c`, and its pattern is `⟨⟨ha, hb⟩, hc⟩`.

**R25 · `rw [List.mem_range]`** changes the **goal**. The lemma is `k ∈ List.range n ↔ k < n`. If you have
`h : k < n`, the term `List.mem_range.mpr h` is the proof of membership. Placeholders: `(k n : ℕ)`.

| Before | After |
|---|---|
| `⊢ k ∈ List.range n` | `⊢ k < n` |

**R26 · `obtain ⟨rfl, h₂⟩ := h`** changes the **context and the goal**. In a pattern, `rfl` stands for an equation
between a variable and something else. The equation is used at once, and one of the two names disappears.
Placeholders: `{α : Type} (x a : α) (q : Prop)`.

| Before | After |
|---|---|
| `h : x = a ∧ q ⊢ P a` | `h₂ : q ⊢ P x` |

**W3: a search finds something exactly when there is something to find.** `isSquare m` tries every `k` below `m`
with the test `decide (1 < k) && k * k == m`. Direction → takes the search apart with R22, R25 and R24; direction ←
builds it with R23, and `simp` closes the test:

```lean-goal
⊢ (decide (1 < k) && k * k == m) = true
```

**W4: a search through a list of pairs.** The test is written `fun (a, p) => a == x && p == 0`. After R22 the
hypothesis is a `match` on a pair that is already known. `simp only` with the names of R24 evaluates it:
`h : a = x ∧ p = 0`. Then `obtain ⟨rfl, rfl⟩ := h` leaves

```lean-goal
⊢ (a, 0) ∈ l
```

### Taking a generated word apart

**R27 · `generalize hs : e = s at h`, then `cases h with`** changes the **context**, then the **goal list**. `cases h`
needs a variable in the place where the constructors put `3` or `a + b`. `generalize` gives the term `e` the name
`s` and remembers this in `hs`. In each case `hs` then says what `e` looks like. Placeholders:
`(f : ℕ → ℕ) (n : ℕ)`, with `e` the term `f n`.

| Before | After `generalize` | After `cases h with` |
|---|---|---|
| `h : Threes (f n) ⊢ Q` | `hs : f n = s, h : Threes s ⊢ Q` | `hs : f n = 3 ⊢ Q`, `ha : Threes a, hb : Threes b, hs : f n = a + b ⊢ Q` |

**R28 · `h.symm`** for `h : a = b` is the equation turned round, `b = a`. With `have` it changes the **context**; you
can also write it directly as the argument of a lemma. After R27, `hs` has the segment on the left and `u ++ v` on
the right; milestone 4 asks for the opposite. Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `h : a = b ⊢ Q` | `h : a = b, h' : b = a ⊢ Q` |

**R29 · `(ih _ (by omega)).mp h`, `(ih _ (by omega)).mpr h`** change the **context** when used with `have`. `ih` is an
`↔` with values and premises in front of it. Give the values, then one proof for each premise, then the
direction: `.mp` is from left to right, `.mpr` from right to left. Lean fills in a value written `_` when `h`
determines it. Placeholders: `(n : ℕ) (R S : ℕ → Prop)`.

| Before | After |
|---|---|
| `ih : ∀ x ≤ n, R x ↔ S x, h : R (n - 1) ⊢ Q` | `h : R (n - 1), h' : S (n - 1) ⊢ Q` |

With several values and premises, write one `_` for each value and one `(by omega)` for each premise. For two of
each, `have h' := (ih _ _ (by omega) (by omega)).mpr h` does this, with `(n m : ℕ) (R S : ℕ → ℕ → Prop)`:

| Before | After |
|---|---|
| `ih : ∀ (x y : ℕ), 1 ≤ x → x + y ≤ n → (R x y ↔ S x y), h1 : 1 ≤ m, h2 : m + 3 ≤ n, h : S m 3 ⊢ Q` | `h : S m 3, h' : R m 3 ⊢ Q` |

In `table_correct`, `ih` has three values and three premises.

**R30 · `simp [h₁, h₂]`** **closes** a `Bool` test when you give a fact for each part. It proves parts such as
`x == x` by itself.

| State that `simp [h₁, h₂]` closes |
|---|
| `h₁ : b = true, h₂ : c = true ⊢ (x == x && b && c) = true` |

**W5: which case is possible?** From `h : Threes (m % 3 + 1)` show `m % 3 = 2`. After R27 the case `add` has
`hs : m % 3 + 1 = a + b`. Nothing there says that it is impossible. W1 (`three_dvd`, by R1) adds what is missing,
`h₁ : 3 ∣ a` and `h₂ : 3 ∣ b`, and `omega` closes the goal:

```lean-goal
⊢ m % 3 = 2
```

---

## Part 6 · `accepts_correct`

Statement: `accepts g w` is `true` exactly when the start symbol generates `w`. It is Part 5 at `n = len = w.length`
and `i = 0`, for a word that is not empty.

**R31 · `cases h`** on an equation that computes to `false = true` **closes** the goal. Lean evaluates the left side.
No constructor of `=` fits two different values.

| State that `cases h` closes |
|---|
| `h : (3 == 4) = true ⊢ Q` |

**R32 · `exact absurd h₁ h₂`** **closes** any goal from `h₁ : p` and `h₂ : ¬p`. `s ≠ t` is `¬(s = t)`, so for
`h : [] ≠ []` the proof is `absurd rfl h`. Placeholders: `(p Q : Prop)`.

| State that it closes | Write |
|---|---|
| `h₁ : p, h₂ : ¬p ⊢ Q` | `exact absurd h₁ h₂` |
| `h : [] ≠ [] ⊢ Q` | `exact absurd rfl h` |

**R33 · `rw [List.drop_zero, List.take_length]`** changes the **goal**: leaving out nothing and keeping everything
gives the list itself. Placeholders: `{α : Type} (l : List α)`.

| Before | After `rw [List.drop_zero]` | After `rw [List.take_length]` |
|---|---|---|
| `⊢ P (List.take l.length (List.drop 0 l))` | `⊢ P (List.take l.length l)` | `⊢ P l` |

---

## Traps

- **`cases h` on `h : Gen g A (List.take len (List.drop i w))`** fails with "Dependent elimination failed: Failed to
  solve equation `List.take len (List.drop i w) = [a✝]`". `induction h` fails too: "Index in target's type is not a
  variable". Use `generalize` first (R27).
- **`induction n` without `generalizing`** gives `ih : len ≤ n → (table g w n len i A = true ↔ …)`, about this one
  `len`, `i` and `A`. That is enough for an old row, but a new row needs `ih` for the parts. It is a dead end:
  start the induction again.
- **`rw [table]` works only on a row `0` or `n + 1`.** On `table g w n len i A` with a variable `n` it fails with
  "Failed to rewrite using equation theorems for `table`".
- **`Gen.bin` produces a word written `u ++ v`.** On the goal `Gen g A (List.take len (List.drop i w))`,
  `exact Gen.bin …` reports a type mismatch and `apply` "could not unify the conclusion". Rewrite the goal with
  milestone 2 first.
- **Milestone 2 asks for `k ≤ len`; do not give it `hk : k < len`.** `rw [segment_split w i hk]` reports no error,
  but it cuts one letter too late: on `ℕ`, `k < len` is by definition `k.succ ≤ len` (`k.succ` is `k + 1`), so Lean
  takes `k.succ` for `k`. In `table_correct` the goal becomes
  `Gen g X (List.take k.succ (List.drop i w) ++ …)`, and the error comes only later: "Application type mismatch",
  `hB` has type `table g w n k i B = true` "but is expected to have type `table g w n k.succ i B = true`". In
  `split_of_gen` it is `List.append_inj h hs` that fails. Write `hk.le` (R15).
- **`(by omega)` as that argument does not work either**, because nothing says yet which `k` you mean. In
  `split_of_gen`, "omega could not prove the goal", with an unknown `?m` in the list. In `table_correct` there is no
  error at the `rw`, but Lean cuts after `1` letter: the unknown `k` in `k ≤ len` is filled from the hypothesis
  `h1 : 1 ≤ len`. If you also have `2 ≤ len` as a hypothesis, the cut can be after `2`. With `hk.le` the hypothesis
  names the `k`.
- **`split_of_gen hB hC hs` with `hs` as R27 leaves it** fails with "Application type mismatch":
  `List.take 1 (List.drop i w) = u ++ v` "but is expected to have type `u ++ v = List.take …`". Write `hs.symm` (R28).
- **`rw [List.take_add]` needs a `+`.** On `List.take len …` it reports "Did not find an occurrence of the pattern".
  Use R4 first.
- **`hu : u = List.take u.length (List.drop i w)` has `u` on both sides.** `rw [hu] at h` replaces every `u` in `h`
  once. In `hB : Gen g B u` this is what you want. In `0 < u.length` it gives
  `0 < (List.take u.length (List.drop i w)).length`, which is worse than before.
- **`simp only` with `beq_iff_eq` turns `A == A` into `True`, not into `A = A`.** The goal is then `True ∧ …`, and
  `⟨rfl, …⟩` fails with "expected to have type `True`". Use `trivial` there, or close the test with R30.
- **`omega` treats a list length as an unknown number.** It does not know that `(List.take a l).length` is at most
  `a`. Rewrite with R13 first.
- **`grind` and `try?` are banned**, because `try?` finds a proof of `accepts_correct` by itself once `table_correct`
  is proved. The same tactics do not prove `table_correct`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about every generated word | `induction h with` | R1 |
| a list is not empty | `List.cons_ne_nil a l`, `List.append_ne_nil_of_left_ne_nil h t` | R2, R3 |
| `len` as `k + m` | `obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk` | R4 |
| cut a `take`, join two `drop`s | `rw [List.take_add]`, `rw [List.drop_drop]` | R5, R6 |
| `a + b - a → b` | `rw [Nat.add_sub_cancel_left]` | R7 |
| `take 1` of a `drop` → `l[i]?` | `rw [List.take_one, List.head?_drop]` | R8, R9 |
| cases of an `Option` or a list | `cases e with` | R10 |
| `l ≠ []` → `0 < l.length` | `List.length_pos_iff.mpr h` | R11 |
| lists equal → lengths equal | `have hl := congrArg List.length h` | R12 |
| evaluate lengths | `rw [List.length_append, List.length_take, List.length_drop] at hl` | R13 |
| arithmetic, or a contradiction in it | `omega` | R14 |
| `a < b` → `a ≤ b` | `h.le` | R15 |
| `s₁ ++ t₁ = s₂ ++ t₂` → the parts are equal | `obtain ⟨h₁, h₂⟩ := List.append_inj h hl` | R16 |
| `ih` for all other arguments | `induction b generalizing m with` | R17 |
| unfold one step of a function | `rw [f]` | R18 |
| follow an `if` | `by_cases h : p`, then `rw [if_pos h]` or `rw [if_neg h]` | R19, R20 |
| put the value for a variable | `subst h` | R21 |
| a search succeeded: who passed? | `obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h` | R22 |
| make a search succeed | `refine List.any_eq_true.mpr ⟨x, hx, ?_⟩` | R23 |
| `Bool` test → facts | `simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h` | R24 |
| `k ∈ List.range n` ↔ `k < n` | `rw [List.mem_range]`, `List.mem_range.mpr h` | R25 |
| use an equation at once | `obtain ⟨rfl, h₂⟩ := h` | R26 |
| how was this word generated? | `generalize hs : e = s at h`, `cases h with` | R27 |
| turn an equation round | `h.symm` | R28 |
| use an `↔` with premises | `(ih _ (by omega)).mp h`, `.mpr h`; one `_` per value, one proof per premise | R29 |
| close a `Bool` test | `simp [h₁, h₂]` | R30 |
| `h` says `false = true` | `cases h` | R31 |
| `h₁ : p` against `h₂ : ¬p` | `exact absurd h₁ h₂` | R32 |
| the segment that is the whole word | `rw [List.drop_zero, List.take_length] at h` | R33 |
| see the state | infoview | |
