# M197 · Equal counts is not regular (Myhill–Nerode): cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E128 (running a DFA on a word) is the warm-up for `DFA` and
`Language`; the parts you need are repeated here. **New here:** left quotients, the Myhill–Nerode theorem, and
proving that a set is infinite with an injective function.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal** or **context**), lists the placeholders
with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. A plain `P : Prop` is a goal that the step does not touch.
- Placeholders are written as Lean binders. `{α : Type}` is the alphabet (the type of letters) and may be any
  type; in the exercise it is `AB`. `[DecidableEq α]` says that Lean can test two letters for equality; `AB`,
  `Bool` and `ℕ` qualify.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's own language is `evenLen : Language Bool := {w | w.length % 2 = 0}`, the words of even length.

## Reading the goals

| You see | It means |
|---|---|
| `Language α` | a set of words, that is, of `List α` |
| `{w \| p w}` | the set of all `w` with the property `p w`; `w ∈ {w \| p w}` means `p w` |
| `L.IsRegular` | some DFA with finitely many states accepts exactly the words of `L` |
| `L.leftQuotient x` | the left quotient of `L` by the word `x`: all words `y` with `x ++ y ∈ L`, that is, everything that completes `x` to a word of `L` |
| `L.leftQuotient` | the same without its word: a function from words to languages |
| `u ++ v` | the word `u` followed by the word `v` |
| `List.count c w` | how often the letter `c` occurs in `w`; you can type `w.count c` |
| `List.replicate n d` | the word `d d … d` with `n` letters |
| `d == c` | the test "is `d` equal to `c`?", with value `true` or `false` |
| `Function.Injective f` | different arguments give different values: `f m = f n` implies `m = n` |
| `Set.range f` | the set of all values of `f`; `b ∈ Set.range f` means `∃ a, f a = b` |
| `s.Finite`, `s.Infinite` | the set `s` is finite, infinite; `s.Infinite` is defined as `¬ s.Finite` |
| `s ⊆ t` | every element of `s` is in `t` |

---

## Part 1 · `eqCount_not_regular`

Statement: `¬ eqCount.IsRegular`. No DFA with finitely many states accepts exactly the words with as many `a`s
as `b`s.

After reading a word `x`, a DFA is in one state, and that state decides which continuations `y` are accepted.
So two words with different left quotients must lead to different states. A regular language therefore has only
finitely many left quotients; Myhill–Nerode says that the converse holds too. To refute regularity, find
infinitely many words whose left quotients are all different.

### From regularity to left quotients

**R1 · `rw [Language.isRegular_iff_finite_range_leftQuotient]`** changes the **goal**. This is the Myhill–Nerode
theorem: `L.IsRegular ↔ (Set.range L.leftQuotient).Finite`. Placeholders: `(L : Language α)`.

| Before | After |
|---|---|
| `⊢ P L.IsRegular` | `⊢ P (Set.range L.leftQuotient).Finite` |

### Injectivity

**R2 · `intro m n h`** changes the **goal and the context**. `Function.Injective f` is defined as
`f m = f n → m = n` for all `m`, `n`, and `intro` sees through the definition. Placeholders: `{β : Type}
(f : ℕ → β)`.

| Before | After |
|---|---|
| `⊢ Function.Injective f` | `m n : ℕ, h : f m = f n ⊢ m = n` |

**R3 · `dsimp only at h`** changes the **context**. When `f` was written as `fun k => …`, the hypothesis from R2
shows that `fun` applied to `m`. This step puts `m` in the place of `k`. Placeholders: `{β : Type} (f : ℕ → β)
(m n : ℕ) (P : Prop)`.

| Before | After |
|---|---|
| `h : (fun k => f (k + 1)) m = (fun k => f (k + 1)) n ⊢ P` | `h : f (m + 1) = f (n + 1) ⊢ P` |

### Membership in a left quotient and in a named language

**R4 · `rw [Language.mem_leftQuotient]`** changes the **goal**. The lemma is
`y ∈ L.leftQuotient x ↔ x ++ y ∈ L`: the word of the quotient comes first. With `at hz` it changes the hypothesis
`hz`. Placeholders: `(L : Language α) (x y : List α)`.

| Before | After |
|---|---|
| `⊢ P (y ∈ L.leftQuotient x)` | `⊢ P (x ++ y ∈ L)` |

**R5 · `change T`** changes the **goal** to `T`, when the two are equal by unfolding definitions. Here it replaces
membership in a named language by the condition that defines the language. `change T at h` does the same to a
hypothesis, and changes the **context**. A `_` in `T` stands for a part that Lean fills in, so you need not type
the word again. Placeholders: `(u v : List Bool) (P : Prop)`.

| Before | After `change List.length _ % 2 = 0` (`at h`) |
|---|---|
| `⊢ u ++ v ∈ evenLen` | `⊢ (u ++ v).length % 2 = 0` |
| `h : u ++ v ∈ evenLen ⊢ P` | `h : (u ++ v).length % 2 = 0 ⊢ P` |

### Counting letters

**R6 · `rw [List.count_append]`** changes the **goal**: the count in `u ++ v` is the sum of the two counts.
One `rw` rewrites the count of one letter in one word. If the goal has another count, for example on the other side
of an equation, repeat the `rw`. Placeholders: `{α : Type} [DecidableEq α] (c : α) (u v : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.count c (u ++ v))` | `⊢ P (List.count c u + List.count c v)` |

**R7 · `rw [List.count_replicate]`** changes the **goal**: a word of `n` equal letters `d` contains `c` either `n`
times or never. As in R6, one `rw` rewrites one count, so repeat it for each other letter or block. Placeholders: `{α : Type} [DecidableEq α] (c d : α) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.count c (List.replicate n d))` | `⊢ P (if (d == c) = true then n else 0)` |

**R8 · `simp`** changes the **goal**: for concrete letters it decides the test, keeps one branch of each `if`, and
drops `+ 0`. By itself, `simp` also applies R6 and counts a block of the counted letter, but it does not count a
block of a different letter. With R7 named, `simp [List.count_replicate]` does R6, R7 and R8 in one step, for all
counts at once (W2). Add `at hz` to do it in a hypothesis. Placeholders: `(k n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ((if (7 == 7) = true then k else 0) + if (3 == 7) = true then n else 0)` | `⊢ P k` |

### Two equal languages have the same words

**R9 · `rw [h] at hz`** changes the **context**. The hypothesis `h : L = K` is an equation between languages, so it
turns a fact about `L` into a fact about `K`. The left side of `h` must appear in `hz` literally. Placeholders:
`(L K : Language α) (z : List α) (P : Prop)`.

| Before | After |
|---|---|
| `h : L = K, hz : z ∈ L ⊢ P` | `h : L = K, hz : z ∈ K ⊢ P` |

### Infinite sets

**R10 · `have hinf := Set.infinite_range_of_injective hinj`** changes the **context**: it adds the fact that an
injective function on an infinite type has infinitely many values. Placeholders: `{β : Type} (f : ℕ → β)
(P : Prop)`.

| Before | After |
|---|---|
| `hinj : Function.Injective f ⊢ P` | `hinj : Function.Injective f, hinf : (Set.range f).Infinite ⊢ P` |

**R11 · `refine Set.Infinite.mono ?_ hinf`** changes the **goal**. The lemma is
`s ⊆ t → s.Infinite → t.Infinite`: a set with an infinite part is infinite. The inclusion is left as the new goal.
Placeholders: `{β : Type} (s t : Set β)`.

| Before | After |
|---|---|
| `hinf : s.Infinite ⊢ ¬t.Finite` | `hinf : s.Infinite ⊢ s ⊆ t` |

**R12 · `rintro _ ⟨n, rfl⟩`** changes the **goal and the context**. It takes an element of `Set.range f`, names the
`n` it comes from, and writes the element as `f n`. If the goal is then membership in another range,
`exact ⟨a, rfl⟩` **closes** it: `a` is the argument that gives the value. Placeholders: `{α β : Type}`,
`(f : ℕ → β) (t : Set β)`, and `(g : α → β) (a : α)`.

| Before | After |
|---|---|
| `⊢ Set.range f ⊆ t` | `n : ℕ ⊢ f n ∈ t` |
| `⊢ g a ∈ Set.range g` | no goals |

R10–R12 in one step: `Set.infinite_of_injective_forall_mem hinj hf` proves `t.Infinite` from an injective `f` and
`hf : ∀ n, f n ∈ t`.

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1: two words with different left quotients.** To refute `h : evenLen.leftQuotient [true] =
evenLen.leftQuotient [true, true]`, find one word that is in the first quotient and not in the second. `[false]`
is one: it completes a word of length 1 to even length, but not a word of length 2. First the proof that it is in
the first quotient (R4, R5, then `rfl`):

```lean-goal
⊢ [false] ∈ evenLen.leftQuotient [true]
⊢ [true] ++ [false] ∈ evenLen
⊢ ([true] ++ [false]).length % 2 = 0
```

Then `h` carries it to the second quotient (R9), and R4 and R5 `at hz` show what that would mean. `simp at hz`
closes the goal, because `3 % 2 = 0` is false:

| Step | State after it |
|---|---|
| `intro h` | `hz : [false] ∈ evenLen.leftQuotient [true] ⊢ False` |
| `rw [h] at hz` | `hz : [false] ∈ evenLen.leftQuotient [true, true] ⊢ False` |
| `rw [Language.mem_leftQuotient] at hz` | `hz : [true, true] ++ [false] ∈ evenLen ⊢ False` |
| `change List.length _ % 2 = 0 at hz` | `hz : ([true, true] ++ [false]).length % 2 = 0 ⊢ False` |

**W2: counting in a word made of two blocks.** R6, R7 twice (once per block), then R8. Only the left
side has counts here. With counts on both sides of `=`, repeat R6 and R7 for the other side too:

```lean-goal
⊢ List.count 7 (List.replicate k 7 ++ List.replicate n 3) = k
⊢ List.count 7 (List.replicate k 7) + List.count 7 (List.replicate n 3) = k
⊢ (if (7 == 7) = true then k else 0) + List.count 7 (List.replicate n 3) = k
⊢ ((if (7 == 7) = true then k else 0) + if (3 == 7) = true then n else 0) = k
```

In a hypothesis, all in one step:

| Before | After `simp [List.count_replicate] at h` |
|---|---|
| `h : List.count 7 (List.replicate k 7 ++ List.replicate n 3) = 5 ⊢ k = 5` | `h : k = 5 ⊢ k = 5` |

**W3: infinitely many sums.** The lists `[n, 1]` are only some of all lists, but their sums are already all
different. R10 makes this part infinite, R11 leaves the inclusion, and R12 names the list `[n, 1]` as the one that
gives the sum:

```lean-goal
⊢ ¬(Set.range fun w => w.sum).Finite
⊢ (Set.range fun n => [n, 1].sum) ⊆ Set.range fun w => w.sum
⊢ (fun n => [n, 1].sum) n ∈ Set.range fun w => w.sum
```

---

## Traps

- **`hinf` is not yet the goal.** `exact hinf` fails with "Type mismatch": `hinf` is about the range of
  `fun n => eqCount.leftQuotient (…)`, the goal about the range of `eqCount.leftQuotient`, over all words. Go
  through the inclusion (R11).
- **`eqCount.leftQuotient` itself is not injective**, so do not try to prove that: `[a, b]` and `[b, a]` have the
  same left quotient. Only your family of words has to give different quotients.
- **A fixed word `z` is a dead end** in step 2b. With `z = [b]`, the proof of `hz` stops at `⊢ m = 1`. The word has
  to grow with `m`.
- **Skipping R3 breaks R9.** `rw [h] at hz` then says "Did not find an occurrence of the pattern
  `(fun n => eqCount.leftQuotient …) m`": the two sides are equal by computation, but the text differs.
- **`simp [eqCount]` does not reach the counts.** It stops at `… ∈ {w | List.count AB.a w = List.count AB.b w}`, and
  `rw [Set.mem_setOf_eq]` fails there too, because the type is `Language`, not `Set`. Use `change` (R5).
- **`change List.count .a (…) = …` fails** with "Invalid dotted identifier notation: The expected type of `.a` could
  not be determined". Write `AB.a` for the counted letter, or `_`.
- Plain `simp`, without `List.count_replicate`, leaves the counts of a different letter, such as
  `List.count AB.a (List.replicate m AB.b)`. This only costs a step: `simp [List.count_replicate]` finishes them, and
  so does R7 once for each count that is left, then R8.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| regular → finitely many left quotients | `rw [Language.isRegular_iff_finite_range_leftQuotient]` | R1 |
| add a fact | `have h : T := by …` | TACTIC_STATES |
| start an injectivity proof | `intro m n h` | R2 |
| `(fun k => …) m` → its value | `dsimp only at h` | R3 |
| `y ∈ L.leftQuotient x` → `x ++ y ∈ L` | `rw [Language.mem_leftQuotient]` (`at hz`) | R4 |
| `w ∈ L` → the condition that defines `L` | `change T` (`at hz`) | R5 |
| count letters in blocks | `simp [List.count_replicate]` (`at hz`) | R6–R8 |
| move a word between equal languages | `rw [h] at hz` | R9 |
| injective on `ℕ` → infinitely many values | `Set.infinite_range_of_injective hinj` | R10 |
| `t` is infinite because a part `s` is | `refine Set.Infinite.mono ?_ hinf` | R11 |
| `Set.range f ⊆ t` → one value | `rintro _ ⟨n, rfl⟩` | R12 |
| `g a ∈ Set.range g` | `exact ⟨a, rfl⟩` | R12 |
