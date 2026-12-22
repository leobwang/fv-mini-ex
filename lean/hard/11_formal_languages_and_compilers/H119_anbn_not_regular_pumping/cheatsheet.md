# H119 · aⁿbⁿ is not regular (pumping lemma): cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E128 (running a DFA on a word) and E129 (a regular expression
matches a word) are the warm-ups for `DFA`, `Language` and `∗`; the parts you need are repeated here. M197 proves
the same kind of theorem with Myhill–Nerode. **New here:** the pumping lemma, products and stars of languages,
comparing two cuts of one word, and turning an equation between words into equations between numbers.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context** or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. A plain `P : Prop` is a goal that the step does not touch.
- Placeholders are written as Lean binders. `{α : Type}` is the alphabet (the type of letters) and may be any
  type; in the exercise it is `AB`. `[DecidableEq α]` says that Lean can test two letters for equality; `AB`,
  `Bool` and `ℕ` qualify.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's own language is `sevens : Language ℕ := {w | ∃ n, w = 3 :: List.replicate n 7}`: one letter 3, then any
number of letters 7.

## Reading the goals

| You see | It means |
|---|---|
| `Language α` | a set of words, that is, of `List α` |
| `L.IsRegular` | some DFA with finitely many states accepts exactly the words of `L` |
| `M.accepts` | the language of the words that the DFA `M` accepts |
| `Fintype σ`, `Fintype.card σ` | the type `σ` has finitely many elements; how many. Here: the number of states |
| `K ≤ L` | every word of `K` is a word of `L` |
| `{w}` as a `Language` | the language whose only word is `w` |
| `L * K` | all words `u ++ v` with `u` in `L` and `v` in `K` |
| `L∗` | all words made of any number of words of `L`, one after the other, also none. You type `\ast`; it is not the `*` of the product, and it needs `open Computability` |
| `{a} * {b}∗ * {c}` | the words `a c`, `a b c`, `a b b c`, … . It means `({a} * {b}∗) * {c}` |
| `¬{a} * {b}∗ * {c} ≤ K` | not all of these words are in `K`; the `¬` covers the whole inclusion |
| `u ++ v ++ w` | `(u ++ v) ++ w`, three words joined |
| `S.flatten` | the words in the list `S`, joined |
| `List.replicate n d` | the word `d d … d` with `n` letters |
| `List.count c w` | how often the letter `c` occurs in `w`; you can type `w.count c` |
| `(d == c) = true` | the test "is `d` equal to `c`?" succeeds |
| `w✝ : Fintype σ` | a hypothesis without a name that you can type. Lean finds it by itself |

In the exercise `a`, `b`, `c` are words and `AB.a`, `AB.b` are letters.

---

## Part 1 · `pump_twice`

Statement: if every word `a b … b c` is in `L`, then `a ++ b ++ b ++ c ∈ L`. All the work is to show Lean that this
word has the form `{a} * {b}∗ * {c}`: you name each cut, and the list of words for the star.

**R1 · `rw [Language.mem_mul]`** changes the **goal**: to be in `L * K` is to be a word of `L` followed by a word
of `K`. Placeholders: `(L K : Language α) (x : List α)`.

| Before | After |
|---|---|
| `⊢ P (x ∈ L * K)` | `⊢ P (∃ a ∈ L, ∃ b ∈ K, a ++ b = x)` |

**R2 · `refine ⟨u, ?_, v, ?_, ?_⟩`** changes the **goal list**: you name the two parts, and three goals are left. Put
`rfl` instead of `?_` where the goal holds by R3 or because both sides are the same text. Placeholders:
`(L K : Language α) (u v x : List α)`.

| Before | After |
|---|---|
| `⊢ ∃ u ∈ L, ∃ v ∈ K, u ++ v = x` | `⊢ u ∈ L`, `⊢ v ∈ K`, `⊢ u ++ v = x` |

**R3 · `rfl`** **closes** the goal `w ∈ {w}`, where `{w}` is a language. Placeholders: `(w : List α)`.

**R4 · `rw [Language.mem_kstar]`** changes the **goal**: to be in `L∗` is to be a list of words of `L`, joined. Lean
calls the list `L_1` here; it is a `List (List α)`. Then `refine ⟨[u, v], ?_, ?_⟩` names the list. Placeholders:
`(L : Language α) (x : List α)`.

| Before | After |
|---|---|
| `⊢ P (x ∈ L∗)` | `⊢ P (∃ L_1, x = L_1.flatten ∧ ∀ y ∈ L_1, y ∈ L)` |

**R5 · `simp`** changes the **goal**: it computes `flatten` of a list that is written out. An equation that is then
true by text is closed. Placeholders: `(u v w : List α)`.

| Before | After |
|---|---|
| `⊢ P [u, v, w].flatten` | `⊢ P (u ++ (v ++ w))` |

**R6 · `intro y hy`, then `simp at hy`** changes the **context**: `y` is an element of a list that is written out, so
it is one of those. If the list repeats one word, only `hy : y = u` remains, and `exact hy` closes `y ∈ {u}`.
Placeholders: `(u v : List α)`.

| Before | After `intro y hy` | After `simp at hy` |
|---|---|---|
| `⊢ ∀ y ∈ [u, v], P y` | `y : List α, hy : y ∈ [u, v] ⊢ P y` | `hy : y = u ∨ y = v ⊢ P y` |

**R7 · `rw [List.append_assoc]`** changes the **goal**: it moves the brackets to the right. After it, `rw` closes the
goal if both sides are the same. Placeholders: `(u v w : List α)`.

| Before | After |
|---|---|
| `⊢ P (u ++ v ++ w)` | `⊢ P (u ++ (v ++ w))` |

**R8 · `exact h hw`** **closes** `w ∈ L`, given `h : K ≤ L` and `hw : w ∈ K`. The inclusion `h` is used like a function.
Placeholders: `(K L : Language α) (w : List α)`.

**W1: a word in `{[1]} * {[2, 3]}∗`.** R1, `refine ⟨[1], rfl, [2, 3, 2, 3, 2, 3], ?_, rfl⟩`, R4, the list
`[[2, 3], [2, 3], [2, 3]]`, R6:

```lean-goal
⊢ [1, 2, 3, 2, 3, 2, 3] ∈ {[1]} * {[2, 3]}∗
⊢ ∃ a ∈ {[1]}, ∃ b ∈ {[2, 3]}∗, a ++ b = [1, 2, 3, 2, 3, 2, 3]
⊢ [2, 3, 2, 3, 2, 3] ∈ {[2, 3]}∗
⊢ ∃ L, [2, 3, 2, 3, 2, 3] = L.flatten ∧ ∀ y ∈ L, y ∈ {[2, 3]}
⊢ ∀ y ∈ [[2, 3], [2, 3], [2, 3]], y ∈ {[2, 3]}
```

---

## Part 2 · `prefix_all_a`

Statement: if `aᵖbᵖ` is cut into `a ++ b ++ c` and `a ++ b` has at most `p` letters, then `b` consists of the letter
`AB.a` only. The word is cut in two ways, after the block of `a`s and after `a ++ b`. Compare the two cuts.

**R9 · `rw [List.append_eq_append_iff] at h`** changes the **context**: of two cuts of one word, one is later, and the
piece between them (`as` or `bs`) belongs to both descriptions. Placeholders: `(u v x y : List α)`.

| Before | After |
|---|---|
| `h : u ++ v = x ++ y ⊢ P` | `h : (∃ as, x = u ++ as ∧ v = as ++ y) ∨ ∃ bs, u = x ++ bs ∧ y = bs ++ v ⊢ P` |

**R10 · `rcases h with ⟨t, ht, -⟩ | ⟨t, ht, -⟩`** changes the **goal list and the context**: one goal per side of `∨`,
each with its own word `t`. `-` drops the part you do not need. Placeholders: `(A B C D : List ℕ → Prop)`.

| Before | After |
|---|---|
| `h : (∃ t, A t ∧ B t) ∨ ∃ t, C t ∧ D t ⊢ P` | `t : List ℕ, ht : A t ⊢ P`, `t : List ℕ, ht : C t ⊢ P` |

**R11 · `have hf := congrArg f h`** changes the **context**: equal words have equal values under any function `f`. With
`List.length` or `List.count c` for `f`, you get an equation between numbers. Placeholders:
`(f : List α → ℕ) (x y : List α)`.

| Before | After |
|---|---|
| `h : x = y ⊢ P` | `hf : f x = f y ⊢ P` |

**R12 · `simp at hl`** (or `simp` in the goal) evaluates the length of a word made of blocks. It uses
`List.length_append` and `List.length_replicate`. A goal such as `n ≤ n + m` that is left is closed by the same
`simp`. Placeholders: `(d : α) (n : ℕ) (u t : List α)`.

| Before | After |
|---|---|
| `hl : u.length = (List.replicate n d ++ t).length ⊢ P` | `hl : u.length = n + t.length ⊢ P` |

**R13 · `rw [← List.length_eq_zero_iff]`** changes the **goal**: "the word is empty" becomes a fact about a number,
which `omega` can prove. Placeholders: `(t : List α)`.

| Before | After |
|---|---|
| `⊢ t = []` | `⊢ t.length = 0` |

**R14 · `rw [List.append_nil]`** changes the **goal**, or a hypothesis with `at ht`. Placeholders: `(u : List α)`.

| Before | After |
|---|---|
| `⊢ P (u ++ [])` | `⊢ P u` |

**R15 · `rw [List.append_eq_replicate_iff] at h`** changes the **context**: if two words together are a block of one
letter, each of them is. The result is `A ∧ B ∧ C`; its parts are `h.1`, `h.2.1` and `h.2.2`. The lemma needs `++` on
the left and `List.replicate` on the right (R16). Placeholders: `(d : α) (n : ℕ) (u v : List α)`.

| Before | After |
|---|---|
| `h : u ++ v = List.replicate n d ⊢ P` | `h : u.length + v.length = n ∧ u = List.replicate u.length d ∧ v = List.replicate v.length d ⊢ P` |

**R16 · `have hs := h.symm`** changes the **context**: it adds the equation the other way round. Placeholders:
`(x y : List α)`.

| Before | After |
|---|---|
| `h : x = y ⊢ P` | `hs : y = x ⊢ P` |

**R17 · `omega`** **closes** a goal that follows from linear facts (`+`, `-`, `=`, `≤`, `<`, multiples) about natural
numbers and integers in the context, also `False` when those facts contradict each other. `u.length` and
`List.count c u` are unknown numbers for it. It ignores every hypothesis that is not about numbers.

**W2: a nonempty beginning of the word `1, …` starts with 1.** From `h : [1] ++ w = u ++ v` and `hu : u ≠ []`, with the
goal `∃ t, u = [1] ++ t`. Compare the cuts:

| After | State |
|---|---|
| R9 | `h : (∃ as, u = [1] ++ as ∧ w = as ++ v) ∨ ∃ bs, [1] = u ++ bs ∧ v = bs ++ w ⊢ ∃ t, u = [1] ++ t` |
| R10, first case | `ht : u = [1] ++ t ⊢ ∃ t, u = [1] ++ t` |
| R10, second case | `ht : [1] = u ++ t ⊢ ∃ t, u = [1] ++ t` |

The first case is finished: `exact ⟨t, ht⟩`. In the second case `u` is the whole word `[1]`; the guide proves that
separately, as `one_letter`:

| After | State |
|---|---|
| start | `ht : [1] = u ++ t, hu : u ≠ [] ⊢ u = [1]` |
| R11 | `hl : [1].length = (u ++ t).length ⊢ u = [1]` |
| R12 | `hl : 1 = u.length + t.length ⊢ u = [1]` |
| R23 (Part 5) | `hu : 0 < u.length ⊢ u = [1]` |
| `have h0`, by R13 and R17 | `h0 : t = [] ⊢ u = [1]` |
| `rw [h0]`, R14 | `ht : [1] = u ⊢ u = [1]` |

---

## Part 3 · `pumped_counts`

Statement: with the same cut, the pumped word `a ++ b ++ b ++ c` has `p + b.length` letters `AB.a` and `p` letters
`AB.b`. Count both sides of every equation you have (R11 with `List.count AB.a` and `List.count AB.b`).

**R18 · `rw [List.count_append]`** changes the **goal**: the count in a joined word is a sum.
`simp only [List.count_append]` does it everywhere. Placeholders: `[DecidableEq α] (c : α) (u v : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.count c (u ++ v))` | `⊢ P (List.count c u + List.count c v)` |

**R19 · `rw [List.count_replicate]`** changes the **goal**: `n` copies of `d` contain the letter `c` either `n` times
or never. Placeholders: `[DecidableEq α] (c d : α) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.count c (List.replicate n d))` | `⊢ P (if (d == c) = true then n else 0)` |

**R20 · `simp`** changes the **goal**: with concrete letters it decides the `if`, and it drops `+ 0`. In one step,
`simp [List.count_replicate]` does R18, R19 and R20, also `at h`. Placeholders: `(k n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ((if (7 == 7) = true then k else 0) + if (3 == 7) = true then n else 0)` | `⊢ P k` |

**W3: a bound on a count from an equation between words.** `h : u ++ v = List.replicate k 7 ++ List.replicate n 3`,
goal `List.count 7 u ≤ k`. R11 with `List.count 7`, then `simp [List.count_replicate] at hc`; R17 closes the goal:

| After | State |
|---|---|
| R11 | `hc : List.count 7 (u ++ v) = List.count 7 (List.replicate k 7 ++ List.replicate n 3) ⊢ List.count 7 u ≤ k` |
| R18–R20 | `hc : List.count 7 u + List.count 7 v = k ⊢ List.count 7 u ≤ k` |

---

## Part 4 · `anbn_counts_eq`

Statement: a word of `anbn` has as many letters `AB.a` as letters `AB.b`. Get its shape (R21), then count (R18–R20).

**R21 · `obtain ⟨n, rfl⟩ := h`** changes the **context and the goal**. `sevens` is defined by `∃ n, w = …`, so a proof
of `w ∈ sevens` is a number with an equation. `rfl` uses the equation to replace `w` everywhere. Placeholders:
`(w : List ℕ)`.

| Before | After |
|---|---|
| `w : List ℕ, h : w ∈ sevens ⊢ P w` | `n : ℕ ⊢ P (3 :: List.replicate n 7)` |

---

## Part 5 · `anbn_not_pumpable`

Statement: for every number `p` there is a word `x` of `anbn` with at least `p` letters such that no cut
`x = a ++ b ++ c`, with `a ++ b` of at most `p` letters and `b` not empty, keeps all words `a b … b c` in `anbn`.
Read it as a game: you get `p`, you choose `x`, the other side chooses the cut, and you must win against **every**
cut. The word is chosen with `refine ⟨…, ?_, ?_, ?_⟩`, as in R2; milestones 1, 3 and 4 do the rest.

**R22 · `exact ⟨n, rfl⟩`** **closes** `w ∈ sevens` when `w` is written in the form the definition asks for. Give the
number, or `_` to let Lean find it. Placeholders: `(m : ℕ)`, with the goal
`3 :: List.replicate (m + 1) 7 ∈ sevens`.

**R23 · `rw [← List.length_pos_iff] at hb`** changes the **context**: "not empty" becomes a fact about a number, for
`omega`. Placeholders: `(b : List α)`.

| Before | After |
|---|---|
| `hb : b ≠ [] ⊢ P` | `hb : 0 < b.length ⊢ P` |

---

## Part 6 · `anbn_not_regular`

Statement: `¬ anbn.IsRegular`. No DFA with finitely many states accepts exactly the words `aⁿbⁿ`.

A DFA with `p` states that reads `p` letters is in some state twice. The letters read between the two visits form a
loop `b`, and the DFA cannot tell how often it went around. The pumping lemma says this in terms of words. To refute
regularity, assume a DFA, take the word that Part 5 gives for its number of states, and pump it. Part 5 ends in `¬`: a
proof of `¬ A` is used like a function (R8). It takes a proof of `A` and gives `False`.

**R24 · `rintro ⟨σ, _, M, hM⟩`** changes the **goal and the context**. `L.IsRegular` is defined as
`∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ), M.accepts = L`; the pattern takes the four parts. Placeholders:
`(L : Language α)`.

| Before | After |
|---|---|
| `⊢ ¬L.IsRegular` | `σ : Type, w✝ : Fintype σ, M : DFA α σ, hM : M.accepts = L ⊢ False` |

**R25 · `rw [h]`** changes the **goal** (with `at hw`: the **context**). Equal languages have the same words.
`rw [← h]` goes from `L` to `K`. Both also work on an inclusion such as `A ≤ K`.
Placeholders: `(K L : Language α) (w : List α)`, `h : K = L`.

| Before | After |
|---|---|
| `⊢ w ∈ K` | `⊢ w ∈ L` |

**R26 · `obtain ⟨a, b, c, hx, hlen, hb, hpump⟩ := M.pumping_lemma hw hlong`** changes the **context**: the pumping
lemma. It needs an accepted word `w` with at least as many letters as `M` has states. Placeholders:
`{σ : Type} [Fintype σ] (M : DFA α σ) (w : List α)`.

| Before | After |
|---|---|
| `hw : w ∈ M.accepts, hlong : Fintype.card σ ≤ w.length ⊢ P` | `a b c : List α, hx : w = a ++ b ++ c, hlen : a.length + b.length ≤ Fintype.card σ, hb : b ≠ [], hpump : {a} * {b}∗ * {c} ≤ M.accepts ⊢ P` |

**W4: the lemma for a DFA with three states.** `M : DFA Bool (Fin 3)`, and `w` is accepted with `h : 3 ≤ w.length`.
`simp` turns `Fintype.card (Fin 3)` into `3`, first in the goal for `hlong`, later in `hlen`:

| After | State |
|---|---|
| `hlong` | `hlong : Fintype.card (Fin 3) ≤ w.length ⊢ ∃ u v, w = u ++ v ∧ u.length ≤ 3 ∧ u ≠ []` |
| R26 | `hx : w = a ++ b ++ c, hlen : a.length + b.length ≤ Fintype.card (Fin 3) ⊢ ∃ u v, w = u ++ v ∧ u.length ≤ 3 ∧ u ≠ []` |
| `simp at hlen` | `hlen : a.length + b.length ≤ 3 ⊢ ∃ u v, w = u ++ v ∧ u.length ≤ 3 ∧ u ≠ []` |

---

## Traps

- **A shorter word does not fit milestones 2 and 3.** Take `(p + 1) / 2` letters of each kind: the word is still long
  enough, but `b` may now reach into the `b`s. `pumped_counts habc hlen` fails, because `hlen` has type
  `a.length + b.length ≤ p` but is expected to have type `a.length + b.length ≤ (p + 1) / 2`. The theorem can still be
  proved with this word, but you need another argument for a `b` that contains both letters. With `p` letters of each
  kind that case does not occur.
- **You do not choose the cut.** `intro` gives you some `a`, `b`, `c`; the proof has to work for all of them. That is
  why `prefix_all_a` is about every cut with a short `a ++ b`.
- **Write the language type out in `hm`.** `have hm : … ∈ {a} * {b}∗ * {c}` fails with "typeclass instance problem is
  stuck". Put `( … : Language α)` around the language.
- **`apply h`, then R1, fails** with "Did not find an occurrence of the pattern": after `apply h` the membership is one
  in a `Set`, although the goal looks the same, and R1 also fails on the goals that come out of it. This only costs a
  step: write `change _ ∈ ({a} * {b}∗ * {c} : Language α)` and go on, or prove `hm` first.
- **`*` groups to the left**, so the first cut is `a ++ b ++ b` and `c`. Cutting off `a` first leaves
  `⊢ a ∈ {a} * {b}∗` and the false goal `⊢ b ++ b ++ c ∈ {c}`: a dead end.
- **`rfl` does not move brackets.** For `a ++ (b ++ b) = a ++ b ++ b` it says "Application type mismatch"; use R7.
- **R15 needs `++` on the left.** On `List.replicate p AB.a = a ++ b ++ t` it says "Did not find an occurrence of the
  pattern". Turn the equation around (R16).
- **`simp [hb]` with `hb : b = List.replicate b.length AB.a` loops**: "maximum recursion depth has been reached". The
  right side contains `b` again. Count with hb (`congrArg`, R11), or rewrite once: `rw [hb]` does not loop.
- **Plain `simp`, without `List.count_replicate`,** leaves counts such as `List.count AB.a (List.replicate n AB.b)`. This
  only costs a step: continue with R19.
- **`omega` does not look inside a word.** `List.count AB.a (a ++ b ++ b ++ c)` is one unknown number for it until R18
  splits it, and `(List.replicate n AB.a ++ List.replicate n AB.b).length` until R12 does. It also ignores `b ≠ []`: "omega could
  not prove the goal" at the end of `anbn_not_pumpable` often means that R23 is missing.
- **`rintro ⟨σ, _, M, rfl⟩` fails** with "Tactic `subst` failed", because neither side of `M.accepts = anbn` is a variable.
  Keep the equation as `hM` and use R25.
- **`simp [anbn] at h` does not give the shape of `w`.** It stops at `w ∈ {w | ∃ n, …}`, and `rw [Set.mem_setOf_eq]` fails
  there, because the type is `Language`, not `Set`. Use R21.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `x ∈ L * K` → a cut | `rw [Language.mem_mul]`, `refine ⟨u, ?_, v, ?_, ?_⟩` | R1, R2 |
| `w ∈ {w}` | `rfl` | R3 |
| `x ∈ L∗` → a list of words | `rw [Language.mem_kstar]`, `refine ⟨[u, v], ?_, ?_⟩` | R4 |
| `[u, v].flatten` → `u ++ v` | `simp` | R5 |
| all elements of a written-out list | `intro y hy`, `simp at hy`, `exact hy` | R6 |
| move brackets in `++` | `rw [List.append_assoc]` | R7 |
| use `K ≤ L` | `exact h hw` | R8 |
| compare two cuts of one word | `rw [List.append_eq_append_iff] at h`, `rcases h with ⟨t, ht, -⟩ \| ⟨t, ht, -⟩` | R9, R10 |
| equation of words → of lengths | `have hl := congrArg List.length h`, `simp at hl` | R11, R12 |
| equation of words → of counts | `have hc := congrArg (List.count c) h`, `simp [List.count_replicate] at hc` | R11, R18–R20 |
| `t = []` | `rw [← List.length_eq_zero_iff]`, `omega` | R13, R17 |
| `u ++ []` → `u` | `rw [List.append_nil]` | R14 |
| parts of a block are blocks | `rw [List.append_eq_replicate_iff] at h` | R15 |
| turn an equation around | `have hs := h.symm` | R16 |
| linear arithmetic, contradiction | `omega` | R17 |
| split counts in the goal | `simp only [List.count_append]` | R18 |
| word of a named language → its shape | `obtain ⟨n, rfl⟩ := h` | R21 |
| show a word is in a named language | `exact ⟨_, rfl⟩` | R22 |
| `¬ L.IsRegular` → an automaton | `rintro ⟨σ, _, M, hM⟩` | R24 |
| replace a language by an equal one | `rw [h]`, `rw [← h] at hw` | R25 |
| pump | `obtain ⟨a, b, c, hx, hlen, hb, hpump⟩ := M.pumping_lemma hw hlong` | R26 |
| `b ≠ []` → `0 < b.length` | `rw [← List.length_pos_iff] at hb` | R23 |
