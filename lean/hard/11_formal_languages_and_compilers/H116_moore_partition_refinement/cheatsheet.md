# H116 · Moore's partition refinement computes state equivalence: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular induction on numbers and on lists. E128 (running a
DFA on a word) and M196 (merging equivalent states) are good preparation; the parts you need are repeated here.
**New here:** a relation defined by recursion on the number of rounds, induction on a proof of `i ≤ j`, and the
pigeonhole principle for a sequence of relations.

**The algorithm on a small example.** One letter `a`, three states with steps `0 → 1 → 2 → 2`, and only `2`
accepting.

| Round `k` | Not separated by `E M k` | Why |
|---|---|---|
| 0 | `0` and `1` | both are not accepting; `2` is |
| 1 | no two different states | `a` leads `0` to `1` and `1` to `2`, which round 0 separated |
| 2 | no two different states | nothing changed, so the algorithm stops |

The word that tells `0` and `1` apart is `[a]`. It has length 1, and round 1 separates them.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `G : Prop` is a goal that the step does not touch.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{α σ : Type}` are any two types: `α` is the alphabet (the type of
  letters), `σ` the type of states.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's own object is a predicate defined by recursion: `Big f 0` is `True`, and `Big f (k + 1)` is
`Big f k ∧ k < f k`. So `Big f k` says that the first `k` values of `f : ℕ → ℕ` satisfy `i < f i`.

## Reading the goals

| You see | It means |
|---|---|
| `DFA α σ` | a deterministic finite automaton: a structure with fields `step : σ → α → σ`, `start : σ`, `accept : Set σ` |
| `M.evalFrom s w` | the state reached from the state `s` after reading the word `w` from left to right |
| `M.acceptsFrom s` | the words `w` with `M.evalFrom s w ∈ M.accept`, as a `Language α` (a set of words) |
| `a :: w` | the word with first letter `a`, followed by the word `w` |
| `E M k` | a relation on states, of type `σ → σ → Prop`; `E M k s t` says that it relates `s` and `t` |
| `E M i = E M j` | the two relations relate the same pairs |
| `Finite σ` | the type `σ` has finitely many elements; in the context it shows as `inst✝ : Finite σ` |
| `m✝` | a number that Lean named itself (you cannot type the name) |
| `i.le m✝`, `m✝.succ` | `i ≤ m✝` and `m✝ + 1`, as they are printed after induction on `i ≤ j` (R15) |
| `∀ i < k, A i` | `∀ i, i < k → A i` |

---

## Part 1 · `E_iff_words`

Statement: `E M k s t` holds exactly when every word of length at most `k` leads from `s` and from `t` to the same
answer (both accepting, or both not).

### Statements defined by recursion

**R1 · `induction k generalizing x with | zero => … | succ k ih => …`** changes the **goal list**: one goal for `0`
and one for `k + 1`. Because of `generalizing x`, `ih` starts with `∀ x`, so you can use it for another `x`. Name
several variables with a space between them. Placeholders: `{σ : Type} (Q : ℕ → σ → Prop) (k : ℕ) (x : σ)`.

| Before | After |
|---|---|
| `k : ℕ, x : σ ⊢ Q k x` | `x : σ ⊢ Q 0 x`, `ih : ∀ (x : σ), Q k x, x : σ ⊢ Q (k + 1) x` |

**R2 · `constructor`** on an `↔` changes the **goal list**: one goal for each direction. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R3 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: `h` is replaced by its two parts. `Big f (k + 1)` does not
look like an `∧`, but its definition says that it is one, and Lean unfolds it. The same works for every step
`k + 1` of a recursive definition that is an `∧`. Placeholders: `(f : ℕ → ℕ) (k : ℕ)`.

| Before | After |
|---|---|
| `h : Big f (k + 1) ⊢ G` | `h1 : Big f k, h2 : k < f k ⊢ G` |

**R4 · `h.1`, `h.2`** are the two parts of such an `h`, usable inside `exact` or `have`. If a part starts with `∀`,
apply it: `h.2 a`. The entry **closes** a goal with `exact h.2`. Placeholders: `(f : ℕ → ℕ) (k : ℕ)`.

| Before | After |
|---|---|
| `h : Big f (k + 1) ⊢ k < f k` | no goals |

**R5 · `refine ⟨?_, ?_⟩`** changes the **goal list**: to prove one step of a recursive definition, prove its parts.
Placeholders: `(f : ℕ → ℕ) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ Big f (k + 1)` | `⊢ Big f k`, `⊢ k < f k` |

### Words and runs

**R6 · `cases w with | nil => … | cons a w => …`** changes the **goal list**: `w` is empty, or it is a letter `a`
and a rest, called `w` again. There is no induction hypothesis. Hypotheses about `w` change too.
Placeholders: `{α : Type} (Q : List α → Prop) (w : List α)`.

| Before | After |
|---|---|
| `w : List α ⊢ Q w` | `⊢ Q []`, `a : α, w : List α ⊢ Q (a :: w)` |

**R7 · `exact h`** **closes** a goal also when `h` and the goal are equal only after computing. The run over `[]`
computes to the state where it starts. In the same way, the case `0` of a recursive definition computes to its
right side. Placeholders: `(M : DFA α σ) (s : σ)`.

| Before | After |
|---|---|
| `h : s ∈ M.accept ⊢ M.evalFrom s [] ∈ M.accept` | no goals |

**R8 · `simp at h`** **closes** any goal when it can simplify `h` to `False`. A word `a :: w` has at least one
letter. Placeholders: `{α : Type} (a : α) (w : List α)`.

| Before | After |
|---|---|
| `h : (a :: w).length ≤ 0 ⊢ G` | no goals |

**R9 · `rw [DFA.evalFrom_cons]`** changes the **goal**. The lemma is
`M.evalFrom s (a :: w) = M.evalFrom (M.step s a) w`: the first letter is the first step. For two runs, use it
twice. For a hypothesis, write `rw [DFA.evalFrom_cons, DFA.evalFrom_cons] at h`. Placeholders:
`(M : DFA α σ) (s : σ) (a : α) (w : List α)`.

| Before | After |
|---|---|
| `⊢ P (M.evalFrom s (a :: w))` | `⊢ P (M.evalFrom (M.step s a) w)` |

**R10 · `rw [List.length_cons] at h`** changes the **context**. The lemma is `(a :: w).length = w.length + 1`. Then
`omega`, which decides linear statements about numbers, can use `h`. When the length is in the goal, leave out
`at h`; as the condition in R13, write `(by rw [List.length_cons]; omega)`. Placeholders:
`{α : Type} (a : α) (w : List α) (n : ℕ)`.

| Before | After |
|---|---|
| `h : (a :: w).length ≤ n + 1 ⊢ w.length ≤ n` | `h : w.length + 1 ≤ n + 1 ⊢ w.length ≤ n` |

### Using facts with `∀` and `↔`

**R11 · `(h x).mp hx`, `(h x).mpr hx`** use an `↔` that holds for every `x`: `.mp` goes from left to right, `.mpr`
from right to left. Write `(h _ _).mp hx` to let Lean find the arguments from `hx`. If the result is again a `∀`
or `→`, go on applying it: `(h x).mp hx w hw`. The entry shows it in a `have`, which changes the **context**.
Placeholders: `{σ : Type} (A B : σ → Prop) (h : ∀ x, A x ↔ B x)`.

| Before | After `have hb := (h x).mp hx` |
|---|---|
| `hx : A x ⊢ G` | `hx : A x, hb : B x ⊢ G` |

**R12 · `rw [h]`** with `h : ∀ x, A x ↔ B x` changes the **goal**: `rw` replaces an equivalent statement, not only an
equal term, and it finds the `x`. An induction hypothesis works as `h`. Placeholders: as in R11.

| Before | After |
|---|---|
| `h : ∀ (x : σ), A x ↔ B x ⊢ A x` | `⊢ B x` |

**R13 · `have hx := h x (by tac)`** changes the **context**: it adds `h` at the `x` you choose. `(by tac)` proves the
condition, here `n + 1 ≤ k + 1`, by `omega`. You can also write `exact h x (by tac)`. Placeholders:
`(Q : ℕ → Prop) (n k : ℕ)`.

| Before | After `have hx := h (n + 1) (by omega)` |
|---|---|
| `h : ∀ m ≤ k + 1, Q m, hn : n ≤ k ⊢ G` | `hx : Q (n + 1) ⊢ G` |

**R14 · `Nat.zero_le k`** is a proof of `0 ≤ k`. Give it to a fact that wants a proof of `i ≤ k`, to use that fact at
`i = 0`. The length of `[]` computes to `0`, so it also proves `[].length ≤ k`: give it to a fact about all words of
length at most `k`, to use that fact at the empty word. The entry **closes** a goal with
`exact h 0 k (Nat.zero_le k) hk`. Placeholders:
`(A : ℕ → Prop) (h : ∀ i j, i ≤ j → A j → A i) (k : ℕ)`.

| Before | After |
|---|---|
| `h : ∀ (i j : ℕ), i ≤ j → A j → A i, hk : A k ⊢ A 0` | no goals |

### Worked combination (W1, on an object that is not the exercise's)

**W1: a recursive definition, written as one `∀`** (R1, R2, R3, R5, R11, R12). `Big f k` has no second argument that
changes, so nothing is generalized. In the case `k + 1`, → uses `ih` on the first part and the second part for the
last number; ← proves both parts from the same `h`. In case `0`, `Big f 0` computes to `True`, which `exact trivial`
proves. For `i < k + 1`, `omega` proves `hc : i < k ∨ i = k`, and `rcases hc with hlt | heq` gives one goal for each:

```lean-goal
⊢ Big f k ↔ ∀ i < k, i < f i
⊢ Big f 0 ↔ ∀ i < 0, i < f i
⊢ Big f (k + 1) ↔ ∀ i < k + 1, i < f i
⊢ Big f (k + 1) → ∀ i < k + 1, i < f i
⊢ (∀ i < k + 1, i < f i) → Big f (k + 1)
```

---

## Part 2 · `E_anti` (milestone 1)

Statement: if `i ≤ j` and `E M j s t`, then `E M i s t`. A later round relates fewer pairs.

**R15 · `induction h with | refl => … | step hm ih => …`** for `h : i ≤ j` changes the **goal list**. In case refl, `j`
is `i`. In case step, `j` is `m + 1` for some `m` with `i ≤ m`. A hypothesis about `j` becomes a premise of `ih`,
now about `m`. Placeholders: `(A : ℕ → Prop) (i j : ℕ)`.

| Before | After |
|---|---|
| `h : i ≤ j, hj : A j ⊢ A i` | `hj : A i ⊢ A i`, `hm : i.le m✝, ih : A m✝ → A i, hj : A m✝.succ ⊢ A i` |

---

## Part 3 · `stable_run` (milestone 2)

Statement: if one more round changes nothing (`h`), and `E M k` relates `s` and `t`, then it also relates the two
states that the same word `w` leads to.

**R16 · `induction w generalizing n with | nil => … | cons a w ih => …`** changes the **goal list**, as in R1. If the
context has a hypothesis about `n`, it is generalized with `n`: `ih` then asks for it as a premise, at the `n` you
use. Placeholders: `(A : σ → Prop) (Q : List α → σ → Prop) (w : List α) (n : σ)`.

| Before | After |
|---|---|
| `hn : A n ⊢ Q w n` | `hn : A n ⊢ Q [] n`, `ih : ∀ (n : σ), A n → Q w n, n : σ, hn : A n ⊢ Q (a :: w) n` |

In the exercise the states are implicit arguments `{s t : σ}`, so `ih` starts with `∀ {s t : σ}`: write `ih hx` and
Lean finds the states from `hx`.

### Worked combination (W2, on an object that is not the exercise's)

**W2: a hypothesis that moves along** (R16). Adding the numbers of `w` to `n` never goes below `m`, if `m ≤ n`. After
the first letter the sum goes on from `n + a`: the lemma `List.foldl_cons` is
`(a :: w).foldl f n = w.foldl f (f n a)`. To use `ih` there, first prove its premise for `n + a`:

| In case cons | After `rw [List.foldl_cons]` | After `have ha : m ≤ n + a := by omega` |
|---|---|---|
| `hn : m ≤ n ⊢ m ≤ List.foldl (fun x y => x + y) n (a :: w)` | `hn : m ≤ n ⊢ m ≤ List.foldl (fun x y => x + y) (n + a) w` | `ha : m ≤ n + a ⊢ m ≤ List.foldl (fun x y => x + y) (n + a) w` |

---

## Part 4 · `stable_iff_acceptsFrom`

Statement: if one more round changes nothing, then `E M k s t` holds exactly when `s` and `t` accept the same words,
of any length.

**R17 · `ext w`** changes the **goal and the context**: two languages are equal when they contain the same words.
Placeholders: `{α : Type} (L K : Language α)`.

| Before | After |
|---|---|
| `⊢ L = K` | `w : List α ⊢ w ∈ L ↔ w ∈ K` |

**R18 · `rw [DFA.mem_acceptsFrom]`** changes the **goal**. The lemma is
`w ∈ M.acceptsFrom s ↔ M.evalFrom s w ∈ M.accept`. For two different states, use it twice. Placeholders:
`(M : DFA α σ) (s : σ) (w : List α)`.

| Before | After |
|---|---|
| `⊢ P (w ∈ M.acceptsFrom s)` | `⊢ P (M.evalFrom s w ∈ M.accept)` |

**R19 · `rw [← DFA.mem_acceptsFrom]`** changes the **goal**: the same lemma from right to left. Use it when you have an
equation between languages and the goal is about states. Placeholders: as in R18.

| Before | After |
|---|---|
| `⊢ P (M.evalFrom s w ∈ M.accept)` | `⊢ P (w ∈ M.acceptsFrom s)` |

### Worked combination (W4, on an object that is not the exercise's)

**W4: an equation of two languages, word by word** (R17, R18, R6, R7, R9). Here every letter leads `s` and `t` to the
same state, and `h0 : s ∈ M.accept ↔ t ∈ M.accept`. The empty word is `h0` (R7); a word `a :: w` takes one step (R9)
and then `rw [h]` makes both sides the same:

```lean-goal
⊢ M.acceptsFrom s = M.acceptsFrom t
⊢ w ∈ M.acceptsFrom s ↔ w ∈ M.acceptsFrom t
⊢ M.evalFrom s w ∈ M.accept ↔ M.evalFrom t w ∈ M.accept
⊢ M.evalFrom s [] ∈ M.accept ↔ M.evalFrom t [] ∈ M.accept
⊢ M.evalFrom s (a :: w) ∈ M.accept ↔ M.evalFrom t (a :: w) ∈ M.accept
```

---

## Part 5 · `stable_of_eq` (milestone 3)

Statement: if a round `i` and a later round `j` give the same relation, then round `i + 1` changes nothing.

**R20 · `rw [h] at hs`** with `h : R = S` changes the **context**. Relations are functions, so an equation between them
can be used by `rw` like any other. Use `rw [← h] at hs` for the other direction. Placeholders:
`{σ : Type} (R S : σ → σ → Prop) (s t : σ)`.

| Before | After |
|---|---|
| `h : R = S, hs : R s t ⊢ G` | `h : R = S, hs : S s t ⊢ G` |

**R21 · `i < j`** is by definition `i + 1 ≤ j`. So a proof of one is accepted where the other is expected, also as an
argument of a lemma. The entry **closes** the goal with `exact h`. Placeholders: `(i j : ℕ)`.

| Before | After |
|---|---|
| `h : i < j ⊢ i + 1 ≤ j` | no goals |

---

## Part 6 · `pigeonhole` (milestone 4)

Statement: with finitely many states, two rounds `i < j` give the same relation.

**R22 · `obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f`** changes the **context**. This is the
pigeonhole principle: a function from an infinite type to a finite one takes some value twice. `f` can be a
sequence of functions or relations. Lean must find `Finite β`; if `β` is a type of functions or relations on a
finite type, it does (W3). Placeholders: `{β : Type} [Finite β] (f : ℕ → β)`.

| Before | After |
|---|---|
| `f : ℕ → β ⊢ G` | `i j : ℕ, hne : i ≠ j, heq : f i = f j ⊢ G` |

**R23 · `rcases Nat.lt_or_gt_of_ne hne with h | h`** changes the **goal list**: one goal for each order of two different
numbers. `i > j` is the same statement as `j < i`. Placeholders: `(i j : ℕ)`.

| Before | After |
|---|---|
| `hne : i ≠ j ⊢ G` | `h : i < j ⊢ G`, `h : i > j ⊢ G` |

**R24 · `exact ⟨j, i, h, heq.symm⟩`** **closes** an `∃`: first the numbers, then a proof for each part of the `∧`.
`heq.symm` is the equation with its sides swapped. Placeholders: `{β : Type} (f : ℕ → β) (i j : ℕ)`.

| Before | After |
|---|---|
| `h : j < i, heq : f i = f j ⊢ ∃ a b, a < b ∧ f a = f b` | no goals |

### Worked combination (W3, on an object that is not the exercise's)

**W3: a repeated value, and what follows from it** (R22, R23, R24). A sequence `f : ℕ → Fin 5 → Bool` has functions as
values. Some value comes back `d` steps later. After the case split, name the two numbers in the right order:

| Before | After R22 | After R23, second goal |
|---|---|---|
| `⊢ ∃ i d, 0 < d ∧ f (i + d) = f i` | `hne : i ≠ j, heq : f i = f j ⊢ ∃ i d, 0 < d ∧ f (i + d) = f i` | `h : i > j ⊢ ∃ i d, 0 < d ∧ f (i + d) = f i` |

---

## Part 7 · `stabilizes`

Statement: with finitely many states, some round changes nothing. Milestone 4 gives two rounds, and milestone 3 says
something about one of them.

**R25 · `obtain ⟨k, hk⟩ := h`** changes the **context**: from an `∃`, it takes the number and its property. `h` can be a
theorem applied to its arguments. For several parts, write `⟨i, j, h1, h2⟩`. Placeholders: `(Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : ∃ k, Q k ⊢ G` | `k : ℕ, hk : Q k ⊢ G` |

**R26 · `exact h n`** with `h : ∀ n x, Q n x` **closes** a goal that starts with `∀ x`: leave out the last argument, and
what remains is a proof for every `x`. A theorem works in the same way: if `thm M h s t` proves a statement about `s`
and `t`, then `thm M h` proves it for all `s` and `t`. It can also be the last part of `⟨…⟩` in R24. Placeholders:
`{σ : Type} (Q : ℕ → σ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `h : ∀ (n : ℕ) (x : σ), Q n x ⊢ ∀ (x : σ), Q n x` | no goals |

---

## Part 8 · `moore_correct`

Statement: with finitely many states, some `E M k` is exactly the equivalence of states. This needs only R25, R24
and R26, with the theorems of Part 7 and Part 4.

---

## Traps

- `induction k with` without `generalizing s t` is a dead end in `E_iff_words`: `ih` speaks only about `s` and `t`.
  Then `ih.mp (hs a)` fails with "Application type mismatch: The argument `hs a` has type
  `E M k (M.step s a) (M.step t a)` but is expected to have type `E M k s t`". In `stable_run`, `induction w with`
  gives an `ih` with no premise and no `∀`, and applying it fails with "Function expected at `ih`".
- `rw [ih]` on `⊢ ∀ (a : α), E M k (M.step s a) (M.step t a)` fails with "Did not find an occurrence of the pattern
  `E M k ?s ?t`", although you can see it: `rw` cannot rewrite below a `∀`. Use `intro a` first.
- `hE.2` for `hE : E M k s t` fails with "Invalid projection", and `obtain ⟨h1, h2⟩ := hE` fails with "`hE : E M k s t`
  is not an inductive datatype". R3 and R4 need a round of the form `k + 1`. Get one first.
- In the second part of step 4 of `E_iff_words`, `h` for the word `w ++ [a]` is a dead end. Taking the first step out of
  that fact (R9 `at`) fails with "Did not find an occurrence of the pattern `DFA.evalFrom ?M ?s (?a :: ?x)`", and giving
  the fact to `exact` fails with "Type mismatch". The letter `a` is read first, so it belongs at the front.
- `omega` does not see that `(a :: w).length` is `w.length + 1`. It fails with "omega could not prove the goal" and
  lists `↑(a :: w).length` as an unknown. Use R10 first.
- In `stable_iff_acceptsFrom`, direction →, the first theorem gives the claim only for words of length at most `k`.
  `omega` cannot prove `w.length ≤ k`, because it need not be true. This is a dead end: the hypothesis `h` has to be
  used, and `stable_run` is where.
- `stable_run M h w hE` alone does not close that goal: "Type mismatch". It is about `E M k`, and the goal is about
  `E M 0`.
- In direction ←, `rw [heq]` right away fails with "Did not find an occurrence of the pattern `M.acceptsFrom s`". The goal
  speaks about states. Go back to languages first (R19).
- In `stable_of_eq`, `rw [heq]` on the goal `E M (i + 1) s t` fails with "Did not find an occurrence of the pattern
  `E M i`". The equation is about round `i`, so use it in the hypothesis (R20).
- Without `[Finite σ]`, R22 fails with "failed to synthesize instance of type class `Finite (σ → σ → Prop)`".

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add a fact | `have h : T := by …` | TACTIC_STATES |
| induction on `k`, for every `s` and `t` | `induction k generalizing s t with \| zero => … \| succ k ih => …` | R1 |
| split an `↔` | `constructor` | R2 |
| take one round `h : E M (k + 1) s t` apart | `obtain ⟨h1, h2⟩ := h`, or `h.1`, `h.2 a` | R3, R4 |
| prove one step of a recursive definition | `refine ⟨?_, ?_⟩` | R5 |
| empty word or first letter | `cases w with \| nil => … \| cons a w => …` | R6 |
| goal that computes to `h` | `exact h` | R7 |
| impossible length | `simp at h` | R8 |
| run over `a :: w` | `rw [DFA.evalFrom_cons]` | R9 |
| length of `a :: w`, for `omega` | `rw [List.length_cons] at h` | R10 |
| use `h : ∀ x, A x ↔ B x` on a fact | `(h x).mp hx`, `(h x).mpr hx` | R11 |
| use it on the goal | `rw [h]` | R12 |
| use a `∀` with a condition at a chosen word | `have h1 := h x (by …)` | R13 |
| `0 ≤ k` | `Nat.zero_le k` | R14 |
| induction on `h : i ≤ j` | `induction h with \| refl => … \| step hm ih => …` | R15 |
| induction on a word, with a hypothesis about the states | `induction w generalizing s t with \| nil => … \| cons a w ih => …` | R16 |
| language equation → one word | `ext w` | R17 |
| `w ∈ M.acceptsFrom s` → the state, and back | `rw [DFA.mem_acceptsFrom]`, `rw [← DFA.mem_acceptsFrom]` | R18, R19 |
| equal relations | `rw [h] at hs` | R20 |
| `i + 1 ≤ j` from `h : i < j` | `h` | R21 |
| a repeated value of a sequence | `Finite.exists_ne_map_eq_of_infinite f` | R22 |
| order two different numbers | `rcases Nat.lt_or_gt_of_ne hne with h \| h` | R23 |
| prove an `∃` | `exact ⟨j, i, h, heq.symm⟩` | R24 |
| use an `∃` | `obtain ⟨k, hk⟩ := h` | R25 |
| a `∀` from a theorem | the theorem without its last arguments | R26 |
