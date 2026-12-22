# M196 · Quotienting a DFA by a congruence preserves its language: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E128 (running a DFA on a word) and E081 (quotients) are the
warm-ups; the parts you need are repeated here. **New here:** runs of a DFA from any state (`evalFrom`,
`acceptsFrom`), an automaton whose states are equivalence classes, and sets of classes.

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

The guide's own objects: `len4 : DFA Bool (Fin 4)` counts the letters read mod 4 (step `s ↦ (s + 1) % 4`, start
0). `mod5 : Setoid ℕ` relates numbers with the same remainder mod 5, and `add3 : Quotient mod5 → Quotient mod5`
adds 3 to a class. `endsIn2 : Set (Quotient mod5)` holds the classes that contain a number with last digit 2.

## Reading the goals

| You see | It means |
|---|---|
| `DFA α σ` | a deterministic finite automaton: a structure with fields `step : σ → α → σ`, `start : σ`, `accept : Set σ` |
| `M.evalFrom s w` | the state reached from the state `s` after reading the word `w` from left to right |
| `M.eval w` | the same from the start state: by definition `M.evalFrom M.start w` |
| `Language α` | a set of words, that is, of `List α` |
| `M.accepts` | the language of `M`: the words `w` with `M.eval w ∈ M.accept` |
| `M.acceptsFrom s` | the words `w` with `M.evalFrom s w ∈ M.accept` |
| `a :: w` | the word with first letter `a`, followed by the word `w` |
| `r : Setoid σ` | an equivalence relation on `σ`; `r s t` says that `s` and `t` are related |
| `s ≈ t` | the same statement as `r s t`, in the notation that the `Quotient` lemmas use |
| `Quotient r` | the type whose elements are the classes of `r` |
| `⟦s⟧` | the class of `s`, an element of `Quotient r`; typed `\[[s\]]` |
| `Quotient.map f p q` | the function `f` applied to the class `q`; `p` proves that `f` sends related elements to related ones |
| `(sameFuture M) s t` | `s` and `t` are related by `sameFuture M`; by definition `M.acceptsFrom s = M.acceptsFrom t` |
| `{q \| ∃ s ∈ A, f s = q}` | the set of the values `f s` for `s ∈ A` |
| `↑s` (for `s : Fin 4`) | the number `s.val : ℕ` inside `s`. `guide.lean` writes `.val`; the infoview prints `↑`. Only in W1 and W2 |

---

## Part 1 · `quot_accepts`

Statement: `(quot M r hstep).accepts = M.accepts`. Merging related states does not change the accepted
language, provided that related states step to related states (`hstep`) and are both accepting or both not
(`hacc`).

A run of the quotient automaton and a run of `M` read the same word. So first compare the two states they
reach, for every word and every starting state. Acceptance is then a statement about one class and one state.

### A run, letter by letter

**R1 · `intro w`, then `induction w with | nil => … | cons a w ih => …`** changes the **goal list**: one goal for
the empty word and one for a word `a :: w`. Only the word is introduced, so the state `s` stays under its `∀`,
and `ih` holds for every state. Placeholders: `{α σ : Type} (Q : List α → σ → Prop)`.

| Before | After |
|---|---|
| `w : List α ⊢ ∀ (s : σ), Q w s` | `⊢ ∀ (s : σ), Q [] s`, `a : α, w : List α, ih : ∀ (s : σ), Q w s ⊢ ∀ (s : σ), Q (a :: w) s` |

**R2 · `rw [DFA.evalFrom_nil]`** changes the **goal**: the empty word leaves the state as it is. Placeholders:
`(M : DFA α σ) (s : σ)`.

| Before | After |
|---|---|
| `⊢ P (M.evalFrom s [])` | `⊢ P s` |

**R3 · `rw [DFA.evalFrom_cons]`** changes the **goal**. The lemma is
`M.evalFrom s (a :: w) = M.evalFrom (M.step s a) w`: the first letter is the first step. Placeholders:
`(M : DFA α σ) (s : σ) (a : α) (w : List α)`.

| Before | After |
|---|---|
| `⊢ P (M.evalFrom s (a :: w))` | `⊢ P (M.evalFrom (M.step s a) w)` |

**R4 · `rfl`** **closes** an equation whose two sides compute to the same thing. Here Lean unfolds `add3` and
finds `Quotient.map (fun n => n + 3) …`, which sends the class `⟦n⟧` to the class `⟦n + 3⟧`. It works because the
argument is written as the class of a known element. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ add3 ⟦n⟧ = ⟦n + 3⟧` | no goals |

### From languages to states

**R5 · `ext w`** changes the **goal and the context**: two languages are equal when they contain the same words.
Placeholders: `{α : Type} (L K : Language α)`.

| Before | After |
|---|---|
| `⊢ L = K` | `w : List α ⊢ w ∈ L ↔ w ∈ K` |

**R6 · `rw [DFA.mem_accepts]`** changes the **goal**. The lemma is `w ∈ M.accepts ↔ M.eval w ∈ M.accept`; note
`accepts` (a set of words) and `accept` (a set of states). One `rw` rewrites one automaton; to rewrite both sides
of a goal about two automata, use it twice. Placeholders: `(M : DFA α σ) (w : List α)`.

| Before | After |
|---|---|
| `⊢ P (w ∈ M.accepts)` | `⊢ P (M.eval w ∈ M.accept)` |

**R7 · `have h : T := e`** changes the **context**: it adds `h : T`. Lean accepts `e` also when its statement
becomes `T` only after unfolding definitions. Here `hf w` is about `M.evalFrom M.start w`, and `h` states the
same fact about `M.eval w`, which is what the goal shows and what `rw [h]` looks for. Placeholders:
`(M : DFA α σ) (f : List α → σ) (hf : ∀ w, M.evalFrom M.start w = f w)`.

| Before | After `have h : M.eval w = f w := hf w` | After `rw [h]` |
|---|---|---|
| `⊢ P (M.eval w)` | `h : M.eval w = f w ⊢ P (M.eval w)` | `⊢ P (f w)` |

### Sets of classes

**R8 · `constructor`** on an `↔` changes the **goal list**: one goal for each direction. Continue each with
`intro h`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R9 · `obtain ⟨x, hx, hxy⟩ := h`** changes the **context**: a membership in `{y | ∃ x ∈ A, f x = y}` is taken
apart into the element `x`, the proof that `x ∈ A`, and the equation. It also works when the set has a name
that unfolds to this form (W3). Placeholders: `{α β : Type} (f : α → β) (A : Set α) (y : β)`; with `f x := ⟦x⟧`
it is a set of classes.

| Before | After |
|---|---|
| `h : y ∈ {y \| ∃ x ∈ A, f x = y} ⊢ G` | `x : α, hx : x ∈ A, hxy : f x = y ⊢ G` |

**R10 · `have hr := Quotient.exact h`** changes the **context**. The lemma is `⟦s⟧ = ⟦t⟧ → s ≈ t`: equal classes
have related members. `hr` fits wherever `r s t` is expected. (`Quotient.sound` is the converse.) Placeholders:
`{σ : Type} (r : Setoid σ) (s t : σ)`.

| Before | After |
|---|---|
| `h : ⟦s⟧ = ⟦t⟧ ⊢ G` | `h : ⟦s⟧ = ⟦t⟧, hr : s ≈ t ⊢ G` |

**R11 · `exact h.mp ha`** **closes** the goal `B`, from `h : A ↔ B` and `ha : A`. For the other direction use
`h.mpr`. If `h` starts with `∀`, apply it first: `(h x y hxy).mp ha`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `h : A ↔ B, ha : A ⊢ B` | no goals |

**R12 · `exact ⟨x, hx, rfl⟩`** **closes** a membership in `{y | ∃ x ∈ A, f x = y}`: you name the element, prove
that it is in `A`, and `rfl` proves the equation. Placeholders: `{α β : Type} (f : α → β) (A : Set α) (x : α)`.

| Before | After |
|---|---|
| `hx : x ∈ A ⊢ f x ∈ {y \| ∃ x ∈ A, f x = y}` | no goals |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1: a fact about runs from every state** (R1, R2, R3). In the case `a :: w` the run continues from
`len4.step s a`. `rw [ih, …]` uses `ih` at that state, and `hs : ↑(len4.step s a) = (↑s + 1) % 4` (by `rfl`)
computes it. `omega` closes the last goal:

```lean-goal
⊢ ↑(len4.evalFrom s (a :: w)) = (↑s + (a :: w).length) % 4
⊢ ↑(len4.evalFrom (len4.step s a) w) = (↑s + (a :: w).length) % 4
⊢ ((↑s + 1) % 4 + w.length) % 4 = (↑s + (w.length + 1)) % 4
```

**W2: with one fixed starting state, `ih` does not fit.** After `rw [DFA.evalFrom_cons]` (R3) the run starts in
`len4.step 0 a`, but `ih` is about runs that start in `0`:

| Before | After `rw [DFA.evalFrom_cons]` |
|---|---|
| `ih : ↑(len4.evalFrom 0 w) = w.length % 4 ⊢ ↑(len4.evalFrom 0 (a :: w)) = (a :: w).length % 4` | `ih : ↑(len4.evalFrom 0 w) = w.length % 4 ⊢ ↑(len4.evalFrom (len4.step 0 a) w) = (a :: w).length % 4` |

**W3: the member you get need not be the one you asked about** (R9, R10). From `⟦m⟧ ∈ endsIn2` you get some `n`
that ends in 2 and is related to `m`. `m` itself need not end in 2: `⟦7⟧ ∈ endsIn2`, because `⟦2⟧ = ⟦7⟧`. Only
what the relation keeps carries over, here the remainder mod 5.

| Before | After `obtain ⟨n, hn, hnm⟩ := h` | After `have hr := Quotient.exact hnm` |
|---|---|---|
| `h : ⟦m⟧ ∈ endsIn2 ⊢ m % 5 = 2` | `hn : n ∈ {n \| n % 10 = 2}, hnm : ⟦n⟧ = ⟦m⟧ ⊢ m % 5 = 2` | `hr : n ≈ m ⊢ m % 5 = 2` |

---

## Part 2 · `sameFuture_congruence`

Statement: if `sameFuture M s t`, then the states after one more letter `a` have the same future too, and `s` is
accepting exactly when `t` is. These are the two hypotheses of Part 1, so `quot M (sameFuture M) _` accepts the
same language as `M`.

`h : sameFuture M s t` is an equation of two languages, so it says something about **every** word. Each half of
the proof uses it for one well-chosen word. R5, R2 and R3 return here; `at hx` applies a `rw` to the hypothesis
`hx` instead of the goal.

**R13 · `change T at h`** changes the **context**: `h` now reads `T`. The two statements must be equal by
unfolding definitions. Here `mod5 m n` unfolds to the equation in the definition of `mod5`. Placeholders:
`(m n : ℕ)`.

| Before | After `change m % 5 = n % 5 at h` |
|---|---|
| `h : mod5 m n ⊢ G` | `h : m % 5 = n % 5 ⊢ G` |

**R14 · `have hx : x ∈ L ↔ x ∈ K := by rw [h]`** changes the **context**: from an equation of languages it takes
the statement about one word `x`. You choose `x`. Placeholders: `{α : Type} (L K : Language α) (x : List α)`.

| Before | After |
|---|---|
| `h : L = K ⊢ G` | `h : L = K, hx : x ∈ L ↔ x ∈ K ⊢ G` |

**R15 · `rw [DFA.mem_acceptsFrom]`** changes the **goal**. The lemma is
`w ∈ M.acceptsFrom s ↔ M.evalFrom s w ∈ M.accept`. For two different states, use it twice. Placeholders:
`(M : DFA α σ) (s : σ) (w : List α)`.

| Before | After |
|---|---|
| `⊢ P (w ∈ M.acceptsFrom s)` | `⊢ P (M.evalFrom s w ∈ M.accept)` |

### Worked combination (W4, on an object that is not the exercise's)

**W4: an equation of languages, used for one word.** Given `h : M.acceptsFrom s = L`, the goal is about the state
two steps after `s`. The word that leads there is `[a, b]`, so take `h` for that word (R14). Then rewrite `hx` with
R15, and with R3 twice and R2, until it is the goal:

| After R14 | After `rw [DFA.mem_acceptsFrom] at hx` | After R3, R3, R2 `at hx` |
|---|---|---|
| `hx : [a, b] ∈ M.acceptsFrom s ↔ [a, b] ∈ L ⊢ M.step (M.step s a) b ∈ M.accept ↔ [a, b] ∈ L` | `hx : M.evalFrom s [a, b] ∈ M.accept ↔ [a, b] ∈ L ⊢ M.step (M.step s a) b ∈ M.accept ↔ [a, b] ∈ L` | `hx : M.step (M.step s a) b ∈ M.accept ↔ [a, b] ∈ L ⊢ M.step (M.step s a) b ∈ M.accept ↔ [a, b] ∈ L` |

---

## Traps

- `intro w s` before `induction w` fixes the state `s`. Then `ih` is about that one state, and `rw [ih]` fails
  with "Did not find an occurrence of the pattern `(quot M r hstep).evalFrom ⟦s⟧ w`" (W2). This is a dead end:
  introduce `s` inside each case. The same happens if you compare only the runs from the two start states.
  (That weaker statement can be proved by induction on the **last** letter, as in M193: `List.reverseRecOn`.)
- Even with the right `ih`, `rw [ih]` right after R3 fails with "Did not find an occurrence of the pattern
  `(quot M r hstep).evalFrom ⟦?s⟧ w`". The run starts in `(quot M r hstep).step ⟦s⟧ a`, which `rw` does not see
  as a class. State the step as an equation first (R4), and `rw` with it.
- `simp only [quot]` replaces the automaton by its whole structure `{ step := …, start := …, accept := … }`, in
  the goal but not in `ih`. After that `rw [ih]` finds nothing.
- `rw [key]` fails on a goal with `(quot M r hstep).eval w`, although `eval` is `evalFrom` from the start state by
  definition: `rw` compares the text. Restate the fact with `eval` (R7).
- In the direction →, `exact hs` gives a type mismatch: `hs : s ∈ M.accept`, but `M.eval w ∈ M.accept` is
  expected. Equal classes do not mean equal states (W3). `hacc` is there for this step.
- `obtain ⟨s, hs, rfl⟩ := h` fails with "Tactic `subst` failed: invalid equality proof, it is not of the form
  (x = t) or (t = x)", because the equation is between two classes, not about a variable. Give it a name (R9).
- In Part 2, `rw [h]` on the goal itself fails: the goal is about `M.step s a` and `M.step t a`, not `s` and `t`.
  Go through one word (R5, R14).
- `h` for the word `w` itself, or for `w ++ [a]`, gives an `↔` that does not match the goal ("Type mismatch").
  The letter `a` is read first.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add a fact | `have h : T := by …` | TACTIC_STATES |
| induction on a word, for every state | `intro w`, `induction w with \| nil => … \| cons a w ih => …` | R1 |
| run over the empty word | `rw [DFA.evalFrom_nil]` | R2 |
| run over `a :: w` | `rw [DFA.evalFrom_cons]` | R3 |
| compute a `Quotient.map` on a class `⟦n⟧` | `rfl` | R4 |
| language equation → one word | `ext w` | R5 |
| `w ∈ M.accepts` → the state | `rw [DFA.mem_accepts]` | R6 |
| fact about `evalFrom M.start` → fact about `eval` | `have h : M.eval w = … := …` | R7 |
| split an `↔` | `constructor` | R8 |
| use `y ∈ {y \| ∃ x ∈ A, f x = y}` | `obtain ⟨x, hx, hxy⟩ := h` | R9 |
| equal classes → related members | `Quotient.exact h` | R10 |
| use an `↔` left to right | `h.mp ha` | R11 |
| prove `f x ∈ {y \| ∃ x ∈ A, f x = y}` | `exact ⟨x, hx, rfl⟩` | R12 |
| restate a hypothesis by definition | `change T at h` | R13 |
| language equation → `↔` for a chosen word | `have hx : x ∈ L ↔ x ∈ K := by rw [h]` | R14 |
| `w ∈ M.acceptsFrom s` → the state | `rw [DFA.mem_acceptsFrom]` | R15 |
| the same `rw` in a hypothesis | `rw [l] at hx` | W4 |
