# M193 · A DFA that computes a binary number mod 3: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E128 (running a DFA on a word) is the warm-up: it introduces
`DFA`, `Language` and `DFA.mem_accepts`. The parts you need are repeated here. **New here:** proving two
languages equal, a number computed from a word with `foldl`, and induction on the last letter of a word.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{α σ : Type}` are any two types: `α` is the alphabet (the type of
  letters), `σ` the type of states. In the exercise `α` is `Bool` and `σ` is `Fin 3`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's own objects: `len4 : DFA Bool (Fin 4)` counts the letters read mod 4 (step `s ↦ (s + 1) % 4`, start
0, accept `{0}`), `fourfold : Language Bool` is the set of words whose length is a multiple of 4, and
`total w` is the sum of `w : List ℕ`, written with `foldl`.

## Reading the goals

| You see | It means |
|---|---|
| `DFA α σ` | a deterministic finite automaton: a structure with fields `step : σ → α → σ`, `start : σ`, `accept : Set σ` |
| `M.eval w` | the state reached from `M.start` after reading the word `w` from left to right |
| `M.accepts` | the language of `M`: the words `w` with `M.eval w ∈ M.accept` |
| `Language α` | a set of words, that is, of `List α` |
| `{w \| p w}` | the set of all `w` with the property `p w`; `w ∈ {w \| p w}` means `p w` |
| `{0}` | the set whose only element is `0`; `s ∈ {0}` means `s = 0` |
| `w ++ [b]` | the word `w` followed by one more letter `b` |
| `List.foldl f c w` | start with `c`; for each letter `a` of `w`, from the left, replace the current value `x` by `f x a` |
| `s : Fin 3` | a natural number below 3; `⟨n, p⟩` builds one from `n : ℕ` and a proof `p : n < 3` |
| `↑s` | the state `s` as a natural number; you type `s.val`. This is Mathlib's `Fin.val`, not the exercise's `val` |
| `val w` | the exercise's own function: the number that the **word** `w` stands for |
| `if b = true then 1 else 0` | how Lean prints `if b then 1 else 0` for `b : Bool` |

---

## Part 1 · `mod3_accepts`

Statement: `mod3.accepts = multiplesOf3`. The automaton accepts exactly the words whose binary value is a
multiple of 3.

The state is all the automaton remembers about the letters read so far. So first say, for **every** word, which
number the state holds (a *state invariant*), and prove it one letter at a time. Which words are accepted is
then a statement about that number.

### Induction on the last letter

**R1 · `intro w`** changes the **goal and the context**: it names the word of a `∀`. Placeholders: `{α : Type}
(Q : List α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (w : List α), Q w` | `w : List α ⊢ Q w` |

**R2 · `induction w using List.reverseRecOn with | nil => … | append_singleton w a ih => …`** changes the
**goal list**: one goal for the empty word, and one for a word `w ++ [a]`, with the induction hypothesis `ih` for
`w`. Plain `induction w` splits off the first letter instead (W4). Placeholders: `{α : Type}
(Q : List α → Prop) (w : List α)`.

| Before | After |
|---|---|
| `w : List α ⊢ Q w` | `⊢ Q []`, `w : List α, a : α, ih : Q w ⊢ Q (w ++ [a])` |

### One more letter: the DFA

**R3 · `rw [DFA.eval_append_singleton]`** changes the **goal**. The lemma is
`M.eval (w ++ [a]) = M.step (M.eval w) a`: the last letter is the last step. Placeholders:
`(M : DFA α σ) (w : List α) (a : α)`.

| Before | After |
|---|---|
| `⊢ P (M.eval (w ++ [a]))` | `⊢ P (M.step (M.eval w) a)` |

**R4 · `rfl`** **closes** an equation whose two sides compute to the same thing. Lean unfolds the definition of
a concrete automaton to find its `step` and `start`, and `↑⟨n, p⟩` computes to `n`. It also closes the case of the
empty word. Placeholders: `(s : Fin 4) (b : Bool)`.

| Before | After |
|---|---|
| `⊢ ↑(len4.step s b) = (↑s + 1) % 4` | no goals |
| `⊢ ↑(len4.eval []) = [].length % 4` | no goals |

### One more letter: a `foldl`

**R5 · `unfold f`** changes the **goal**: it replaces the defined name `f` by its body, everywhere in the goal.
Placeholders: `(w : List ℕ)`, and `total` defined by `def total (w : List ℕ) : ℕ := w.foldl (fun n d => n + d) 0`.

| Before | After |
|---|---|
| `⊢ P (total w)` | `⊢ P (List.foldl (fun n d => n + d) 0 w)` |

**R6 · `rw [List.foldl_append]`** changes the **goal**: folding over `u ++ v` is folding over `v`, starting from
the result of the fold over `u`. Placeholders: `{α β : Type} (f : β → α → β) (c : β) (u v : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f c (u ++ v))` | `⊢ P (List.foldl f (List.foldl f c u) v)` |

**R7 · `rw [List.foldl_cons]`, then `rw [List.foldl_nil]`** change the **goal**: a fold over the one-letter word
`[a]` is one application of `f`. Placeholders: `{α β : Type} (f : β → α → β) (c : β) (a : α)`.

| Before | After `rw [List.foldl_cons]` | After `rw [List.foldl_nil]` |
|---|---|---|
| `⊢ P (List.foldl f c [a])` | `⊢ P (List.foldl f (f c a) [])` | `⊢ P (f c a)` |

### Arithmetic with `%`

**R8 · `omega`** **closes** a goal of linear arithmetic over `ℕ` or `ℤ`: `+`, `-`, `*`, `/` and `%` by a numeral,
`=`, `<`, `≤` and the connectives. It uses such hypotheses from the context, so there is no need to `rw` with them
first. Any other term, such as `↑(M.eval w)` or an `if … then … else …` over `ℕ`, counts as one unknown number.
That is enough here, because the same `if` stands on both sides. When the value of an `if` matters, use `split_ifs`
first: `omega` alone does not prove `(if b = true then 2 else 0) ≤ 2` over `ℕ`. Here it proves that taking the
remainder early does not change the final remainder. Placeholders: `(a r : ℕ) (b : Bool)`.

| Before | After |
|---|---|
| `hr : r = a % 5 ⊢ (3 * r + if b = true then 2 else 0) % 5 = (3 * a + if b = true then 2 else 0) % 5` | no goals |

### From languages to states

**R9 · `ext w`** changes the **goal and the context**: two languages are equal when they contain the same words.
Placeholders: `{α : Type} (L K : Language α)`.

| Before | After |
|---|---|
| `⊢ L = K` | `w : List α ⊢ w ∈ L ↔ w ∈ K` |

**R10 · `rw [DFA.mem_accepts]`** changes the **goal**. The lemma is `w ∈ M.accepts ↔ M.eval w ∈ M.accept`; note
`accepts` (a language) and `accept` (a set of states). Placeholders: `(M : DFA α σ) (w : List α)`.

| Before | After |
|---|---|
| `⊢ P (w ∈ M.accepts)` | `⊢ P (M.eval w ∈ M.accept)` |

**R11 · `change T`** changes the **goal** to `T`, when the two are equal by unfolding definitions. Here
`len4.accept` unfolds to `{0}`, membership in `{0}` to `= 0`, and `w ∈ fourfold` to the condition that defines
`fourfold`. It would see through `w ∈ len4.accepts` too, but after R10 the goal shows which state to write about.
Placeholders: `(w : List Bool)`.

| Before | After `change len4.eval w = 0 ↔ w.length % 4 = 0` |
|---|---|
| `⊢ len4.eval w ∈ len4.accept ↔ w ∈ fourfold` | `⊢ len4.eval w = 0 ↔ w.length % 4 = 0` |

**R12 · `rw [Fin.val_eq_zero_iff]`** changes the **goal**. The lemma is `↑s = 0 ↔ s = 0`: on the left `0 : ℕ`, on
the right `0 : Fin (n + 1)`. Placeholders: `{n : ℕ} (s : Fin (n + 1))`; `Fin 3` is `Fin (2 + 1)`.

| Before | After |
|---|---|
| `⊢ P (↑s = 0)` | `⊢ P (s = 0)` |

### Worked combinations (W1–W4, on objects that are not the exercise's)

**W1: one more element in a `foldl`** (R5, R6, R7), for `total (w ++ [d]) = total w + d`. After the last `rw`
both sides are the same, and `rw` closes the goal by itself:

```lean-goal
⊢ total (w ++ [d]) = total w + d
⊢ List.foldl (fun n d => n + d) 0 (w ++ [d]) = List.foldl (fun n d => n + d) 0 w + d
⊢ List.foldl (fun n d => n + d) (List.foldl (fun n d => n + d) 0 w) [d] = List.foldl (fun n d => n + d) 0 w + d
```

**W2: a state invariant for every word.** Induction (R2) on `↑(len4.eval w) = w.length % 4`. In the second case,
`hs : ↑(len4.eval (w ++ [b])) = (↑(len4.eval w) + 1) % 4` (R3, R4) describes one step of the state. Computing the
new length leaves a goal that `omega` (R8) closes from `hs` and `ih`:

```lean-goal
⊢ ↑(len4.eval (w ++ [b])) = (w ++ [b]).length % 4
⊢ ↑(len4.eval (w ++ [b])) = (w.length + 1) % 4
```

**W3: from the invariant to the language.** R9, R10, R11, then the invariant right to left, then R12. `rw` closes
the last `↔` by itself, because both sides have become the same:

```lean-goal
⊢ len4.accepts = fourfold
⊢ w ∈ len4.accepts ↔ w ∈ fourfold
⊢ len4.eval w ∈ len4.accept ↔ w ∈ fourfold
⊢ len4.eval w = 0 ↔ w.length % 4 = 0
⊢ len4.eval w = 0 ↔ ↑(len4.eval w) = 0
```

**W4: plain `induction w` gets stuck on a `foldl`.** After R7's `rw [List.foldl_cons]` the fold starts at `0 + d`,
but `ih` is about a fold that starts at `0`:

| Before | After `rw [List.foldl_cons]` |
|---|---|
| `ih : List.foldl (fun n d => n + d) 0 w = w.sum ⊢ List.foldl (fun n d => n + d) 0 (d :: w) = (d :: w).sum` | `ih : List.foldl (fun n d => n + d) 0 w = w.sum ⊢ List.foldl (fun n d => n + d) (0 + d) w = (d :: w).sum` |

Either split off the last letter (R2), or prove a more general fact, for every starting value.

---

## Traps

- Plain `induction w` puts the new letter in front, and `ih` no longer fits (W4). The automaton has the same
  problem: after the first letter it may be in another state than `start` (after `true`, `mod3` is in state 1),
  but `ih` is about runs that begin in `start`.
- An invariant only for accepted words ("if `w` is accepted, then …") is too weak: in the induction, `w` can be
  rejected and `w ++ [b]` accepted. State what the state is for every word.
- `simp only [mod3]` also replaces the `mod3` inside `mod3.eval w` by the whole structure `{ step := …, … }`, and
  `ih` then no longer matches the goal. Use `rfl` on a small equation (R4) instead of unfolding the automaton.
- `rw [val]` unfolds only one use, `val (w ++ [b])`, and leaves the other `val w` folded. `unfold val` (R5)
  unfolds both.
- `rw [← inv w]` needs `val w % 3` to appear in the goal. Before `change` (R11) it is hidden inside
  `w ∈ multiplesOf3`.
- `decide` cannot check a concrete word such as `[true, true] ∈ mod3.accepts`: `accept` is a `Set`, and Lean has
  no decision procedure for membership in it. `rw [DFA.mem_accepts]; rfl` works.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add a fact | `have h : T := by …` | TACTIC_STATES |
| name the word of a `∀` | `intro w` | R1 |
| induction on the last letter | `induction w using List.reverseRecOn with …` | R2 |
| state after `w ++ [a]` | `rw [DFA.eval_append_singleton]` | R3 |
| compute one step of a concrete DFA | `rfl` | R4 |
| replace a name by its body | `unfold f` | R5 |
| `foldl` over `u ++ v` | `rw [List.foldl_append]` | R6 |
| `foldl` over `[a]` | `rw [List.foldl_cons, List.foldl_nil]` | R7 |
| linear goal with `%` (an `if` is one unknown number) | `omega` | R8 |
| language equation → one word | `ext w` | R9 |
| `w ∈ M.accepts` → the state | `rw [DFA.mem_accepts]` | R10 |
| restate the goal by definition | `change T` | R11 |
| `↑s = 0` → `s = 0` | `rw [Fin.val_eq_zero_iff]` | R12 |
