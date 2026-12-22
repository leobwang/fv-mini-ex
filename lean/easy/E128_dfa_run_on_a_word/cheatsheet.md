# E128 · Running a DFA on a word: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `rw`, `rfl`, `simp only` and structures.
**New here:** Mathlib's automata, and the vocabulary that the formal-languages topic uses:

- **The alphabet** is a type `α`; its elements are the letters. Here `α` is `Bool`.
- **A word** is a list of letters, `w : List α`. The head of the list is read first, and `[]` is the
  empty word.
- **A language** is a set of words. Mathlib writes it `Language α`, which is `Set (List α)`.
- **A DFA** (deterministic finite automaton) `M : DFA α σ` has a type of states `σ` and three fields:
  the transition function `M.step : σ → α → σ`, the start state `M.start : σ`, and the set of accepting
  states `M.accept : Set σ`. Mathlib does not require `σ` to be finite. A theorem that needs it says
  `[Fintype σ]`; this one does not.
- **The run** of `M` on `w` starts in `M.start` and takes one `M.step` per letter. `M` accepts `w` when the
  last state is in `M.accept`.

The two runs of `parity` on paper, with the state after each letter:

| Word | Start | After letter 1 | After letter 2 | After letter 3 | Accepted? |
|---|---|---|---|---|---|
| `[true, false, true]` | `false` | `true` | `true` | `false` | yes |
| `[true]` | `false` | `true` | | | no |

## How to read an entry

Each entry is one tactic, or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal", for example `P : σ → Prop`. The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal, such as `… ∉ M.accept`.
- `{α σ : Type}` are any alphabet and any type of states.
- The guide's `allA : DFA AB Bool` plays the role of the exercise's `parity`. Its alphabet `AB` has the two
  letters `AB.a` and `AB.b`, and `isA : AB → Bool` is `true` for `AB.a` only. It has `step s x := s && isA x`,
  `start := true` and `accept := {true}`, so it accepts the words whose letters are all `a`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `M.accepts` | the language of `M`: a set of **words** |
| `M.accept` | the accepting states of `M`: a set of **states** |
| `w ∈ M.accepts` | `M` accepts `w` |
| `M.eval w` | the state in which the run of `M` on `w` ends |
| `M.evalFrom s w` | the same, but the run begins in state `s`. It is defined as `List.foldl M.step s w` |
| `M.step s a` | the state after reading the letter `a` in state `s` |
| `x ∉ S` | `¬ x ∈ S` |
| `{false}` | the set whose only element is `false` |
| `false ^^ true` | `xor false true`: `true` when exactly one side is `true` |

---

## Part 1 · `parity_accepts_two_trues`

Statement: `parity` accepts the word `[true, false, true]`, which has two `true`s.

**R1 · `rw [DFA.mem_accepts]`** changes the **goal**: "the word is in the language" becomes "the run ends in an
accepting state". The lemma is `DFA.mem_accepts : w ∈ M.accepts ↔ M.eval w ∈ M.accept`. It also rewrites
under `¬`, so it works on a `∉`. Placeholders: `{α σ : Type} (M : DFA α σ) (w : List α)`.

| Before | After |
|---|---|
| `⊢ w ∈ M.accepts` | `⊢ M.eval w ∈ M.accept` |

**R2 · `rfl`** **closes** the goal when the automaton and the word are concrete, the accepting set is a
one-element set `{a}`, and the run ends in `a`. By definition `x ∈ {a}` is `x = a`, so `rfl` only has to
compute the run and compare the two sides.

| Goal | Closed by |
|---|---|
| `⊢ allA.eval [AB.a, AB.a] ∈ allA.accept` | `rfl` |

**W1 · an accepted word** (guide W1): R1, then `rfl` closes the last line.

```lean-goal
⊢ [AB.a, AB.a, AB.a] ∈ allA.accepts
⊢ allA.eval [AB.a, AB.a, AB.a] ∈ allA.accept
```

---

## Part 2 · `parity_rejects_one_true`

Statement: `parity` does not accept the word `[true]`. Without this half, an automaton that accepts every word
would do. The goal is a `∉`, which `rfl` cannot prove, so here you unfold the run. Start with R1.

### The run, letter by letter

**R3 · `rw [DFA.eval]`** changes the **goal**: it unfolds the definition of `DFA.eval`, a run that begins in
the start state. Placeholders: `{α σ : Type} (M : DFA α σ) (w : List α) (P : σ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (M.eval w)` | `⊢ P (M.evalFrom M.start w)` |

**R4 · `rw [DFA.evalFrom_cons]`** changes the **goal**: the automaton reads the first letter. The lemma is
`M.evalFrom s (a :: w) = M.evalFrom (M.step s a) w`. A word `[a]` is `a :: []`, so the lemma applies to it too.
Use it once per letter. Placeholders:
`{α σ : Type} (M : DFA α σ) (s : σ) (a : α) (w : List α) (P : σ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (M.evalFrom s (a :: w))` | `⊢ P (M.evalFrom (M.step s a) w)` |

**R5 · `rw [DFA.evalFrom_nil]`** changes the **goal**: no letters are left, so the run ends where it is. The
lemma is `M.evalFrom s [] = s`. Placeholders: `{α σ : Type} (M : DFA α σ) (s : σ) (P : σ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (M.evalFrom s [])` | `⊢ P s` |

### Computing with a concrete automaton

**R6 · `simp only [M]`**, with `M` the name of a defined automaton, changes the **goal**: `M.step`, `M.start` and
`M.accept` become the values given in the definition. Placeholders:
`(x : AB) (P : Bool → Set Bool → Prop)`.

| Before | After |
|---|---|
| `⊢ P (allA.step allA.start x) allA.accept` | `⊢ P (true && isA x) {true}` |

**R7 · `decide`** **closes** a concrete statement about `Bool` by computing whether it is true. Membership in a
set written out as `{a}` is such a statement: `x ∈ {a}` means `x = a`.

| Goal | Closed by |
|---|---|
| `⊢ (true && false) ∉ {true}` | `decide` |

**W2 · a rejected word of two letters** (guide W2): R1, R3, R4 twice, R5, R6. R7 closes the last line.

```lean-goal
⊢ [AB.a, AB.b] ∉ allA.accepts
⊢ allA.eval [AB.a, AB.b] ∉ allA.accept
⊢ allA.evalFrom allA.start [AB.a, AB.b] ∉ allA.accept
⊢ allA.evalFrom (allA.step allA.start AB.a) [AB.b] ∉ allA.accept
⊢ allA.evalFrom (allA.step (allA.step allA.start AB.a) AB.b) [] ∉ allA.accept
⊢ allA.step (allA.step allA.start AB.a) AB.b ∉ allA.accept
⊢ (true && isA AB.a && isA AB.b) ∉ {true}
```

**W3 · the same in one step** (guide W3): `simp [DFA.mem_accepts, DFA.eval, allA, isA]`. `simp` uses R4 and R5 by
itself, but it needs the names of R1, R3, the automaton, and any function of yours that the automaton uses.
With `parity` in place of `allA, isA`, this form proves both theorems of the exercise.

---

## Traps

- `decide` on `[true] ∉ parity.accepts` fails with "failed to synthesize Decidable …", and so it does after R1.
  `M.accept` is a `Set`, an arbitrary property of states, and Lean has no general procedure to test
  membership in one. After R6 the set is written out as `{false}`, and `decide` works.
- `rfl` on a `∉` fails with "Expected the goal to be a binary relation".
- `M.accepts` and `M.accept` differ by one letter. The first contains words, the second contains states.
- `rw [DFA.evalFrom_cons]` right after R1 fails with "Did not find an occurrence of the pattern": the goal says
  `eval`, not yet `evalFrom` (R3).
- `simp [parity]` alone only replaces the name `parity` by its fields and stops at `[true] ∉ { … }.accepts`.
  `DFA.mem_accepts` is not in `simp`'s default set, so name it (W3).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `w ∈ M.accepts` → the run ends in an accepting state | `rw [DFA.mem_accepts]` | R1 |
| concrete run ends in the only accepting state | `rfl` | R2 |
| `M.eval w → M.evalFrom M.start w` | `rw [DFA.eval]` | R3 |
| read one letter | `rw [DFA.evalFrom_cons]` | R4 |
| no letters left | `rw [DFA.evalFrom_nil]` | R5 |
| use the fields of a concrete automaton | `simp only [M]` | R6 |
| a concrete statement about `Bool` | `decide` | R7 |
| all of it at once | `simp [DFA.mem_accepts, DFA.eval, M]` | W3 |
| see the state | infoview | |
