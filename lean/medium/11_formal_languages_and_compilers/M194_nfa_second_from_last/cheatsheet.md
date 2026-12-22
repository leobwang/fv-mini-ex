# M194 · An NFA guesses the second-from-last symbol: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E128 (running a DFA on a word) and M193 (a state invariant for a
DFA) are good warm-ups; the parts you need are repeated here. **New here:** nondeterministic automata, whose
state after a word is a *set*, and case analysis on the last letters of a word.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `A`, `B` are properties of words (`A : List α → Prop`), and `G : Prop` is any goal.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{α σ : Type}` are any two types: `α` is the alphabet (the type of
  letters), `σ` the type of states. In the exercise `α` is `Bool` and `σ` is `Q`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's own objects: `lamp : NFA Key Lamp` is a lamp with an unreliable button. Its letters are `Key.press`
and `Key.wait`, its states `Lamp.dark` and `Lamp.lit`. After a press it may be dark or lit, whatever it was
before: `step _ press = {dark, lit}`. Waiting changes nothing: `step s wait = {s}`. Start `{dark}`, accept
`{lit}`. `doubled : Language Key` is the set of words `u ++ u`.

## Reading the goals

| You see | It means |
|---|---|
| `NFA α σ` | a nondeterministic finite automaton: a structure with fields `step : σ → α → Set σ`, `start : Set σ`, `accept : Set σ` |
| `s ∈ M.step t a` | from state `t`, on letter `a`, the automaton may move to `s` |
| `M.stepSet S a` | all states it may be in after letter `a`, if before it was in some state of the set `S` |
| `M.eval w` | the set of states it may be in after reading the word `w` from left to right, beginning in `M.start` |
| `M.evalFrom S w` | the same, but beginning in the set `S`; `M.eval w` is defined as `M.evalFrom M.start w` |
| `M.accepts` | the language of `M`: the words after which some state of `M.accept` is possible |
| `Language α` | a set of words, that is, of `List α` |
| `{w \| p w}` | the set of all `w` with the property `p w`; `w ∈ {w \| p w}` means `p w` |
| `{x}`, `{x, y}`, `∅` | the sets with one element, with two, with none; `s ∈ {x}` means `s = x` |
| `∃ t ∈ S, p t` | some `t` is in `S` and satisfies `p t`; its proofs are triples `⟨t, hS, ht⟩` |
| `w ++ [b]` | the word `w` followed by one more letter `b` |
| `if b = true then S else T` | how Lean prints `if b then S else T` for `b : Bool` |

---

## Part 1 · `second_accepts`

Statement: `second.accepts = secondFromLast`. The automaton accepts exactly the words `u ++ [true, b]`, whose
second-from-last letter is `true`.

A DFA is in one state, so its invariant says which. An NFA may be in several states at once, so its invariant
is one statement **per state**: for which words is this state possible? Each statement is proved by looking one
letter back, at the states it could have come from.

### Induction on the last letter

**R1 · `induction w using List.reverseRecOn with | nil => … | append_singleton w a ih => …`** changes the
**goal list**: one goal for the empty word, and one for a word `w ++ [a]`, with the induction hypothesis `ih` for
`w`. Placeholders: `{α : Type} (A : List α → Prop) (w : List α)`.

| Before | After |
|---|---|
| `w : List α ⊢ A w` | `⊢ A []`, `w : List α, a : α, ih : A w ⊢ A (w ++ [a])` |

### One more letter: a set of states

**R2 · `rw [NFA.eval_append_singleton]`** changes the **goal**. The lemma is
`M.eval (w ++ [a]) = M.stepSet (M.eval w) a`: the last letter is the last step. Placeholders:
`(M : NFA α σ) (w : List α) (a : α)`.

| Before | After |
|---|---|
| `⊢ P (M.eval (w ++ [a]))` | `⊢ P (M.stepSet (M.eval w) a)` |

**R3 · `rw [NFA.mem_stepSet]`** changes the **goal**. The lemma is
`s ∈ M.stepSet S a ↔ ∃ t ∈ S, s ∈ M.step t a`: `s` is possible after the letter if some state `t`, possible before
it, steps to `s`. Placeholders: `(M : NFA α σ) (S : Set σ) (a : α) (s : σ)`.

| Before | After |
|---|---|
| `⊢ P (s ∈ M.stepSet S a)` | `⊢ P (∃ t ∈ S, s ∈ M.step t a)` |

**R4 · `refine ⟨t, hS, ?_⟩`** changes the **goal**: to **prove** the `∃`, you name the state `t` it came from and
give the proof `hS` that `t` was possible. The step itself is left. If you can prove the step too, write
`exact ⟨t, hS, by simp [M]⟩` (R7). Placeholders: `(M : NFA α σ) (S : Set σ) (a : α) (s t : σ)`.

| Before | After |
|---|---|
| `hS : t ∈ S ⊢ ∃ t ∈ S, s ∈ M.step t a` | `hS : t ∈ S ⊢ s ∈ M.step t a` |

**R5 · `rintro ⟨t, hS, ht⟩`** changes the **goal and the context**: to **use** the `∃`, you take the state it
came from, about which you know only `hS` and `ht`. It is `intro h` followed by taking `h` apart; a hypothesis
already in the context is taken apart with `obtain ⟨t, hS, ht⟩ := h`. Placeholders as in R4, and `(G : Prop)`.

| Before | After |
|---|---|
| `⊢ (∃ t ∈ S, s ∈ M.step t a) → G` | `t : σ, hS : t ∈ S, ht : s ∈ M.step t a ⊢ G` |

### Evaluating a concrete automaton

**R6 · `cases t`** changes the **goal list**: one goal for each value of a type with finitely many constructors.
It works for states and for letters (`cases b` with `b : Bool` gives `false` and `true`).
`cases t <;> cases b` gives every combination. Placeholders: `(P : Lamp → Prop)`.

| Before | After |
|---|---|
| `t : Lamp ⊢ P t` | `⊢ P Lamp.dark`, `⊢ P Lamp.lit` |

**R7 · `simp [M]`** **closes** a true step: with `M` unfolded, a concrete state and a concrete letter, `M.step t a`
becomes a set written out, such as `{dark, lit}`, and `simp` finds `s` in it.

| Before | After |
|---|---|
| `⊢ Lamp.lit ∈ lamp.step Lamp.dark Key.press` | no goals |

**R8 · `simp [M] at ht`** evaluates a step in the **context**. If the step is impossible, `ht` is false and the goal
is **closed**. If it is possible, `ht` becomes `True`, which says nothing, and the goal is still there.
`simp [M] at ht ⊢` simplifies the goal as well.

| Before | After |
|---|---|
| `ht : Lamp.lit ∈ lamp.step Lamp.dark Key.wait ⊢ G` | no goals |
| `ht : Lamp.lit ∈ lamp.step Lamp.lit Key.wait ⊢ G` | `ht : True ⊢ G` |

**R9 · `rfl`** **closes** a membership in `M.eval []` (the start set) or in `M.accept`, when that set is written
`{s}` in the definition of `M` and `s` is the state you ask about. Membership in `{s}` is the equation `s = s`.

| Before | After |
|---|---|
| `⊢ Lamp.dark ∈ lamp.eval []` | no goals |
| `⊢ Lamp.lit ∈ lamp.accept` | no goals |

**R10 · `cases h`** **closes** any goal when `h` is impossible. Here `h` unfolds to `Lamp.lit = Lamp.dark`, and two
different constructors are never equal.

| Before | After |
|---|---|
| `h : Lamp.lit ∈ lamp.eval [] ⊢ G` | no goals |

### From languages to states

**R11 · `ext w`** changes the **goal and the context**: two languages are equal when they contain the same words.
Placeholders: `{α : Type} (L K : Language α)`.

| Before | After |
|---|---|
| `⊢ L = K` | `w : List α ⊢ w ∈ L ↔ w ∈ K` |

**R12 · `constructor`** changes the **goal list**: an `↔` becomes its two implications. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R13 · `rw [NFA.mem_accepts]`** changes the **goal**: `w` is accepted when some state is both accepting and
possible after `w`. Note `accepts` (a language) and `accept` (a set of states). Lean prints this state as a
capital `S`, although it is one state and not a set. Placeholders: `(M : NFA α σ) (w : List α)`.

| Before | After |
|---|---|
| `⊢ P (w ∈ M.accepts)` | `⊢ P (∃ S ∈ M.accept, S ∈ M.evalFrom M.start w)` |

**R14 · `rintro ⟨s, rfl, h⟩`** changes the **goal and the context**. It is R5 with `rfl` in the place of `hS`.
`s ∈ lamp.accept` unfolds to `s = Lamp.lit`, and `rfl` uses this equation up by writing `Lamp.lit` for `s`.
Placeholders: `(w : List Key) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ (∃ s ∈ lamp.accept, s ∈ lamp.evalFrom lamp.start w) → G` | `h : Lamp.lit ∈ lamp.evalFrom lamp.start w ⊢ G` |

**R15 · `exact h`** **closes** the goal also when `h` equals it only after unfolding a definition. `M.eval w` is
defined as `M.evalFrom M.start w`, so either one proves the other. `rw` does not see this (Traps).
Placeholders: `(M : NFA α σ) (w : List α) (s : σ)`.

| Before | After |
|---|---|
| `h : s ∈ M.evalFrom M.start w ⊢ s ∈ M.eval w` | no goals |

### Cutting and regrouping words

**R16 · `rcases List.eq_nil_or_concat' w with rfl | ⟨v, a, rfl⟩`** changes the **goal list and the context**. The
lemma is `w = [] ∨ ∃ v a, w = v ++ [a]`. Each `rfl` replaces `w` everywhere. This is R1 without the induction
hypothesis. Placeholders: `{α : Type} (A : List α → Prop) (w : List α)`.

| Before | After |
|---|---|
| `w : List α, h : A w ⊢ G` | `h : A [] ⊢ G`, `v : List α, a : α, h : A (v ++ [a]) ⊢ G` |

**R17 · `rw [e] at h`** changes the **context**. `e` may be an `↔` under `∀`: Lean finds the `v` and `a` that fit,
and replaces the left side by the right side. Placeholders: `(A B : List α → Prop)
(e : ∀ v a, A (v ++ [a]) ↔ B v)`.

| Before | After |
|---|---|
| `h : A (w ++ [a]) ⊢ G` | `h : B w ⊢ G` |

**R18 · `subst h`** changes the **goal and the context**: it uses up the equation `h : a = c`, where at least one side
is a variable, and leaves one name for both. With two variables, Lean keeps the left one, as here; with `h : c = true`
it writes `true` for `c`. `rintro rfl` does the same for an equation that is still in the goal (`c = true → …`).
Placeholders: `{α : Type} (P : α → Prop) (a c : α)`.

| Before | After |
|---|---|
| `hc : P c, h : a = c ⊢ P a` | `hc : P a ⊢ P a` |

**R19 · `rw [List.append_cons]`** changes the **goal**. The lemma is `u ++ a :: v = u ++ [a] ++ v`, and `[a, b]` is
`a :: [b]`. Both sides are the same word, but only the second ends in a separate `++ [b]`, which R2 and R17
need. Placeholders: `{α : Type} (u : List α) (a b : α)`.

| Before | After |
|---|---|
| `⊢ P (u ++ [a, b])` | `⊢ P (u ++ [a] ++ [b])` |

**R20 · `exact ⟨x, by simp⟩`** **closes** `w ∈ L` when `L` is defined as `{w | ∃ x, w = …}`. You choose `x`, and `simp`
proves the equation between the two ways to write the word. With `∃ x y, …`, give both: `⟨x, y, by simp⟩`.
Placeholders: `(a : Key) (u : List Key)`; here `x` is `u ++ [a]`.

| Before | After |
|---|---|
| `⊢ u ++ [a] ++ u ++ [a] ∈ doubled` | no goals |

### Worked combinations (W1–W4, on objects that are not the exercise's)

**W1: one step forward.** The lamp may be lit after `w`, so it may be dark after `w ++ [press]`. R2, R3, then R4
with the state `lit`; R7 closes the last goal:

```lean-goal
⊢ Lamp.dark ∈ lamp.eval (w ++ [Key.press])
⊢ Lamp.dark ∈ lamp.stepSet (lamp.eval w) Key.press
⊢ ∃ t ∈ lamp.eval w, Lamp.dark ∈ lamp.step t Key.press
⊢ Lamp.dark ∈ lamp.step Lamp.lit Key.press
```

**W2: one step backward.** A dark lamp is not lit after waiting. R3 and R5 give an unknown state `t`; try them all
with `cases t <;> simp [lamp] at ht` (R6, R8). `dark` is closed, because the step is impossible. `lit` survives,
and there `hS` is what cannot be true (R10):

| After `rintro ⟨t, hS, ht⟩` | After `cases t <;> simp [lamp] at ht` |
|---|---|
| `t : Lamp, hS : t ∈ {Lamp.dark}, ht : Lamp.lit ∈ lamp.step t Key.wait ⊢ False` | `hS : Lamp.lit ∈ {Lamp.dark}, ht : True ⊢ False` |

**W3: a fact for every word.** The lamp is always in at least one state, by induction (R1). In the second case, take
the old state `t` from `ih`, then look at the letter (R6). After `press` name `dark`, after `wait` name `t`:

```lean-goal
⊢ ∃ s, s ∈ lamp.eval (w ++ [a])
⊢ ∃ s, s ∈ lamp.stepSet (lamp.eval w) a
⊢ Lamp.dark ∈ lamp.stepSet (lamp.eval w) Key.press
⊢ t ∈ lamp.stepSet (lamp.eval w) Key.wait
```

**W4: using a fact about "one more letter" several times.** With `e : ∀ v a, A (v ++ [a]) ↔ A v`, first regroup the
word until every letter stands in its own `++ [_]` (R19, twice), then `rw [e]` removes one letter at a time:

```lean-goal
⊢ A (u ++ [a, b, c])
⊢ A (u ++ [a] ++ [b, c])
⊢ A (u ++ [a] ++ [b] ++ [c])
⊢ A (u ++ [a] ++ [b])
⊢ A u
```

---

## Traps

- One statement about `q2` alone, proved by induction, gets stuck: `ih` speaks of `q2` after `w`, but `q2` after
  `w ++ [b]` depends on `q1` after `w`. State a fact for each state, and start with the state that needs no other.
- `second.eval w` and `second.evalFrom second.start w` are equal by definition but are different text. After R13 and
  R14 the hypothesis has the second form, and `rw [h2] at h` stops with the error below. Lean writes `s ∈ S` here as
  `@Membership.mem Q (Set Q) Set.instMembership S s`; the difference to look for is `eval` against `evalFrom`.
  The fact `acc` (R15) goes back to `eval` once and for all.

  ```text
  Did not find an occurrence of the pattern
    @Membership.mem Q (Set Q) Set.instMembership (second.eval (?w ++ [?b])) Q.q2
  in the target expression
    @Membership.mem Q (Set Q) Set.instMembership (second.evalFrom second.start (v ++ [b])) Q.q2
  ```

- Lean does not regroup the word `u ++ [true, b]` for you. In step 5, `rw [h2]` without R19 stops with "Did not find an
  occurrence of the pattern `Q.q2 ∈ second.eval (?w ++ [?b])` in the target expression
  `Q.q2 ∈ second.eval (u ++ [true, b])`". Use R19 first.
- `List.eq_nil_or_concat` without the prime gives the word as `v.concat a`, which is not the text `v ++ [a]`, and
  `rw` fails in the same way. Use the lemma with the prime, `List.eq_nil_or_concat'`.
- `simp [second]` before you have named or split the state replaces `second` inside `second.eval w` by the whole structure
  `{ step := …, … }`, and the goal stays open. Apply it only to a step (R7, R8).
- `simp [second]` needs the letter as well: from `q0` with an unknown letter `b` it stops at
  `Q.q0 ∈ if b = true then {Q.q0, Q.q1} else {Q.q0}`. Do `cases b` first.
- `decide` cannot check `Q.q1 ∈ second.step Q.q0 true`: "failed to synthesize `Decidable …`". The step is a `Set`, and
  Lean has no general decision procedure for membership in one. `simp [second]` works.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add a fact | `have h : T := by …` | TACTIC_STATES |
| induction on the last letter | `induction w using List.reverseRecOn with …` | R1 |
| `s ∈ M.eval (w ++ [a])` → where it came from | `rw [NFA.eval_append_singleton, NFA.mem_stepSet]` | R2, R3 |
| prove it: name the previous state | `refine ⟨t, hS, ?_⟩` | R4 |
| use it: take the previous state | `rintro ⟨t, hS, ht⟩` | R5 |
| try all states and letters | `cases t <;> cases b` | R6 |
| evaluate a concrete step | `simp [M]` / `simp [M] at ht` | R7, R8 |
| the start state, empty word | `rfl` | R9 |
| another state, empty word | `cases h` | R10 |
| language equation → one word | `ext w` | R11 |
| `↔` → two implications | `constructor` | R12 |
| `w ∈ M.accepts` → the states | `rw [NFA.mem_accepts]` | R13 |
| take the only accepting state | `rintro ⟨s, rfl, h⟩` | R14 |
| `evalFrom M.start w` is `eval w` | `exact h` | R15 |
| cut off the last letter | `rcases List.eq_nil_or_concat' w with rfl \| ⟨v, a, rfl⟩` | R16 |
| use an `↔` in a hypothesis | `rw [e] at h` | R17 |
| use up `c = true` | `subst h`, `rintro rfl` | R18 |
| `u ++ [a, b]` → `u ++ [a] ++ [b]` | `rw [List.append_cons]` | R19 |
| `w ∈ {w \| ∃ x, w = …}` | `exact ⟨x, by simp⟩` | R20 |
