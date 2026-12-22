# M228 · Stop-and-wait delivers everything under bounded loss: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `structure`, `match`, recursive `def`, `induction` on `ℕ`,
`have`, `simp`. **New here:** a protocol as a deterministic run driven by an oracle, liveness as a bound on
the number of rounds, a fairness hypothesis, an invariant of a run, and list prefixes `<+:`. M226 proves
safety of the same protocol over a much worse channel; you do not need it here.
`grind` and `try?` (which calls `grind`) are banned here: given the right lemmas, `grind` proves `inv_round` in
one call. The case analysis it skips is part of the exercise.

A *safety* property says that nothing bad happens: `out <+: input`. A *liveness* property says that something
good happens at some point: everything gets delivered. Safety holds whatever the channel does. Liveness needs an
assumption on the channel, called *fairness*, because a channel that loses everything delivers nothing.

Here fairness is *bounded*: `Fair K dOK aOK` says that every `K + 1` consecutive rounds contain a round `u` in
which both packets arrive. So liveness also comes with a deadline: `n` elements after `n * (K + 1)` rounds.

The proof has two halves:

- **Safety** is the invariant `Inv`: `out` is a prefix of `input`, and its length is `i` or `i + 1`. It is
  `i + 1` when the element arrived and its ack was lost.
- **Progress** is about the number `i` alone: it never goes down, and it goes up in every window of `K + 1`
  rounds until the whole input is sent. The first of these facts, `i_mono`, comes with its proof; you use it in
  Parts 2 and 3.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{β : Type}` is any type.
- Entries that need a state use the guide's toy *lift*: `Lift` has the fields `floor : ℕ` and `log : List ℕ`, and
  `LiftOk top e` is `e.floor ≤ top ∧ e.log.length ≤ e.floor`. In the exercise, `Inv` plays the role of `LiftOk`.
- Entries that need a run use the guide's toy *rain barrel*: `day rain t w` is `w + 1` if `rain t`, else `w`;
  `level rain t` is the content after `t` days; `Wet K rain` says that it rains at least once in any `K + 1`
  days. In the exercise, `round` works like `day`, `run` like `level`, and `Fair` like `Wet`.
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `s.i`, `s.out` | the fields of the state `s` |
| `{ i := s.i + 1, out := s.out ++ [m] }` | the state with these two fields |
| `run input dOK aOK t` | the state after `t` rounds; `(run input dOK aOK t).i` is its field `i` |
| `dOK t = true` | the data packet of round `t` arrives. Lean writes `= true` because `dOK t` is a `Bool` |
| `l₁ <+: l₂` | `l₁` is a prefix of `l₂`: `l₂` is `l₁` followed by some list |
| `l[n]?` | `some a` if `a` is the element of `l` at position `n` (from 0), and `none` past the end |
| `(some a).toList` | the list `[a]`; `none.toList` is `[]` |
| `List.take n l` | the first `n` elements of `l`, or all of `l` if it is shorter |
| `min a b` | the smaller of the two numbers |
| `case h_1`, `case h_2` | the goals that `split` makes from a `match`, in the order of its cases |
| `x✝`, `heq✝` | names Lean made up; you cannot type them. `rename_i` replaces them (R3) |

---

## Part 1 · `inv_round`

Statement: if `Inv` holds in `s`, it holds after one more round, whatever is lost in that round.

### Opening the round

**R1 · `obtain ⟨ha, hb⟩ := h`** changes the **context**: it splits a hypothesis `A ∧ B`. It also works when `h`
is stated with a definition that unfolds to an `∧`. `Inv` has three parts, so write three names.
Placeholders: `(top : ℕ) (e : Lift) (G : Prop)`.

| Before | After |
|---|---|
| `h : LiftOk top e ⊢ G` | `hf : e.floor ≤ top, hl : e.log.length ≤ e.floor ⊢ G` |

**R2 · `unfold f`** changes the **goal**: it replaces the name `f` by its body.
Placeholders: `(rain : ℕ → Bool) (t w : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (day rain t w)` | `⊢ P (if rain t = true then w + 1 else w)` |

**R3 · `split`, then `rename_i x hx`** changes the **goal list**: one goal per case of a `match`, each with an
equation that says which case it is. The new names end in `✝`; `rename_i` renames the last ones, in the order in
which the infoview lists them. Placeholders:
`{β : Type} (l : List β) (n : ℕ) (a : β) (f : β → β) (P : β → Prop)`.

| After `split` | After `rename_i x hx` in the second goal |
|---|---|
| `heq✝ : l[n]? = none ⊢ P a`, `heq✝ : l[n]? = some x✝ ⊢ P (f x✝)` | `hx : l[n]? = some x ⊢ P (f x)` |

Before `split`, the goal is `P` of `match l[n]? with | none => a | some x => f x`.

### The element that is appended

**R4 · `rw [List.prefix_iff_eq_take] at hp ⊢`** changes the **goal and the context**. The lemma is
`l₁ <+: l₂ ↔ l₁ = List.take l₁.length l₂`: a prefix is what you get by taking its own length. `at hp ⊢`
rewrites both `hp` and the goal. Placeholders: `{β : Type} (l₁ l₂ l : List β)`.

| Before | After |
|---|---|
| `hp : l₁ <+: l ⊢ l₂ <+: l` | `hp : l₁ = List.take l₁.length l ⊢ l₂ = List.take l₂.length l` |

**R5 · `rw [List.length_append]`, then `rw [List.length_singleton]`** changes the **goal**: the length of a
list with one element appended. Placeholders: `{β : Type} (l : List β) (a : β) (P : ℕ → Prop)`.

| Before | After `List.length_append` | After `List.length_singleton` |
|---|---|---|
| `⊢ P (l ++ [a]).length` | `⊢ P (l.length + [a].length)` | `⊢ P (l.length + 1)` |

**R6 · `rw [List.take_add_one]`** changes the **goal**. The lemma is
`List.take (n + 1) l = List.take n l ++ l[n]?.toList`: taking one more element appends the element at position
`n`, if there is one. Placeholders: `{β : Type} (l : List β) (n : ℕ) (P : List β → Prop)`.

| Before | After |
|---|---|
| `⊢ P (List.take (n + 1) l)` | `⊢ P (List.take n l ++ l[n]?.toList)` |

Then `rw` with `hm : l[n]? = some a` turns `l[n]?.toList` into `(some a).toList`.

**R7 · `rfl`** **closes** an equation whose two sides compute to the same value. Placeholders:
`{β : Type} (l : List β) (a : β)`.

| Before | After |
|---|---|
| `⊢ l ++ [a] = l ++ (some a).toList` | no goals |

### The branches

**R8 · `split_ifs with h1 h2`** changes the **goal list**: one goal per combination of the conditions of the
`if`s. The names are used up in the order in which the goals meet the conditions. So a condition that is
tested in two branches needs its name twice, as in `split_ifs with h1 h2 h2`. Placeholders:
`{β : Type} (A B : Prop) [Decidable A] [Decidable B] (a b c : β) (P : β → Prop)` (`Decidable` means that Lean can
evaluate the condition; comparisons of numbers and `Bool`s qualify).

| Before | After |
|---|---|
| `⊢ P (if A then if B then a else b else c)` | `h1 : A, h2 : B ⊢ P a`, `h1 : A, h2 : ¬B ⊢ P b`, `h1 : ¬A ⊢ P c` |

With two `if`s side by side and `split_ifs with h1 h2 h2` (here `(a b c d : ℕ) (P : ℕ → ℕ → Prop)`):

| Before | After |
|---|---|
| `⊢ P (if A then a else b) (if B then c else d)` | `h1 : A, h2 : B ⊢ P a c`, `h1 : A, h2 : ¬B ⊢ P a d`, `h1 : ¬A, h2 : B ⊢ P b c`, `h1 : ¬A, h2 : ¬B ⊢ P b d` |

**R9 · `simp only [D, lemmas]`** changes the **goal**: it unfolds the definition `D`, evaluates the fields of a
literal state (`{ floor := a, log := l }.floor` becomes `a`), and rewrites with the lemmas, here those of R5.
Placeholders: `(top k : ℕ) (e : Lift)`.

| Before | After |
|---|---|
| `⊢ LiftOk top { floor := e.floor + 1, log := e.log ++ [k] }` | `⊢ e.floor + 1 ≤ top ∧ e.log.length + 1 ≤ e.floor + 1` |

**R10 · `exact ⟨h, by omega, by omega⟩`** **closes** an `∧`, one part after the other. `omega` proves linear
arithmetic over `ℕ` from the hypotheses that are `=`, `≤`, `<` or `¬` of these; it takes `l.length` for an
unknown number. Placeholders: `{β : Type} (A : Prop) (l : List β) (i : ℕ)`.

| Before | After |
|---|---|
| `h : A, h1 : i ≤ l.length, h2 : l.length ≤ i + 1, h3 : ¬l.length = i ⊢ A ∧ i + 1 ≤ l.length ∧ l.length ≤ i + 1 + 1` | no goals |

### Worked combination

**W1: a round of the lift.** The lift goes up one floor if it is below the top, and logs the floor it leaves. After
R1 and `split_ifs with hlt`, the first goal is about a literal state. R9 opens it, and `omega` proves both parts:

```lean-goal
⊢ LiftOk top { floor := e.floor + 1, log := e.log ++ [e.floor] }
⊢ e.floor + 1 ≤ top ∧ e.log.length + 1 ≤ e.floor + 1
```

---

## Part 2 · `window`

Statement: if something is left to send after `t` rounds, then `K + 1` rounds later `i` is larger.

**R11 · `obtain ⟨u, h1, h2, h3⟩ := h t`** changes the **context**: it applies a `∀ t, ∃ u, …` fact to one `t`, and
names the `u` and everything known about it. It also works when `h` is stated with a definition that unfolds to
such a fact. Placeholders: `(K t : ℕ) (rain : ℕ → Bool) (G : Prop)`.

| Before | After |
|---|---|
| `h : Wet K rain ⊢ G` | `u : ℕ, htu : t ≤ u, huK : u ≤ t + K, hr : rain u = true ⊢ G` |

**R12 · `have h : f a ≤ f b := mono (by omega)`** changes the **context**. Here `mono` is a proved fact
`∀ {a b : ℕ}, a ≤ b → f a ≤ f b`. The type you write tells Lean which `a` and `b` you mean, and `omega` proves
`a ≤ b`. In the exercise `mono` is the given `i_mono`, and in the
guide it is `level_mono`. Placeholders: `(f : ℕ → ℕ) (t u K : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `huK : u ≤ t + K ⊢ G` | `h : f (u + 1) ≤ f (t + (K + 1)) ⊢ G` |

**R13 · `by_cases h : A`** changes the **goal list**: the same goal twice, once with `h : A` and once with
`h : ¬A`. Placeholders: `(A G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : A ⊢ G`, `h : ¬A ⊢ G` |

**R14 · `simp [f, h]`** **closes** a goal by running the definition `f`, when the hypothesis `h` decides the
conditions on the way. Give it every definition and every fact that the round needs. For a `match` on
`l[n]?`, that fact is `h : n < l.length`. Placeholders: `(rain : ℕ → Bool) (t : ℕ)`; `(l : List ℕ) (n a : ℕ)`.

| Before | After |
|---|---|
| `hr : rain t = true ⊢ level rain (t + 1) = level rain t + 1` | no goals, by `simp [level, day, hr]` |

**W2: `K + 1` days bring a litre.** R11 gives a rainy day `u`. R12 covers the days before and after it, and R14
covers the day itself. `omega` puts the three together:

| Before `omega` |
|---|
| `h1 : level rain t ≤ level rain u, h2 : level rain (u + 1) ≤ level rain (t + (K + 1)), h3 : level rain (u + 1) = level rain u + 1 ⊢ level rain t + 1 ≤ level rain (t + (K + 1))` |

The barrel can always take more water. The exercise's sender stops at the end of the input, and that is why it
needs the case split R13.

---

## Part 3 · `delivers`

Statement: after `n * (K + 1)` rounds, `out` contains the first `n` elements of `input`, and it is a prefix of
`input`.

**R15 · `rw [Nat.add_one_mul]`** changes the **goal**. The lemma is `(n + 1) * k = n * k + k`: `n + 1` windows are
`n` windows and one more. Placeholders: `(n k : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P ((n + 1) * k)` | `⊢ P (n * k + k)` |

**W3: `n` windows bring `n` litres.** In the `succ` case, R15 makes the goal fit the statement of W2, taken at
`n * (K + 1)`. `omega` then takes `level rain (n * (K + 1))` for an unknown number:

| After R15 | After `have h := level_window hw (n * (K + 1))` |
|---|---|
| `ih : n ≤ level rain (n * (K + 1)) ⊢ n + 1 ≤ level rain (n * (K + 1) + (K + 1))` | `h : level rain (n * (K + 1)) + 1 ≤ level rain (n * (K + 1) + (K + 1)) ⊢ n + 1 ≤ level rain (n * (K + 1) + (K + 1))` |

**R16 · `refine List.prefix_of_prefix_length_le h1 h2 ?_`** changes the **goal**. Of two prefixes of the same
list, the shorter one is a prefix of the longer one, so only the lengths are left to compare. For
`List.take n l`, the fact `h1` is `List.take_prefix n l : List.take n l <+: l`. Placeholders:
`{β : Type} (l₁ l₂ l : List β)`.

| Before | After |
|---|---|
| `h1 : l₁ <+: l, h2 : l₂ <+: l ⊢ l₁ <+: l₂` | `⊢ l₁.length ≤ l₂.length` |

**R17 · `rw [List.length_take]`** changes the **goal**: the length of `List.take n l` is the smaller of `n` and
`l.length`. `omega` understands `min`. Placeholders: `{β : Type} (l : List β) (n k : ℕ)`.

| Before | After |
|---|---|
| `⊢ (List.take n l).length ≤ k` | `⊢ min n l.length ≤ k` |

---

## Traps

- A spec theorem ends in `:=`, and the hole is the `sorry` after `-- END SPEC`. Replace it with `by` and
  indented tactics. Without `by`, Lean says "Unknown identifier `obtain`".
- `rw [hm]` with `hm : input[s.i]? = some m` fails with "Did not find an occurrence of the pattern" while the
  goal says `input[s.out.length]?`. Rewrite with `hlen : s.out.length = s.i` first. Afterwards, `← hlen` turns
  `s.i` back into `s.out.length`, so that `← hp` finds `List.take s.out.length input`.
- With `hp : s.out = List.take s.out.length input`, finish with `rw [← hp]`. `rw [hp]` replaces every `s.out` in
  the goal, also the one inside `s.out.length`, and the `rfl` after it fails.
- `omega` takes `(s.out ++ [m]).length` for an unknown number that has nothing to do with `s.out.length`, and it
  does not evaluate `{ i := s.i + 1, … }.i`. If such a term appears in its error message after "where", you
  skipped R9 or one of its lemmas.
- `split_ifs with hd ha hlen` names the third condition only where it is met first. In the later branch,
  Lean says "Unknown identifier `hlen`". Give the name twice (R8).
- `split` fails with "Could not split an `if` or `match` expression in the goal" while the goal still says
  `round input dOK aOK t s`. Open `round` first (R2).
- `have h := i_mono (…)` without a type fails with "don't know how to synthesize implicit argument": nothing says
  which `input`, `dOK` and `aOK` you mean. Write the type of `h` (R12).
- If `simp [run, round, …]` leaves a `match input[…]? with …`, it does not know that an element is left to send.
  Add `hlen : (run input dOK aOK u).i < input.length` to its list (R14).
- `omega` takes `(run input dOK aOK ((n + 1) * (K + 1))).i` and `(run input dOK aOK (n * (K + 1) + (K + 1))).i`
  for two different unknown numbers. Do R15 before you introduce facts about the window.
- `n ≤ (run input dOK aOK (n * (K + 1))).i` is false once `n > input.length`, because the sender stops at the
  end. Prove it for `min n input.length`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| name the parts of an `∧` | `obtain ⟨h1, h2, h3⟩ := h` | R1 |
| open one round | `unfold round` | R2 |
| `match` in the goal | `split`, then `rename_i m hm` | R3 |
| `<+:` as an equation | `rw [List.prefix_iff_eq_take] at hp`, with ⊢ added for the goal | R4 |
| length after appending | `rw [List.length_append, List.length_singleton]` | R5 |
| `take (n + 1)` | `rw [List.take_add_one]` | R6 |
| `(some a).toList` against `[a]` | `rfl` | R7 |
| `if`s in the goal | `split_ifs with h1 h2 h2` | R8 |
| unfold and evaluate fields | `simp only [Inv, List.length_append, List.length_singleton]` | R9 |
| close an `∧` with arithmetic | `exact ⟨h, by omega, by omega⟩` | R10 |
| a good round | `obtain ⟨u, htu, huK, hd, ha⟩ := hf t` | R11 |
| `i` at two times | `have h : (run … a).i ≤ (run … b).i := i_mono (by omega)` | R12 |
| two cases | `by_cases h : A` | R13 |
| run one round | `simp [run, round, facts]` | R14 |
| `(n + 1) * k` | `rw [Nat.add_one_mul]` | R15 |
| `<+:` between two prefixes of one list | `refine List.prefix_of_prefix_length_le h1 h2 ?_` | R16 |
| length of `take` | `rw [List.length_take]`, then `omega` | R17 |
| see the state | infoview | |
