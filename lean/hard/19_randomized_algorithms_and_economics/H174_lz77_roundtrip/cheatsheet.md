# H174 · LZ77 decompression inverts compression: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and the decoder from E160, whose definitions are reused
unchanged. M296 (overlapping copies) is useful preparation: it does induction on a copy length. **New here:** a
compressor whose recursion is not structural (`termination_by`) and the induction that follows it
(`fun_induction`); a fold invariant (`List.foldlRecOn`); reading from a list that was cut (`List.take`).

**The model.** `lit a` appends the symbol `a`. `copy dist len` appends `len` symbols one at a time, each read
`dist` places before the current end; it is valid when `1 ≤ dist ≤ out.length`. The compressor sees the whole
input `s`. At position `i` it tries the distances `1, …, min W i`, counts for each how many symbols match (at most
`L`), and keeps the longest match. A match of 2 or more symbols becomes a `copy`, anything else a `lit`. The
symbols that a match is compared with may themselves lie at or after `i`; this happens when the match is longer than
its distance. In `aaaaaa`, position 1 matches at distance 1 for 5 symbols: the compressor compares positions 1–5
with positions 0–4. The decoder has written only position 0 when that copy starts, so the copy reads what it has
just written.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal. `G` alone is a goal that the step does not touch.
- Placeholders are written as Lean binders: `{α β : Type}` are any types, and `[Decidable c]` says that an `if` may
  test `c`; the conditions in this problem all meet it. `A`, `B`, `Q`, `M` are any statements.
- The guide has its own objects. `act bal op` runs one operation (`put n` or `take n`) on the bank balance `bal`
  and is `none` when there is not enough money. `topUp goal bal` lists the payments (5 or 1 at a time) that bring
  the balance from `bal` to `goal`. `streak f i n` counts how many of `f i, f (i + 1), …` are `true` before the
  first `false`, at most `n`. `larger b a` is the larger of two numbers.
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `List.take i s` | the first `i` symbols of `s` (all of `s` if it is shorter); you may type `s.take i` |
| `s[i]` | the symbol at position `i`, counted from 0. Lean accepts it only with a proof of `i < s.length` in the context |
| `s[i]?` | `some s[i]`, or `none` past the end; needs no proof |
| `o.getD d` | the value inside the option `o`, or `d` if `o` is `none` |
| `l.getD i d` | the element of the list `l` at position `i`, or `d` if there is none |
| `default` | a fixed element of `α`, supplied by `[Inhabited α]`. A valid copy never uses it |
| `(bestMatch s W L i).1`, `.2` | the distance and the length in the pair |
| `List.range' m n` | the list `m, m + 1, …`, with `n` elements |
| `List.foldl f b l` | start from `b`, apply `f` to each element of `l` in turn |
| `List.foldlM f b l` | the same, but each step gives an `Option`, and the first `none` ends the run |
| `o.bind fun init => …` | go on with the value of `o`, or `none` if `o` is `none` |
| `pure x` | in `Option`, the same as `some x` |
| `Tok.copy d l :: ts` | the token `copy d l`, followed by the tokens `ts` |
| `n✝`, `a✝` | names that Lean made up; you cannot type them (R1) |

---

## Part 1 · `copyN_take`

Milestone 1. If the `l` symbols of `s` from position `i` on equal the symbols `d` places before them, then a copy
from the output `s.take i` gives `s.take (i + l)`. The hypothesis `hm` is what "match" means, for each `t < l`.

### Induction with a moving position

**R1 · `induction n generalizing i with`** changes the **goal list and the context**: one goal for `0` and one for
`n + 1`, where the hypothesis `ih` holds for every `i`. Without `generalizing i` it holds only for the `i` you
started with, and the recursive call is at `i + 1`. Hypotheses that mention `i` become conditions of `ih`. The table
shows Lean's own names; `| succ n ih => …` names them. Placeholders: `(Q : ℕ → ℕ → Prop) (n i : ℕ)`.

| Before | After |
|---|---|
| `⊢ Q i n` | `⊢ Q i 0`, `a✝ : ∀ (i : ℕ), Q i n✝ ⊢ Q i (n✝ + 1)` |

**R2 · `have h := hm t (by omega)`** changes the **context**: it adds `hm` at one value `t`, and `omega` proves that
`t` is below the bound. `obtain ⟨ha, hb⟩ := …` also splits an `∧` into its two halves. Placeholders:
`(A B : ℕ → Prop) (l : ℕ)`; in the first row `hl : 2 ≤ l`.

| Before | After |
|---|---|
| `hm : ∀ t < l, A t ⊢ G` | `h : A (l - 2) ⊢ G` |
| `hm : ∀ t < l + 3, A t ∧ B t ⊢ G` | `ha : A 2, hb : B 2 ⊢ G` |

**R3 · `rw [Nat.add_zero] at ha hb`** changes the **context**: `i + 0` becomes `i` in the hypotheses you name.
Placeholders: `(i : ℕ) (A B : ℕ → Prop)`.

| Before | After |
|---|---|
| `ha : A (i + 0), hb : B (i + 0) ⊢ G` | `ha : A i, hb : B i ⊢ G` |

### Reading from a list that was cut

**R4 · `rw [List.length_take]`, then `omega`** changes the **goal**: the length of `l.take n` is the smaller of `n`
and `l.length`. `omega` understands `min` and closes the goal if the context says that `n` is not past the end.
Placeholders: `{α : Type} (l : List α) (n : ℕ)`.

| Before | After `rw` | After `omega` |
|---|---|---|
| `h : n < l.length ⊢ (List.take n l).length = n` | `⊢ min n l.length = n` | no goals |

**R5 · `rw [List.getD_eq_getElem?_getD]`** changes the **goal**: a read with a default becomes `l[i]?`, with the
default applied outside. The lemmas about `take` (R6) speak about `l[i]?`. Placeholders:
`{α : Type} (l : List α) (i : ℕ) (d : α)`.

| Before | After |
|---|---|
| `⊢ P (l.getD i d)` | `⊢ P (l[i]?.getD d)` |

**R6 · `rw [List.getElem?_take_of_lt (by omega)]`** changes the **goal**: a read before the cut is a read from the
whole list. `omega` proves that the position is before the cut. Placeholders: `{α : Type} (l : List α) (i n : ℕ)`.

| Before | After |
|---|---|
| `hi : i + 2 ≤ n ⊢ P (List.take n l)[i]?` | `⊢ P l[i]?` |

**R7 · `rw [List.getElem?_eq_getElem hi]`, then `rw [Option.getD_some]`** changes the **goal**: a read inside the
list succeeds, so the default disappears. Placeholders: `{α : Type} (l : List α) (i : ℕ) (d : α)`.

| Before | After `List.getElem?_eq_getElem` | After `Option.getD_some` |
|---|---|---|
| `hi : i < l.length ⊢ P (l[i]?.getD d)` | `⊢ P ((some l[i]).getD d)` | `⊢ P l[i]` |

**R9 · `rw [List.take_append_getElem]`** changes the **goal**: the first `n` elements and the next one are the first
`n + 1` elements. Placeholders: `{α : Type} (l : List α) (n : ℕ)`.

| Before | After |
|---|---|
| `hn : n < l.length ⊢ P (List.take n l ++ [l[n]])` | `⊢ P (List.take (n + 1) l)` |

### Running a round and using the hypothesis

**R8 · `rw [d]`** for a definition `d` changes the **goal**: `d` applied to its arguments becomes its body. For a
definition by cases, the case that matches the argument is used; for a recursive one this runs one round.
`rw [d] at ht` does it in the hypothesis `ht`. Placeholders: `(b n : ℕ)`; `(f : ℕ → Bool) (i n t : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (act b (Op.put n))` | `⊢ P (some (b + n))` |
| `ht : t < streak f i (n + 1) ⊢ G` | `ht : t < if f i = true then streak f (i + 1) n + 1 else 0 ⊢ G` |

**R10 · `rw [ih (i + 1) (by omega) h']`** changes the **goal**: it uses an equation that has conditions. Write the
value of each variable and a proof of each condition, in the order in which `ih` asks for them. Placeholders:
`{β : Type} (F K : ℕ → β) (A : ℕ → Prop) (d i : ℕ)`.

| Before | After |
|---|---|
| `ih : ∀ (i : ℕ), d ≤ i → A i → F i = K i, h' : A (i + 1) ⊢ P (F (i + 1))` | `⊢ P (K (i + 1))` |

**R11 · `have e : m = n := by omega`, then `rw [e]`** changes the **goal**: a number is replaced by an equal one.
With `rw [e] at h` it changes the hypothesis `h`. If the two sides of the goal become the same, `rw` closes it.
Placeholders: `(m n : ℕ) (A : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (m + n + 1)` | `⊢ P (n + (m + 1))` |
| `h : A (m + n + 1) ⊢ G` | `h : A (n + (m + 1)) ⊢ G` |

### Worked combination (W1, not the exercise's object)

**W1.** A read just before the cut: `(l.take (n + 1)).getD n 0 = l[n]`, given `hn : n + 1 < l.length`. After R5,
after R6, and after the first half of R7; the second half closes it:

```lean-goal
⊢ (List.take (n + 1) l)[n]?.getD 0 = l[n]
⊢ l[n]?.getD 0 = l[n]
⊢ (some l[n]).getD 0 = l[n]
```

---

## Part 2 · `matchLen_sound`

Milestone 2. Every symbol that `matchLen` counts lies inside `s` and equals the symbol `d` places before it. This is
exactly the hypothesis `hm` of milestone 1. The proof is again an induction with a moving position (R1), and the
information sits in the hypothesis `ht : t < matchLen s d i L`: unfold it there (R8 with `at ht`).

**R12 · `split_ifs at ht with hc`** changes the **goal list and the context**: one goal per branch of the `if`
inside `ht`, with the condition `hc`, or its negation, as a new hypothesis. Placeholders:
`(c : Prop) [Decidable c] (t m : ℕ)`.

| Before | After |
|---|---|
| `ht : t < if c then m + 1 else 0 ⊢ G` | `hc : c, ht : t < m + 1 ⊢ G`, `hc : ¬c, ht : t < 0 ⊢ G` |

`ht : t < 0` is impossible, and `omega` closes any goal from it.

**R13 · `cases t with`** changes the **goal list**: one goal for `t = 0` and one for `t + 1`. The table shows Lean's
own name; `| succ t => …` names it. Placeholders: `(Q : ℕ → Prop) (t : ℕ)`.

| Before | After |
|---|---|
| `⊢ Q t` | `⊢ Q 0`, `⊢ Q (n✝ + 1)` |

### Worked combination (W2, not the exercise's object)

**W2.** `∀ t < streak f i n, t < n`: R1, then in the successor case `intro t ht`, R8 at `ht`, R12, R13, and R2 with
`ih (i + 1) t`. Step through it in the infoview. The numbers there are closed by `omega`.

---

## Part 3 · `bestMatch_valid`

Milestone 3. The pair that `bestMatch` returns either has length 0, or its distance is between 1 and `i` and its
length is what `matchLen` counts at that distance. It is not claimed that the match is the longest: the round trip
does not need that. `bestMatch` is a fold of `longer` over a list of distances, so the claim is a fold invariant.

**R14 · `apply List.foldlRecOn (motive := M)`** changes the **goal list**: to prove `M` of the result of a fold,
prove `M` of the start value, and prove that one step keeps `M`. The motive `M` is a function from the fold's value to
a statement, written `fun b => …`. Give it explicitly. Then `intro b hb d hd` names the value, its property, the
element, and the fact that the element is in the list. Placeholders:
`{α β : Type} (f : β → α → β) (b : β) (l : List α) (M : β → Prop)`.

| Before | After |
|---|---|
| `⊢ M (List.foldl f b l)` | `⊢ M b`, `⊢ ∀ (b : β), M b → ∀ a ∈ l, M (f b a)` |

**R15 · `rw [List.mem_range'_1] at hd`** changes the **context**: being in the list `m, m + 1, …` with `n` elements
means two bounds. `omega` can use them. Placeholders: `(d m n : ℕ)`.

| Before | After |
|---|---|
| `hd : d ∈ List.range' m n ⊢ G` | `hd : m ≤ d ∧ d < m + n ⊢ G` |

**R16 · `split_ifs with h`** changes the **goal list**: one goal per branch of the `if` in the goal. If the same `if`
occurs several times, all of them are resolved together. Placeholders:
`{β : Type} (c : Prop) [Decidable c] (x y : β) (P Q : β → Prop)`.

| Before | After |
|---|---|
| `⊢ P (if c then x else y) ∧ Q (if c then x else y)` | `h : c ⊢ P x ∧ Q x`, `h : ¬c ⊢ P y ∧ Q y` |

**R17 · `exact Or.inl h`, `exact Or.inr h`** **close** `A ∨ B` from a proof of the left or the right side. For an `∧`
on that side, write `Or.inr ⟨…, …⟩`. Projections of a literal pair compute, so `rfl` and `omega` see through
`(a, c).1`. Placeholders: `(A B : Prop) (a c : ℕ)`.

| Before | After |
|---|---|
| `⊢ (0, c).1 = 0 ∨ B` | no goals, by `Or.inl rfl` |
| `ha : 1 ≤ a ⊢ A ∨ 1 ≤ (a, c).1 ∧ (a, c).2 = c` | no goals, by `Or.inr ⟨by omega, rfl⟩` |

### Worked combination (W3, not the exercise's object)

**W3.** The largest number that a fold of `larger` finds in `l` is 0 (the start value) or an element of `l`. The
motive is `fun b : ℕ => b = 0 ∨ b ∈ l`. The goal, and the first goal after R14, which `Or.inl rfl` closes:

```lean-goal
⊢ List.foldl larger 0 l = 0 ∨ List.foldl larger 0 l ∈ l
⊢ 0 = 0 ∨ 0 ∈ l
```

---

## Part 4 · `compressFrom_correct`

Milestone 4. If the decoder has already written `s.take i`, then the tokens from position `i` on complete the output
to `s`. This is the invariant of the whole round trip. The first milestones say that one `copy` keeps it.

**R18 · `fun_induction f x with`** changes the **goal list and the context**: one goal per branch of the function
`f`, in the order of its definition, with `f x` replaced by that branch, the conditions of the branch as hypotheses,
and `ih` for the recursive call. Use it when the recursion does not follow `0` and `n + 1`: `compressFrom` jumps from
`i` to `i + l`. Hypotheses that mention `x` become conditions of `ih`. The table shows Lean's own names;
`| case1 b h h2 ih => …` names them. Placeholders: `(goal bal : ℕ) (Q : ℕ → List Op → Prop)`.

| Before | After |
|---|---|
| `⊢ Q bal (topUp goal bal)` | `⊢ Q x✝ (Op.put 5 :: topUp goal (x✝ + 5))`, `⊢ Q x✝ (Op.put 1 :: topUp goal (x✝ + 1))`, `⊢ Q x✝ []` |

**R19 · `rcases ho with h0 | ⟨h1, h2⟩`** changes the **goal list and the context**: one goal per side of an `∨`.
`⟨h1, h2⟩` splits an `∧` at the same time; three facts need `⟨h1, h2, h3⟩`. `ho` may be a whole term, such as a
milestone with its arguments. Placeholders: `(A B C : Prop)`.

| Before | After |
|---|---|
| `ho : A ∨ B ∧ C ⊢ G` | `h0 : A ⊢ G`, `h1 : B, h2 : C ⊢ G` |

**R20 · `rw [← hl] at hm`** changes the **context**: the right side of `hl` becomes its left side inside `hm`.
Placeholders: `(a b : ℕ) (A : ℕ → Prop)`.

| Before | After |
|---|---|
| `hl : a = b, hm : ∀ t < b, A t ⊢ G` | `hm : ∀ t < a, A t ⊢ G` |

**R21 · `rw [List.foldlM_cons, Option.bind_eq_bind]`** changes the **goal**: the first element leaves the list.
Placeholders: `{α β : Type} (f : β → α → Option β) (b : β) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldlM f b (a :: l))` | `⊢ P ((f b a).bind fun init => List.foldlM f init l)` |

**R22 · `rw [if_pos ⟨h1, h2⟩]`** changes the **goal**: an `if` becomes its first branch, given a proof of its
condition. Placeholders: `{β : Type} (A B : Prop) (h1 : A) (h2 : B) (x y : β)`.

| Before | After |
|---|---|
| `⊢ P (if A ∧ B then x else y)` | `⊢ P x` |

**R23 · `rw [Option.bind_some]`** changes the **goal**: a step that succeeded passes its value on. Placeholders:
`{α β : Type} (a : α) (g : α → Option β)`.

| Before | After |
|---|---|
| `⊢ P ((some a).bind g)` | `⊢ P (g a)` |

**R24 · `rw [List.foldlM_nil]`** changes the **goal**: with no elements left, the result is the current value.
Placeholders: `{α β : Type} (f : β → α → Option β) (b : β)`.

| Before | After |
|---|---|
| `⊢ P (List.foldlM f b [])` | `⊢ P (pure b)` |

**R25 · `rw [List.take_of_length_le (by omega)]`** changes the **goal**: a `take` that cuts nothing off is the whole
list. `omega` proves `l.length ≤ n`. Placeholders: `{α : Type} (l : List α) (n : ℕ)`.

| Before | After |
|---|---|
| `hn : ¬n < l.length ⊢ P (List.take n l)` | `⊢ P l` |

### Worked combination (W4, not the exercise's object)

**W4.** Running the payments of `topUp goal bal` from the balance `bal` ends at `goal`, if `bal ≤ goal`. The claim is
about every start `bal`, not about 0, so that `ih` fits the balance after one payment. The branch that pays 5: at the
start, after R21, after R8, and after R23. Then `exact ih h2` closes it.

```lean-goal
⊢ List.foldlM act b (Op.put 5 :: topUp goal (b + 5)) = some goal
⊢ ((act b (Op.put 5)).bind fun init => List.foldlM act init (topUp goal (b + 5))) = some goal
⊢ ((some (b + 5)).bind fun init => List.foldlM act init (topUp goal (b + 5))) = some goal
⊢ List.foldlM act (b + 5) (topUp goal (b + 5)) = some goal
```

---

## Part 5 · `roundtrip`

Statement: `decode (compress W L s) = some s`. The theorem ends in `:=`, so a tactic proof starts with `by`: replace
`sorry` with `by`, and write the tactics indented below it. The goal is milestone 4 at the start position.
Unfolding `decode` and `compress` (R8) makes that visible, but it is optional: `exact` unfolds them itself. The start
output is written `[]` in the goal and `s.take 0` in the milestone; these compute to the same list, so `exact` accepts
the milestone, although `rw` would not find it.

---

## Traps

- Induction on the theorem itself fails: the decoder starts from `[]` only once. With `fun_induction` directly on
  `compressFrom s W L 0`, you get `ih : List.foldlM step [] (…) = some s` for a later position, which is false in
  general. State the claim for every position first (milestone 4).
- `simp [compressFrom]` says *maximum recursion depth has been reached*: it unfolds the recursive call again and
  again. Use `fun_induction` (R18), or `rw [compressFrom]` for one round.
- Without `generalizing i`, the last step of milestone 1 says *Function expected at `ih`*: this `ih` has no position
  to choose (R1).
- `s[i]` in a `have` says *failed to prove index is valid* when `i < s.length` is not in the context. In milestone 1
  that fact is not a hypothesis; it is the first half of `hm 0` (R2). `s.take i` has length `i` for the same reason
  only.
- After `hm 0`, the facts say `i + 0`. Then `rw [← he]` says *Did not find an occurrence of the pattern*
  `s[i + 0 - d]?`. Clean up first (R3).
- `split_ifs with hc` says *no if-then-else conditions to split* when the `if` is in a hypothesis: add `at ht` (R12).
- `apply List.foldlRecOn` without a motive says *could not unify the conclusion*: the goal mentions the fold several
  times, through `.1` and `.2`, and Lean does not guess the common pattern (R14).
- In a motive, write the type of the pair, `fun b : ℕ × ℕ => …`. With `fun b => …`, Lean does not know what `b.1`
  and `b.2` are, and `apply` fails with the same message.
- The condition of a `copy` is about `(List.take i s).length`. With a proof of `… ≤ i`, `if_pos` says *Application
  type mismatch*: rewrite the length first (R4, `rw [hlen]`), after `step` is unfolded, not before.
- `ih` in the `copy` case needs `i + (bestMatch s W L i).2 ≤ s.length`, and `omega` cannot find it alone. The last
  symbol of the match is inside `s`: read `hm` at the length minus 1. This is a natural-number subtraction, and the
  length is at least 2, so it is safe.
- None of `simp`, `aesop`, `grind` and `exact?` proves the round trip: none of them invents the statement about
  `s.take i`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a length while the position moves | `induction l generalizing i with` | R1 |
| use a `∀ t < l` fact at one `t` | `have h := hm t (by omega)`, `obtain ⟨ha, hb⟩ := hm t (by omega)` | R2 |
| `i + 0` → `i` in hypotheses | `rw [Nat.add_zero] at ha hb` | R3 |
| the length of `l.take n` | `rw [List.length_take]`, `omega` | R4 |
| `l.getD i d` → `l[i]?.getD d` | `rw [List.getD_eq_getElem?_getD]` | R5 |
| read before the cut | `rw [List.getElem?_take_of_lt (by omega)]` | R6 |
| `l[i]?.getD d` → `l[i]` | `rw [List.getElem?_eq_getElem hi, Option.getD_some]` | R7 |
| unfold a definition, or run one round | `rw [d]`, `rw [d] at ht` | R8 |
| `l.take n ++ [l[n]]` → `l.take (n + 1)` | `rw [List.take_append_getElem]` | R9 |
| an equation with conditions | `rw [ih (i + 1) (by omega) h']` | R10 |
| equal numbers, written differently | `have e : m = n := by omega`, `rw [e]` | R11 |
| an `if` in a hypothesis | `split_ifs at ht with hc` | R12 |
| `t = 0` or `t + 1` | `cases t with` | R13 |
| an invariant of `List.foldl` | `apply List.foldlRecOn (motive := fun b => …)` | R14 |
| `d ∈ List.range' m n` → bounds | `rw [List.mem_range'_1] at hd` | R15 |
| an `if` in the goal | `split_ifs with h` | R16 |
| prove one side of `∨` | `exact Or.inl h`, `exact Or.inr ⟨…, …⟩` | R17 |
| induction along a function's recursion | `fun_induction f x with` | R18 |
| use an `∨` with an `∧` inside | `rcases ho with h0 \| ⟨h1, h2⟩` | R19 |
| right side → left side in a hypothesis | `rw [← hl] at hm` | R20 |
| take the first token off a `foldlM` | `rw [List.foldlM_cons, Option.bind_eq_bind]` | R21 |
| take the valid branch of an `if` | `rw [if_pos ⟨h1, h2⟩]` | R22 |
| go on after a step that gave `some a` | `rw [Option.bind_some]` | R23 |
| no tokens left | `rw [List.foldlM_nil]` | R24 |
| `l.take n` → `l` at the end | `rw [List.take_of_length_le (by omega)]` | R25 |
| see the state | infoview | |
