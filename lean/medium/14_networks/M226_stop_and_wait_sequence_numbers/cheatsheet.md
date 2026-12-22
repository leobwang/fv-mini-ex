# M226 · Stop-and-wait with sequence numbers survives any channel: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `structure`, `inductive`, `List`, `have`, `simp`.
**New here:** a protocol as an inductive step relation, a channel as the history of everything sent,
reachability as `Relation.ReflTransGen`, an inductive invariant, and list prefixes `<+:`.
`grind` and `try?` are banned here: given the right lemmas, `grind` proves all of Part 2 in one call, and the
case analysis it skips is the exercise.

*Stop-and-wait* is the simplest reliable transfer protocol. The sender repeats one numbered packet until
it gets an *ack* (acknowledgement) carrying the same number, and then moves on to the next element. The
receiver appends a packet only if its number is the next position it needs, and acks every packet it gets.

The channel is a *history channel*: `dsent` and `asent` only grow, and a receive picks any element of
them. So a packet can arrive twice, late, out of order or never. The numbers in this problem are natural
numbers that never repeat, and that is why the protocol is safe on such a channel. With numbers that wrap
around (one bit, as in the alternating-bit protocol), a late packet can be mistaken for a new one.

A property is *inductive* when every step keeps it. `Safe` holds in every reachable state, but it is not
inductive: it says nothing about what is in the channel. `Inv` adds two facts:

- a data packet `(j, m)` in the channel has `j ≤ i`, and `m` really is element `j` of `input`;
- an ack `j` in the channel belongs to an element that was delivered, so `j < out.length`.

## How to read an entry

Each entry is one tactic, one lemma or one proof term. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` and `{β : Type}` are any types.
- Entries that need a concrete step relation use the guide's toy, a lift in a building with top floor `top`.
  Its state is `Lift`, with fields `floor : ℕ` and `log : List ℕ`. `Move top e e'` has two actions: `stop`
  (below the top, log the current floor) and `climb k` (read any `k` in the log, and go up one floor if `k`
  is the current floor). `Below top e` is `e.floor ≤ top`. `LiftInv top e` adds that every logged floor is
  `< top`. In the exercise, `send` works like `stop`, and `ack` works like `climb`.
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `s.i`, `s.out`, `s.dsent`, `s.asent` | the fields of the state `s` |
| `⟨0, [], [(0, 7)], []⟩` | the state with `i = 0`, `out = []`, `dsent = [(0, 7)]`, `asent = []` |
| `{ s with i := s.i + 1 }` | the state `s` with one field replaced. Lean prints it with every field written out |
| `{ i := …, … }.dsent` | a field of such a literal. `simp only [Inv, Safe]` evaluates it (R6) |
| `l₁ <+: l₂` | `l₁` is a prefix of `l₂`: `l₂` is `l₁` followed by some list |
| `l[n]?` | `some a` if `a` is the element of `l` at position `n` (from 0), and `none` past the end |
| `(some a).toList` | the list `[a]`; `none.toList` is `[]` |
| `List.take n l` | the first `n` elements of `l` |
| `p.1`, `p.2` | the two halves of a pair: for a packet, its sequence number and its element |
| `∀ p ∈ l, …` | for every element `p` of the list `l` |
| `∀ j_1 ∈ j :: s.asent, …` | the same; Lean renamed the bound variable because `j` was taken |
| `Relation.ReflTransGen S a b` | `b` is reached from `a` by zero or more `S`-steps |
| `b✝`, `c✝` | names Lean made up: after R19, the states before and after the last step |

---

## Part 1 · `safe_not_inductive`

Statement: there are two states `s` and `t` and one step from `s` to `t`, for the input `[1, 2]`, such that
`Safe` holds in `s` and fails in `t`. Here `s` need not be reachable.

**R1 · `refine ⟨a, _, ?_, hs, ?_⟩`** changes the **goal list**: it gives the witnesses of `∃ x y, …` and the
parts you can prove at once, and leaves one goal per `?_`. The `_` is a witness that Lean reads off the type
of `hs : S a b`. Placeholders: `{α : Type} (Q R : α → Prop) (S : α → α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `⊢ ∃ x y, Q x ∧ S x y ∧ R y` | `⊢ Q a`, `⊢ R b` |

**R2 · `Move.climb k ?_`** changes the **goal**: a constructor of the step relation is a proof of that step.
What remains is the action's guard (the condition that allows it). The parameters `top` and `e` are
implicit, so you write only the constructor's own arguments. In the exercise that is `Step.recv j m ?_`, with
the guard `(j, m) ∈ s.dsent`. Placeholders: `(top k : ℕ) (e : Lift)`.

| Before | After |
|---|---|
| `⊢ Move top e { floor := if k = e.floor then e.floor + 1 else e.floor, log := e.log }` | `⊢ k ∈ e.log` |

**R3 · `simp [D]`** **closes** a goal about a literal state. It unfolds the definition `D`, evaluates the
fields and any `if`, and computes. It also proves `¬` goals, and membership in a literal list (plain `simp`).

| Before | After |
|---|---|
| `⊢ Below 5 { floor := 3, log := [1, 2] }` | no goals |

**W1: the same three moves on the lift.** `Below` is not inductive either. After R1 with R2 inside, the first
two goals are

```lean-goal
⊢ Below 3 { floor := 3, log := [3] }
⊢ 3 ∈ { floor := 3, log := [3] }.log
```

and the third is `¬Below 3 …` for the state after `climb`.

---

## Part 2 · `inv_step`

Statement: if `Inv` holds in `s` and one step leads from `s` to `t`, then `Inv` holds in `t`. This is the main
part.

### Taking a step apart

**R4 · `obtain ⟨ha, hb⟩ := h`** changes the **context**: it splits a hypothesis `A ∧ B`. It also works when `h`
is stated with a definition that unfolds to an `∧`. For `A ∧ B ∧ C ∧ D` write four names: `Inv` has four parts,
because its third part `Safe` is itself an `∧`. Placeholders: `(top : ℕ) (e : Lift) (P : Prop)`.

| Before | After |
|---|---|
| `h : LiftInv top e ⊢ P` | `hl : ∀ k ∈ e.log, k < top, hb : Below top e ⊢ P` |

**R5 · `cases hst`** changes the **goal list**: one goal per action that can make the step, with the new state
replaced by that action's result. Write `cases hst with`, then `| stop h => …` and `| climb k h => …`, to name
the action's arguments and its guard `h`. Placeholders: `(top : ℕ) (e e' : Lift) (Q : Lift → Prop)`.

| Before | After |
|---|---|
| `hst : Move top e e' ⊢ Q e'` | `⊢ Q { floor := e.floor, log := e.floor :: e.log }`, `⊢ Q { floor := if k✝ = e.floor then e.floor + 1 else e.floor, log := e.log }` |

**R6 · `simp only [D₁, D₂]`** changes the **goal**: it unfolds the definitions and evaluates the fields of the
literal, so that `{ floor := a, log := l }.floor` becomes `a`. Placeholders: `(top k : ℕ) (e : Lift)`.

| Before | After |
|---|---|
| `⊢ LiftInv top { floor := e.floor, log := k :: e.log }` | `⊢ (∀ k_1 ∈ k :: e.log, k_1 < top) ∧ e.floor ≤ top` |

### Facts about every element of a list

**R7 · `intro x hx`** changes the **goal and the context**: take an arbitrary element of the list.
Placeholders: `{β : Type} (l : List β) (Q : β → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ x ∈ l, Q x` | `x : β, hx : x ∈ l ⊢ Q x` |

**R8 · `simp only [List.mem_cons] at hx`** changes the **context**. The lemma is
`x ∈ a :: l ↔ x = a ∨ x ∈ l`. Placeholders: `{β : Type} (a x : β) (l : List β) (G : Prop)`.

| Before | After |
|---|---|
| `hx : x ∈ a :: l ⊢ G` | `hx : x = a ∨ x ∈ l ⊢ G` |

**R9 · `rcases hx with rfl | hx`** changes the **goal list**: one goal per side of the `∨`. In the first goal
the pattern `rfl` uses up the equation `x = a`: one name replaces the other everywhere. Placeholders:
`{β : Type} (a x : β) (l : List β) (Q : β → Prop)`.

| Before | After |
|---|---|
| `hx : x = a ∨ x ∈ l ⊢ Q x` | `⊢ Q x`, `hx : x ∈ l ⊢ Q x` |

**R10 · `obtain ⟨h1, h2⟩ : T := h x hx`** changes the **context**: it applies a "for every element" fact to one
element and splits the result. `T` is the fact as you want to read it. For a pair `(a, b)`, Lean's own version
would say `(a, b).1` where `T` says `a`; the two are equal by computation. If the element is a variable `p`
and not a pair, leave out `: T`: `obtain ⟨h1, h2⟩ := h p hp`. Placeholders:
`(l : List (ℕ × ℕ)) (n a b : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h : ∀ x ∈ l, x.1 ≤ n ∧ x.2 = x.1 + 1, hx : (a, b) ∈ l ⊢ G` | `h1 : a ≤ n, h2 : b = a + 1 ⊢ G` |

**R11 · `exact ⟨h1, h2⟩`** **closes** an `∧` from a proof of each part, also when the goal still shows
projections of a pair. A part can also be a term such as `le_rfl`, the proof of `n ≤ n`, or a tactic proof
written in place: `⟨by omega, h2⟩` (R18). Placeholders: `(a b n : ℕ)`.

| Before | After |
|---|---|
| `h1 : a ≤ n, h2 : b = a + 1 ⊢ (a, b).1 ≤ n ∧ (a, b).2 = (a, b).1 + 1` | no goals |
| `h2 : b = a + 1 ⊢ (n, b).1 ≤ n ∧ b = a + 1` | no goals, by `exact ⟨le_rfl, h2⟩` |
| `h1 : a ≤ n, h2 : b = a + 1 ⊢ a ≤ n + 1 ∧ b = a + 1` | no goals, by `exact ⟨by omega, h2⟩` |

### An `if` in the new state

**R12 · `split_ifs with hj`** changes the **goal list**: one goal where the condition holds and one where it
does not. Every `if` with that condition is resolved at once. Placeholders:
`{β : Type} (j n : ℕ) (a b : β) (P Q : β → Prop)`.

| Before | After |
|---|---|
| `⊢ P (if j = n then a else b) ∧ Q (if j = n then a else b)` | `hj : j = n ⊢ P a ∧ Q a`, `hj : ¬j = n ⊢ P b ∧ Q b` |

**R13 · `subst hj`** changes the **context and the goal**: it uses up the equation `hj : j = t` and writes `t`
for the variable `j` everywhere. Placeholders: `{β : Type} (l : List β) (j : ℕ) (Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : Q j, hj : j = l.length ⊢ Q l.length` | `h : Q l.length ⊢ Q l.length` |

### Prefixes

**R14 · `rw [List.prefix_iff_eq_take] at hp ⊢`** changes the **goal and the context**. The lemma is
`l₁ <+: l₂ ↔ l₁ = List.take l₁.length l₂`: a prefix is what you get by taking its own length. `at hp ⊢`
rewrites both `hp` and the goal. Placeholders: `{β : Type} (l₁ l₂ l : List β)`.

| Before | After |
|---|---|
| `hp : l₁ <+: l ⊢ l₂ <+: l` | `hp : l₁ = List.take l₁.length l ⊢ l₂ = List.take l₂.length l` |

**R15 · `rw [List.length_append]`, then `rw [List.length_singleton]`** changes the **goal**: the length of a
list with one element appended. Placeholders: `{β : Type} (l : List β) (a : β)`.

| Before | After `List.length_append` | After `List.length_singleton` |
|---|---|---|
| `⊢ P (l ++ [a]).length` | `⊢ P (l.length + [a].length)` | `⊢ P (l.length + 1)` |

**R16 · `rw [List.take_add_one]`** changes the **goal**. The lemma is
`List.take (n + 1) l = List.take n l ++ l[n]?.toList`: taking one more element appends the element at position
`n`, if there is one. Placeholders: `{β : Type} (l : List β) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.take (n + 1) l)` | `⊢ P (List.take n l ++ l[n]?.toList)` |

Then `rw` with `hm : l[n]? = some a` turns `l[n]?.toList` into `(some a).toList`.

**R17 · `rfl`** **closes** an equation whose two sides compute to the same value. Placeholders:
`{β : Type} (l : List β) (a : β)`.

| Before | After |
|---|---|
| `⊢ l ++ [a] = l ++ (some a).toList` | no goals |

### Numbers

**R18 · `omega`** **closes** linear arithmetic over `ℕ` and `ℤ` from the hypotheses that are `=`, `≤`, `<` or
`¬` of these. It treats `l.length` as an unknown number. Placeholders: `{β : Type} (l : List β) (j i : ℕ)`.

| Before | After |
|---|---|
| `h1 : j ≤ i, h2 : i ≤ l.length, h3 : ¬j = l.length ⊢ j < l.length` | no goals |

### Worked combinations (W2–W3, on the lift)

**W2: the action that adds an entry to a list.** After R6 and `refine ⟨?_, hb⟩`, the goal is about the longer
list. R7, R8 and R9 turn it into one goal for the new entry and one for an old entry:

```lean-goal
⊢ ∀ k ∈ e.floor :: e.log, k < top
⊢ e.floor < top
⊢ k < top
```

**W3: the action with an `if`.** First `have hlt := hl k h`: the invariant, applied to the entry just read. Then
R6 and R12. In the branch `hk : k = e.floor`, the goal needs `hlt`:

| After `simp only [LiftInv, Below]` | After `split_ifs with hk` |
|---|---|
| `hlt : k < top ⊢ (∀ k ∈ e.log, k < top) ∧ (if k = e.floor then e.floor + 1 else e.floor) ≤ top` | `hlt : k < top, hk : k = e.floor ⊢ (∀ k ∈ e.log, k < top) ∧ e.floor + 1 ≤ top`, `hk : ¬k = e.floor ⊢ (∀ k ∈ e.log, k < top) ∧ e.floor ≤ top` |

---

## Part 3 · `safe`

Statement: `Safe` holds in every state reached from `init` by zero or more steps.

**R19 · `induction hr with | refl => … | tail _ hst ih => …`** changes the **goal list**: one goal for a run of
zero steps, and one for a run followed by a last step. In the second goal, `hst` is the last step and `ih` says
that the property holds just before it. The `_` skips the shorter run, which you do not need. Placeholders:
`{α : Type} (S : α → α → Prop) (Q : α → Prop) (a x : α)`. (The guide writes `induction hr` without names, so
the infoview shows `a✝` for the step and `a_ih✝` for the induction hypothesis.)

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen S a x ⊢ Q x` | `⊢ Q a`, `a✝ : S b✝ c✝, a_ih✝ : Q b✝ ⊢ Q c✝` |

**R20 · `h.2.2`** is the last part of `h : A ∧ B ∧ C`; `h.1` is the first part and `h.2.1` the second. It works
when `h` is stated with a definition that unfolds to an `∧`. Placeholders: `(A B C : Prop)`.

| Before | After `have hc := h.2.2` |
|---|---|
| `h : A ∧ B ∧ C ⊢ C` | `hc : C ⊢ C` |

**W4: from one step to every reachable state.** The goal `Below top e` is too weak for the induction. So
`have hinv : LiftInv top e := by …` proves the invariant by R19, and `hinv.2` is the claim:

| Before | After the `have` |
|---|---|
| `⊢ Below top e` | `hinv : LiftInv top e ⊢ Below top e` |

---

## Traps

- A spec theorem ends in `:=`, and the hole is the `sorry` after `-- END SPEC`. Replace it with `by` and
  indented tactics. Without `by`, Lean says "Unknown identifier `refine`".
- Do not run the induction of Part 3 on `Safe`. The induction hypothesis is then `Safe input b✝`, and
  `inv_step ih hst` fails with "Application type mismatch", because it needs `Inv`. Part 1 shows why:
  `Safe` before a step does not give `Safe` after it.
- In `recv`, get `hle : j ≤ s.i` before you treat the branch where nothing is appended. Without it, `omega`
  fails there: nothing else rules out an ack for an element that was not delivered. The same holds in `ack` for
  `hlt : j < s.out.length`.
- `omega` treats `(s.out ++ [m]).length` as an unknown number that has nothing to do with `s.out.length`.
  Rewrite with R15 first. In its error message, look for such a term in the list after "where".
- `omega` does not evaluate `{ i := s.i + 1, … }.i` either: it takes the whole term for an unknown number. If
  that appears after "where", you skipped R6. (A field that did not change, `{ i := s.i, … }.i`, is no problem.)
- `rw [hm]` with `hm : input[j]? = some m` fails with "Did not find an occurrence of the pattern" while the goal
  says `input[s.out.length]?`. Do R13 first.
- With `hp : s.out = List.take s.out.length input`, use `rw [← hp]`. `rw [hp]` replaces every `s.out` in the
  goal, also the one inside `s.out.length`.
- `rw … at hp` changes `hp` for the rest of that proof. Inside `have hpre : … := by` the change is local, and
  afterwards `hp` is again the prefix fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| witnesses, some parts now | `refine ⟨a, _, ?_, hs, ?_⟩` | R1 |
| a step as a proof | `Step.recv j m ?_` | R2 |
| a fact about a literal state | `simp [D]` | R3 |
| name the parts of an `∧` | `obtain ⟨h1, h2, h3, h4⟩ := h` | R4 |
| one goal per action | `cases hst with`, then `\| send m h => …` | R5 |
| unfold and evaluate fields | `simp only [Inv, Safe]` | R6 |
| `∀ x ∈ l, …` as a goal | `intro x hx` | R7 |
| new element or old element | `simp only [List.mem_cons] at hx`, `rcases hx with rfl \| hx` | R8, R9 |
| what the invariant says about one element | `obtain ⟨h1, h2⟩ : T := h x hx` | R10 |
| close an `∧` | `exact ⟨h1, h2⟩`, also `⟨le_rfl, h2⟩` or `⟨by omega, h2⟩` | R11 |
| `if` in the goal | `split_ifs with hj` | R12 |
| replace a variable by its value | `subst hj` | R13 |
| `<+:` as an equation | `rw [List.prefix_iff_eq_take] at hp`, with ⊢ added for the goal | R14 |
| length after appending | `rw [List.length_append, List.length_singleton]` | R15 |
| `take (n + 1)` | `rw [List.take_add_one]` | R16 |
| `(some a).toList` against `[a]` | `rfl` | R17 |
| `ℕ` inequalities | `omega` | R18 |
| induct over a run | `induction hr with`, then `\| refl => …` and `\| tail _ hst ih => …` | R19 |
| the last part of an `∧` | `h.2.2` | R20 |
| see the state | infoview | |
