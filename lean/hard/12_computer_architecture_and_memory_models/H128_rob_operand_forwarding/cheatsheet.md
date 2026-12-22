# H128 · Out-of-order completion with in-order commit is correct: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `{ s with … }`, `inductive` and
`induction … with`. M209 proves a smaller fact about a reorder buffer without values, by the same induction over
a run. **New here:** an invariant that you find yourself, results compared with an in-order reference (a
*refinement*), and the lemmas about positions in a list, `xs[j]?`.

**The model.** The *reorder buffer* (ROB) holds the instructions that were issued and are not final yet, oldest
first. An entry is `⟨ins, val⟩`: the instruction, and its result or `none`. A state is `⟨rf, rob, next⟩`: the
committed registers, the ROB, and the index in the program of the next instruction to issue.

| Step | Guard | What it changes |
|---|---|---|
| `issue i` | `prog[s.next]? = some i` | puts `⟨i, none⟩` at the back of `rob`, adds 1 to `next` |
| `complete k e a b` | entry `k` is `e`; its operands are ready, with values `a` and `b` | sets the result of entry `k` to `f a b` |
| `commit e v rest` | `rob = e :: rest` and `e` has the result `v` | writes `v` to register `e.ins.dst`, removes `e` |

For example, let the program be `r1 := f r0 r0`, `r2 := f r1 r1`, `r1 := f r3 r3`, all three issued. Instruction 2
can complete first, since `r3` has no writer in the buffer. Instruction 1 has to wait for instruction 0, the
youngest *older* writer of `r1`. It never sees the result of instruction 2, which is younger.

`complete` has no guard `e.val = none`: an entry that already has a result may be completed again. This does no
harm, because the new value is the same as the old one, and the proof of the `complete` case does not need to
know whether there was a result before.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`.
- "closes" means the tactic leaves no goal.
- A lemma shown on the goal also works on a hypothesis: `rw [lemma] at h`.
- Entries that need a machine use the guide's toy, a service desk: `Desk` has `called` (people called so far),
  `line : List Nat` (the waiting ticket numbers) and `printed` (tickets printed). A `Move` is `join` (print the
  next ticket and stand at the end of the line) or `call t more` (call the first person). `Good` is its invariant.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `xs[j]?` | the element at position `j`, counted from 0, as `some a`; `none` past the end |
| `s.rob[j]` | the element itself; Lean knows from the context that `j` is in range |
| `List.take k xs` | the first `k` elements of `xs` |
| `List.foldl f b xs` | start from `b` and apply `f` with each element in turn: `f (f b x₀) x₁ …` |
| `o.toList` | `[a]` if `o = some a`, and `[]` if `o = none` |
| `xs.set k a` | `xs` with position `k` replaced by `a` |
| `Function.update m a v` | the function `m`, except that `a` is mapped to `v` |
| `s.next - s.rob.length` | the number of committed instructions. On `Nat`, `-` stops at 0 |
| `{ rf := …, rob := …, next := … }.rob` | field `rob` of a written-out state, not evaluated yet (R26) |
| `{ ins := i, val := none }` | the entry `⟨i, none⟩` |
| `decide (e.ins.dst = r)` | the test `e.ins.dst = r` as a `Bool` |
| `b✝`, `h✝` | names Lean made up; you cannot type them. `next h => …` names the last one |
| `e_1` | a bound variable that Lean renamed, because `e` is already in the context |

---

## Part 1 · `ref_succ` (milestone 1)

Statement: if instruction `k` of the program is `i`, then the reference after `k + 1` instructions is `exec f … i`
applied to the reference after `k`. Later you need only one more fact about `ref`: `ref f prog rf0 0 = rf0`, for the
start state in `rob_correct`. It holds by `rfl`.

**R1 · `unfold f`** changes the **goal**: the name `f` is replaced by its body. Placeholders: `(n : Nat)`, with
`def double (n : Nat) : Nat := n + n`.

| Before | After |
|---|---|
| `⊢ P (double n)` | `⊢ P (n + n)` |

**R2 · `rw [List.take_add_one]`** changes the **goal**. The lemma is
`List.take (k + 1) xs = List.take k xs ++ xs[k]?.toList`. Placeholders: `{α : Type} (xs : List α) (k : Nat)`.

| Before | After |
|---|---|
| `⊢ P (List.take (k + 1) xs)` | `⊢ P (List.take k xs ++ xs[k]?.toList)` |

**R3 · `rw [h, Option.toList_some]`** changes the **goal**: `h` says what the element is, and `toList` of it is a
one-element list. Placeholders: `{α : Type} (o : Option α) (a : α)`.

| Before | After `rw [h]` | After `rw [Option.toList_some]` |
|---|---|---|
| `h : o = some a ⊢ P o.toList` | `⊢ P (some a).toList` | `⊢ P [a]` |

**R4 · `rw [List.foldl_append]`** changes the **goal**: fold `xs` first, and start the fold of `ys` from the
result. Placeholders: `{α β : Type} (f : β → α → β) (b : β) (xs ys : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f b (xs ++ ys))` | `⊢ P (List.foldl f (List.foldl f b xs) ys)` |

**R5 · `rw [List.foldl_cons, List.foldl_nil]`** changes the **goal**: a fold over one element is one application.
Placeholders: `{α β : Type} (f : β → α → β) (b : β) (a : α)`.

| Before | After `rw [List.foldl_cons]` | After `rw [List.foldl_nil]` |
|---|---|---|
| `⊢ P (List.foldl f b [a])` | `⊢ P (List.foldl f (f b a) [])` | `⊢ P (f b a)` |

**W1** does all of this for a product of numbers, with `h : xs[k]? = some a`:

```lean-goal
⊢ List.foldl (fun x1 x2 => x1 * x2) 1 (List.take (k + 1) xs) = List.foldl (fun x1 x2 => x1 * x2) 1 (List.take k xs) * a
⊢ List.foldl (fun x1 x2 => x1 * x2) 1 (List.take k xs ++ xs[k]?.toList) = List.foldl (fun x1 x2 => x1 * x2) 1 (List.take k xs) * a
⊢ List.foldl (fun x1 x2 => x1 * x2) 1 (List.take k xs ++ [a]) = List.foldl (fun x1 x2 => x1 * x2) 1 (List.take k xs) * a
```

After R4 and R5 the two sides are the same text, and `rw` closes the goal with `rfl`.

---

## Part 2 · `src_concat` (milestone 2)

Statement: look up register `r` in `older ++ [e]`. If `e` writes `r`, the answer is the result of `e`; if not, it is
the answer for `older`.

**R6 · `rw [List.reverse_append, List.reverse_singleton, List.singleton_append]`** changes the **goal**: the last
element becomes the first of the reversed list. Placeholders: `{α : Type} (xs : List α) (a : α)`.

| Before | After `reverse_append` | After `reverse_singleton` | After `singleton_append` |
|---|---|---|---|
| `⊢ P (xs ++ [a]).reverse` | `⊢ P ([a].reverse ++ xs.reverse)` | `⊢ P ([a] ++ xs.reverse)` | `⊢ P (a :: xs.reverse)` |

**R7 · `rw [List.find?_cons]`** changes the **goal**: `find? p` returns the first element that passes the test `p`,
so it returns `a` if `p a` is true, and searches `xs` otherwise. Placeholders:
`{α : Type} (p : α → Bool) (a : α) (xs : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.find? p (a :: xs))` | `⊢ P (match p a with \| true => some a \| false => List.find? p xs)` |

In the exercise this `match` sits inside the `match` of `src`. Do not take them apart by hand; R8 decides both.

**R8 · `by_cases h : c`, then `simp [h]`** changes the **goal list**: one goal with `h : c` and one with `h : ¬c`.
Then `simp [h]` evaluates every `if` and `match` that tests `c`. Placeholders: `(a b n : Nat)`.

| Before | After `by_cases h : n = 5` | After `simp [h]` |
|---|---|---|
| `⊢ P (if n = 5 then a else b)` | `h : n = 5 ⊢ P (if n = 5 then a else b)` | `⊢ P a` |
| | `h : ¬n = 5 ⊢ P (if n = 5 then a else b)` | `⊢ P b` |

**W2** searches the last number below 5 in `xs ++ [a]` with R6, R7, R8.

---

## Part 3 · `Inv` (milestone 3)

This hole is a definition, not a proof. `rob_correct` alone cannot be proved by induction over the run: the
hypothesis `s.rob = []` is false in most states on the way. You need a statement about *every* reachable state.

It has to be **true at the start**, **kept by every step**, and **strong enough** at the end. The guide's toy shows
the shape. On the desk, "if the line is empty, everybody with a ticket was called" has the same problem, and the
invariant is

- `d.printed = d.called + d.line.length`: a counting fact;
- `∀ j t, d.line[j]? = some t → t = d.called + j`: for each position, what is there.

For the processor you also need to say what the committed registers are, and what a result in the buffer is.
Compare with `ref`, never with another entry of the buffer: `ref` does not change when the buffer does.

**W5** (at the end) shows how such an invariant is used.

---

## Part 4 · `src_ok` (milestone 4)

Statement: if the lookup among the first `j` entries gives a value `v` for register `r`, then `v` is what the
in-order reference has in `r` just before the instruction at position `j`.

### Getting facts out of the invariant

**R9 · `obtain ⟨h₁, h₂⟩ := h`** changes the **context**: a definition whose body is an `∧` is taken apart. Lean looks
through the name by itself. With three parts, write `⟨h₁, h₂, h₃⟩`. `h` is gone afterwards. Placeholders:
`(d : Desk)`.

| Before | After |
|---|---|
| `h : Good d ⊢ G` | `h₁ : d.printed = d.called + d.line.length, h₂ : ∀ (j t : Nat), d.line[j]? = some t → t = d.called + j ⊢ G` |

**R10 · `obtain ⟨h₁, h₂⟩ := h j a hj`** changes the **context**: use a `∀` at values you choose, and take the result
apart. Lean can find `a` from `hj`, so `h j _ hj` works too. Placeholders:
`{α : Type} (xs : List α) (A B : Nat → α → Prop) (j : Nat) (a : α)`.

| Before | After |
|---|---|
| `h : ∀ (i : Nat) (x : α), xs[i]? = some x → A i x ∧ B i x, hj : xs[j]? = some a ⊢ G` | `h₁ : A j a, h₂ : B j a ⊢ G` |

**R11 · `Option.some.inj h`** is a **proof** of `a = b` from `h : some a = some b`. If you need `b = a`, write
`(Option.some.inj h).symm`. Placeholders: `{α : Type} (a b : α)`.

| Before | After `have h' := Option.some.inj h` |
|---|---|
| `h : some a = some b ⊢ b = a` | `h' : a = b ⊢ b = a` |

In the exercise, `hv : src (List.take 0 s.rob) s.rf r = some v` is such an equation by computation. You can use R11
on it directly.

**R16 · `have hget := List.getElem?_eq_getElem h`** changes the **context**: a position in range holds an element, and
`xs[j]` is its name. In the exercise, `h` is `(show j < s.rob.length by omega)`. Placeholders:
`{α : Type} (xs : List α) (j : Nat)`.

| Before | After |
|---|---|
| `h : j < xs.length ⊢ G` | `hget : xs[j]? = some xs[j] ⊢ G` |

### The entry just before: does it write `r`?

**R13 · `split at h`** changes the **goal list**: an `if` in `h` gives one goal per branch, and `h` keeps only that
branch. The condition gets a name you cannot type; start the case with `· next hc =>` to name it. Placeholders:
`(c : Prop) [Decidable c] (x y z : Nat)` (Lean can test `c`, as it can test equality of registers or numbers).

| Before | After |
|---|---|
| `h : (if c then x else y) = z ⊢ G` | `h✝ : c, h : x = z ⊢ G` |
| | `h✝ : ¬c, h : y = z ⊢ G` |

**R14 · `rw [Function.update_self]`** changes the **goal**: reading the place just written gives the new value.
Placeholders: `{α : Type} [DecidableEq α] (m : α → Nat) (a : α) (v : Nat)` (equality on `α` can be tested; `Fin 4`
qualifies).

| Before | After |
|---|---|
| `⊢ P (Function.update m a v a)` | `⊢ P v` |

**R15 · `rw [Function.update_of_ne h]`** changes the **goal**: reading another place gives the old value. The lemma
wants "read ≠ written". `Ne.symm` turns "written ≠ read" around. Placeholders:
`{α : Type} [DecidableEq α] (m : α → Nat) (a b : α) (v : Nat)`.

| Before | After `rw [Function.update_of_ne (Ne.symm h)]` |
|---|---|
| `h : ¬a = b ⊢ P (Function.update m a v b)` | `⊢ P (m b)` |

---

## Part 5 · `inv_step` (milestone 5)

Statement: if `Inv` holds before a step, it holds after it.

### One goal per rule, readable

**R25 · `cases hs with | join => … | call t more h => …`** changes the **goal list**: one goal per rule. The new state
is replaced by the state that the rule builds, and the rule's guard enters the context. In the exercise the
cases are `issue i h`, `complete k e a b he ha hb` and `commit e v rest h hv`. Placeholders: `(d d' : Desk)`.

| Before | After |
|---|---|
| `hs : Move d d' ⊢ P d'` | `⊢ P { called := d.called, line := d.line ++ [d.printed], printed := d.printed + 1 }` |
| | `h : d.line = t :: more ⊢ P { called := d.called + 1, line := more, printed := d.printed }` |

**R26 · `dsimp only`** changes the **goal**: it evaluates each field of a written-out state. Use it right after
`unfold Inv`; before it the goal is a page long. Placeholders: `(a b : Nat) (l : List Nat)`.

| Before | After |
|---|---|
| `⊢ P { called := a, line := l, printed := b }.line` | `⊢ P l` |

### Lengths and indices

**R22 · `List.length_append`, `List.length_singleton`, `List.length_cons`, `List.length_set`** change the **goal** (or
a hypothesis). Placeholders: `{α : Type} (xs : List α) (a : α) (k : Nat)`.

| Before | After |
|---|---|
| `⊢ P (xs ++ [a]).length` | `⊢ P (xs.length + [a].length)`, then `⊢ P (xs.length + 1)` |
| `⊢ P (a :: xs).length` | `⊢ P (xs.length + 1)` |
| `⊢ P (xs.set k a).length` | `⊢ P xs.length` |

**R23 · `omega`** **closes** linear facts about `Nat`, with `-` cut off at 0. It reads the context, and it takes
`xs.length` as an unknown number. It closes this goal:

| Before | After |
|---|---|
| `h : xs.length + 1 ≤ n ⊢ n - xs.length = n - (xs.length + 1) + 1` | closed |

Without `h` the equation is false (`n = 0`). This is what the counting part of the invariant is for.

**R24 · `rw [Nat.add_assoc, Nat.add_comm 1 j]`** changes the **goal**: it regroups an index. Placeholders:
`(c j : Nat)`.

| Before | After `rw [Nat.add_assoc]` | After `rw [Nat.add_comm 1 j]` |
|---|---|---|
| `⊢ P (c + 1 + j)` | `⊢ P (c + (1 + j))` | `⊢ P (c + (j + 1))` |

### Which entry is at position `j` now?

**R18 · `rw [List.getElem?_append]`** changes the **goal** (at `hj`: the **context**): a position in `xs ++ ys` is a
position in `xs`, or, shifted, in `ys`. Placeholders: `{α : Type} (xs ys : List α) (j : Nat)`.

| Before | After |
|---|---|
| `⊢ P (xs ++ ys)[j]?` | `⊢ P (if j < xs.length then xs[j]? else ys[j - xs.length]?)` |

**R19 · `rw [List.getElem?_singleton]`** changes the **goal** (or `hj`): a one-element list has only position 0.
Placeholders: `{α : Type} (a : α) (j : Nat)`.

| Before | After |
|---|---|
| `⊢ P [a][j]?` | `⊢ P (if j = 0 then some a else none)` |

**R20 · `rw [List.getElem?_set]`** changes the **goal** (or `hj`): position `k` holds the new element, every other
position the old one. Placeholders: `{α : Type} (xs : List α) (k j : Nat) (a : α)`.

| Before | After |
|---|---|
| `⊢ P (xs.set k a)[j]?` | `⊢ P (if k = j then if k < xs.length then some a else none else xs[j]?)` |

With `hk : k < xs.length` in the context, one `split at h` decides both `if`s:

| Before | After `split at h` |
|---|---|
| `hk : k < xs.length, h : (if k = j then if k < xs.length then some a else none else xs[j]?) = some b ⊢ G` | `h✝ : k = j, h : some a = some b ⊢ G` |
| | `h✝ : ¬k = j, h : xs[j]? = some b ⊢ G` |

**R17 · `have hj := (List.getElem?_eq_some_iff.mp h).1`** changes the **context**: if there is an element at position
`j`, then `j` is in range. Placeholders: `{α : Type} (xs : List α) (j : Nat) (a : α)`.

| Before | After |
|---|---|
| `h : xs[j]? = some a ⊢ G` | `hj : j < xs.length ⊢ G` |

**R12 · `cases h`** changes the **goal and the context**: from `h : some a = some b`, `b` is replaced by `a`
everywhere. If the two sides can never be equal, it **closes** the goal; inside a term, write `nomatch h`.
Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `h : some a = some b ⊢ P b` | `⊢ P a` |
| `h : none = some a ⊢ G` | closed |
| `⊢ ∀ (a : α), none = some a → P a` | closed by `exact fun a h => nomatch h` |

You need it for "the entry is the new one" (`hj`), and again for its result: `none = some v` in `issue`, and
`some (f a b) = some v` in `complete`. There the left side prints as `{ ins := …, val := … }.val`; `cases` evaluates
it.

**R21 · `subst h`** changes the **goal and the context**: with `h : k = j`, every `j` becomes `k`. Placeholders:
`(k j : Nat)`.

| Before | After |
|---|---|
| `h : k = j ⊢ P j` | `⊢ P k` |

### Using the guard of `commit`

**R27 · `rw [h] at h₁ h₂`** changes the **context**: the left side of `h` is replaced in several hypotheses at once.
Placeholders: `{α : Type} (xs ys : List α) (P Q : List α → Prop)`.

| Before | After |
|---|---|
| `h : xs = ys, h₁ : P xs, h₂ : Q xs ⊢ G` | `h₁ : P ys, h₂ : Q ys ⊢ G` |

After this, `(e :: rest)[0]? = some e` holds by `rfl`, and `(e :: rest)[j + 1]?` is `rest[j]?` by computation.

### Worked combinations (W3 and W4, on the desk)

**W3**: `join` keeps the second part of `Good`. The hypothesis `hj` after R18, after R13 (second branch), after R19,
and after R13 (first branch):

- `(if j < l.length then l[j]? else [p][j - l.length]?) = some t`
- `[p][j - l.length]? = some t`
- `(if j - l.length = 0 then some p else none) = some t`
- `some p = some t`

Then R12 puts `p` in place of `t`, and `omega` proves `p = c + j` from the counting fact.

**W4**: `call` keeps it. Everybody moves up by one, so the old invariant is used at position `j + 1` (R24):

```lean-goal
⊢ u = c + 1 + j
⊢ u = c + (j + 1)
```

---

## Part 6 · `rob_correct`

Statement: whenever the buffer is empty after some run, the registers are those of the in-order reference after
the instructions issued so far.

**R28 · `clear h`** changes the **context**: it removes `h`. In the exercise, `hempty` is about the last state. If it
is in the context when you induct over the run, Lean carries it into `ih` (see Traps). Placeholders: `(A G : Prop)`.

| Before | After |
|---|---|
| `h : A, g' : G ⊢ G` | `g' : G ⊢ G` |

**R29 · `induction h with | refl => … | tail _ hs ih => …`** changes the **goal list**: one goal for the run of zero
steps, and one for a run to `b✝` followed by one more step `hs`. `ih` is the statement for `b✝`. Placeholders:
`{α : Type} (r : α → α → Prop) (P : α → Prop) (a c : α)`.

| Before | After |
|---|---|
| `h : Relation.ReflTransGen r a c ⊢ P c` | `⊢ P a` (case `refl`) |
| | `hs : r b✝ c✝, ih : P b✝ ⊢ P c✝` (case `tail`) |

**W5** is the whole pattern on the desk: `good_step` is the step lemma, and the last example proves that when the
line is empty, everybody with a ticket was called. Its goals at the start, and after `hd : Good d` was proved and
taken apart, are the same; what changed is that the context now has the invariant:

| Before | After |
|---|---|
| `hempty : d.line = [] ⊢ d.called = d.printed` | `hp : d.printed = d.called + [].length ⊢ d.called = d.printed` |

## Traps

- `rw [Function.update_of_ne hd]` with `hd : ¬s.rob[j].ins.dst = r` fails with "Did not find an occurrence of the
  pattern `Function.update ?f r ?v s.rob[j].ins.dst`": read and written are swapped. Use `Ne.symm hd` (R15).
- `rw [Function.update_self]` before `rw [← hd]` fails with "Did not find an occurrence of the pattern
  `Function.update ?f ?a ?v ?a`": `r` and `s.rob[j].ins.dst` are equal, but not the same text yet.
- In `rob_correct`, without `clear hempty` the induction hypothesis is `ih : b✝.rob = [] → Inv f prog rf0 b✝`, and
  `inv_step … ih hs` is an "Application type mismatch". The buffer before the last step need not be empty.
- `omega` does not evaluate `(s.rob ++ [e]).length`. It fails with "omega could not prove the goal" and lists that
  length as an unknown. Rewrite with R22 first.
- In `complete`, get `hk : k < s.rob.length` before `split at hj`. Without it an inner `if` is left in `hj`, and
  `cases hj` fails with "Dependent elimination failed".
- In `inv_step`, call `src_ok` before `obtain … := hs`. Afterwards `hs` is an "Unknown identifier".
- In `commit`, `Inv` speaks about `s.rob`, and the goal about `rest`. Without `rw [h] at hlen hrf hrob`, no length
  lemma applies.
- An invariant that says "every entry has the right result" is false: a new entry has none. Say it only for
  entries with `e.val = some v`.

**Automation.** One call closes each of the two short milestones: `grind [ref, List.take_add_one]` proves
`ref_succ`, and `grind [src]` proves `src_concat`. Parts 1 and 2 show the steps by hand; R2 and R3 come back in
`src_ok`. `grind` with the definitions and the earlier milestones does not prove `src_ok` (even after
`induction j`), `inv_step` (even after `cases hstep`) or `rob_correct`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a definition | `unfold f` | R1 |
| last element of a prefix | `rw [List.take_add_one, h, Option.toList_some]` | R2, R3 |
| fold over `xs ++ [a]` | `rw [List.foldl_append, List.foldl_cons, List.foldl_nil]` | R4, R5 |
| last element first | `rw [List.reverse_append, List.reverse_singleton, List.singleton_append]` | R6 |
| search one element | `rw [List.find?_cons]` | R7 |
| decide all tests of `c` | `by_cases h : c`, then `simp [h]` | R8 |
| take the invariant apart | `obtain ⟨hlen, hrf, hrob⟩ := hs` | R9 |
| the invariant at position `j` | `obtain ⟨h₁, h₂⟩ := h j _ hj` | R10 |
| `some a = some b` | `Option.some.inj h`, or `cases h` | R11, R12 |
| `none = some a` | `cases h`, or `nomatch h` | R12 |
| `if` in a hypothesis | `split at h`, then `· next hc => …` | R13 |
| read a register after a write | `rw [Function.update_self]` / `rw [Function.update_of_ne h]` | R14, R15 |
| name the element at `j` | `List.getElem?_eq_getElem h` | R16 |
| position is in range | `(List.getElem?_eq_some_iff.mp h).1` | R17 |
| position in `xs ++ [a]` | `rw [List.getElem?_append]`, `rw [List.getElem?_singleton]` | R18, R19 |
| position in `xs.set k a` | `rw [List.getElem?_set]` | R20 |
| replace `j` by `k` | `subst h` | R21 |
| lengths, then arithmetic | `rw [List.length_append, List.length_singleton]`, `omega` | R22, R23 |
| `c + 1 + j` → `c + (j + 1)` | `rw [Nat.add_assoc, Nat.add_comm 1 j]` | R24 |
| one goal per rule | `cases hstep with …` | R25 |
| evaluate the fields | `dsimp only` | R26 |
| use a guard in hypotheses | `rw [h] at h₁ h₂` | R27 |
| forget a hypothesis | `clear h` | R28 |
| induct over a run | `induction h with \| refl => … \| tail _ hs ih => …` | R29 |
