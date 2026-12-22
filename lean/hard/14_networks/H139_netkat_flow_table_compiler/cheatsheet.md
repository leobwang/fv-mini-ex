# H139 · Compiling conditional forwarding to a first-match flow table: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: `rw`, `simp`, `omega`, induction on lists, `Option`, structures).
E141 introduces NetKAT policies; it is not required. **New here:** flow tables with first-match semantics, writing
a compiler as a recursive function, `Option.or`, an `if` on a proposition of your own (`Matches`), and proving a
compiler correct with one lemma per list operation.

## The model

A **policy** is a tree. Its inner nodes test one header field and its leaves act on the packet. A **flow table** is a
flat list of rules, read from the top. This is what switch hardware runs.

| Policy | Table |
|---|---|
| picks a branch: `p` if `pk f = v`, otherwise `q` | the first rule that matches decides alone |
| has an "otherwise" | has no "not": a rule says that some fields ARE equal to values, and ignores the other fields |
| `drop` drops the packet | a rule with action `none` drops it; so does running off the end of the table |

The three rows are the whole problem: "otherwise" must be expressed by the **order** of the rules. Running off
the end of the table of `p` is harmless when that table stands alone. Think about what changes when more
rules follow it.

The guide uses other objects: `evens l` counts the even numbers in `l` (a recursion with an `if`, like
`firstMatch`), `flat` compiles expressions `Exp` to lists of numbers whose sum is the value (like `compile`), and
`Box` is a record with the fields `size` and `label` (like `Rule`); `grow k` changes one field of it (like
`guardRule f v`).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`, for example). The step changes only the part inside `P (…)`.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[Decidable p]` says that Lean can compute
  whether `p` holds, which every `if p` needs. Tests such as `n % 2 = 0`, and here `Matches pat pk`, qualify.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `F × ℕ`, `(f, v)`, `fv.1`, `fv.2` | pairs of a field and a number; one pair; its field; its number |
| `none`, `some x` | the two forms of an `Option`: nothing, or the value `x` |
| `o₁.or o₂` | `o₁` if it is a `some`, otherwise `o₂` |
| `Option.map g o` | `some (g x)` if `o` is `some x`, and `none` if `o` is `none` |
| `List.map g l` | `g` applied to every element of `l`; you may write `l.map g` |
| `{ pat := l, action := a }` | how Lean prints a rule that you wrote as `⟨l, a⟩` |
| `Pol.ite f v p q` | what you write as `.ite f v p q` |
| `match o with \| none => a \| some x => b` | `a` if `o` is `none`; `b`, with the value for `x`, if `o` is a `some` |
| `∀ fv ∈ pat, pk fv.1 = fv.2` | `Matches pat pk` unfolded: each test in `pat` holds |
| `Function.update pk f v` | the packet `pk` with `v` written in field `f`; every other field keeps its value |
| `ms.foldl (fun x fv => …) pk` | a loop, in `applyMods`: start with `x = pk`; for each `fv` in `ms`, from the left, replace `x` by `…` |
| `inst✝ : DecidableEq F` | Lean can compare field names. `Function.update` needs it to find field `f` |
| `val✝`, `h✝` | a name that Lean made and you cannot type. Name it in the `with` part, or in `split_ifs with h` |

---

## Part 1 · `compile`

`compile : Pol F → List (Rule F)`. Write one line per policy. The skeleton in `problem.lean` lists the questions to
answer and two tests to run first.

**R1 · a function by cases** One line `| .c x y => …` per constructor. The right side may call the function on the
parts `x`, `y`. `simp only [flat]` then changes the **goal**: a call on a known constructor becomes the right side of
its line. Placeholders: `(e : Exp)`; `flat` has the line `| .dbl e => (flat e).map (fun n => 2 * n)`.

| Before | After |
|---|---|
| `⊢ P (flat e.dbl)` | `⊢ P (List.map (fun n => 2 * n) (flat e))` |

**R2 · `⟨a, b⟩`, `[x]`, `x :: l`** `⟨3, none⟩` is a record, with its fields in the order of the `structure`. `[x]` is a
list with one element, `x :: l` puts `x` in front of `l`, and `l₁ ++ x :: l₂` means `l₁ ++ (x :: l₂)`. Reading a field
changes the **goal** by plain `simp only`.

| Before | After |
|---|---|
| `⊢ P { size := 3, label := none }.size` | `⊢ P 3` |

**R3 · `{ b with size := n }` and `map`** `{ b with size := n }` is `b` with one field replaced. `grow k b` is
defined that way. `grow k`, without its last argument, is a function `Box → Box`, so `l.map (grow k)` applies it to
every box in `l`. Placeholders: `(k : ℕ) (a b : Box)`.

| Tactic | Before | After |
|---|---|---|
| `simp only [grow]` | `⊢ P (grow k b).size` | `⊢ P (b.size + k)` |
| `simp only [List.map_cons, List.map_nil]` | `⊢ P (List.map (grow k) [a, b])` | `⊢ P [grow k a, grow k b]` |

---

## Part 2 · `matches_cons` (milestone 1)

Statement: `Matches ((f, v) :: pat) pk ↔ pk f = v ∧ Matches pat pk`. A pattern with one more test in front
matches when that test holds and the old pattern matches.

**R4 · `simp only [AllBelow]`** changes the **goal**: the name of a proposition is replaced by its definition.
Placeholders: `AllBelow l b` is defined as `∀ n ∈ l, n < b`.

| Before | After |
|---|---|
| `⊢ P (AllBelow l b)` | `⊢ P (∀ n ∈ l, n < b)` |

**R5 · `rw [List.forall_mem_cons]`** changes the **goal**: "all of `a :: l`" becomes "`a`, and all of `l`". When both
sides of an `↔` are then the same, `rw` closes the goal by itself. Placeholders: `(p : α → Prop) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (∀ x ∈ a :: l, p x)` | `⊢ P (p a ∧ ∀ x ∈ l, p x)` |

---

## Part 3 · `firstMatch_append` (milestone 2)

Statement: `firstMatch (t₁ ++ t₂) pk = (firstMatch t₁ pk).or (firstMatch t₂ pk)`. In two tables one after the other,
the second is asked only if nothing in the first matches.

**R6 · `induction l with | nil => … | cons a l ih => …`** changes the **goal list**: one goal per constructor, with
the induction hypothesis `ih` for each smaller part. It works for every inductive type: a tree such as `Exp` with
the constructor `plus a b` gives two hypotheses, one for `a` and one for `b`.
Placeholders: `{α : Type} (P : List α → Prop) (l : List α)`. The table shows the names Lean uses when you
leave out the `with` part.

| Before | After |
|---|---|
| `⊢ P l` | `⊢ P []`, `tail_ih✝ : P tail✝ ⊢ P (head✝ :: tail✝)` |

**R7 · `rw [List.cons_append]`** changes the **goal**: the first element moves out of the `++`, so that a function
which looks at the first element can take a step. Placeholders: `(a : α) (l m : List α)`.

| Before | After |
|---|---|
| `⊢ P (a :: l ++ m)` | `⊢ P (a :: (l ++ m))` |

**R8 · `simp only [f, ih]`** changes the **goal**: it unfolds `f` where it meets a known constructor, and rewrites
with the equation `ih` wherever its left side then appears. You may list several functions and lemmas.
Placeholders: `(n k : ℕ) (l : List ℕ) (ih : evens l = k)`.

| Before | After |
|---|---|
| `ih : evens l = k ⊢ P (evens (n :: l))` | `⊢ P (if n % 2 = 0 then k + 1 else k)` |

**R9 · `split_ifs with h`** changes the **goal list**: one goal for each answer to the test, with the answer as `h`.
If the same test stands in several `if`s, all of them are decided together. Placeholders:
`(p : Prop) [Decidable p] (a b : α)`.

| Before | After |
|---|---|
| `⊢ P (if p then a else b)` | `h : p ⊢ P a`, `h : ¬p ⊢ P b` |

**R10 · `Option.some_or`, `Option.none_or`** change the **goal**. Both hold by computation, so `rfl` closes an
equation between the two sides, and `simp` applies them by itself. Placeholders: `(a : α) (o : Option α)`.

| Tactic | Before | After |
|---|---|---|
| `rw [Option.some_or]` | `⊢ P ((some a).or o)` | `⊢ P (some a)` |
| `rw [Option.none_or]` | `⊢ P (none.or o)` | `⊢ P o` |

**W1: a list function and `++`.** `evens (l ++ m) = evens l + evens m`, case `cons`. After R7 and R8 the same test
stands on both sides; R9 decides both at once:

```lean-goal
⊢ evens (n :: l ++ m) = evens (n :: l) + evens m
⊢ (if n % 2 = 0 then evens l + evens m + 1 else evens l + evens m) = (if n % 2 = 0 then evens l + 1 else evens l) + evens m
⊢ evens l + evens m + 1 = evens l + 1 + evens m
⊢ evens l + evens m = evens l + evens m
```

---

## Part 4 · `firstMatch_guard` (milestone 3)

Statement: `firstMatch (tbl.map (guardRule f v)) pk = if pk f = v then (firstMatch tbl pk).map (guardRule f v) else none`.
With the extra test in every rule, the table is silent on packets that fail the test. On the others, the same rule as
before is found, with the test added to its pattern.

**R11 · `rw [List.map_cons]`** changes the **goal**: the first element moves out of the `map`. Placeholders:
`(g : α → β) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.map g (a :: l))` | `⊢ P (g a :: List.map g l)` |

**R12 · `have h : T := e`, with your own wording of `T`** changes the **context**. Lean accepts the proof `e` if its
statement and `T` become equal by unfolding definitions. `rw` and `simp` do not unfold to find a match, so write `T`
the way your goal prints it. In the table, `e` is `Nat.lt_succ_self b.size`, which says `b.size < b.size + 1`.

| Before | After |
|---|---|
| `⊢ G` | `h : b.size < (grow 1 b).size ⊢ G` |

**R13 · `by_cases h : p`** changes the **goal list**: the same goal twice, once with `h : p`, once with `h : ¬p`.
Placeholders: `(p G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : p ⊢ G`, `h : ¬p ⊢ G` |

**R14 · `simp [h]`** changes the **goal**: `h` decides the test, and the `if` becomes the branch it takes. `h` may be a
fact, a negated fact, or an `↔` that rewrites the test into something the other facts decide. The guide spells out
the lemmas `if_true`, `if_false`, `and_self`; `simp` knows them. Placeholders: `(p q r : Prop) [Decidable p] (a b c : α)`.

| Before | After |
|---|---|
| `hp : p ⊢ (if p then a else b) = c` | `⊢ a = c` |
| `hp : ¬p ⊢ (if p then a else b) = c` | `⊢ b = c` |
| `hpq : p ↔ q ∧ r, hq : q, hr : r ⊢ P (if p then a else b)` | `⊢ P a` |

**W2: a list function and `map`.** Multiplying by 3 does not change which numbers are even. After R11 and R8, the two
sides have different tests. State how they are related, `hg`, before splitting; `simp [hg, h]` closes both cases:

```lean-goal
⊢ evens (3 * n :: List.map (fun k => 3 * k) l) = evens (n :: l)
⊢ (if 3 * n % 2 = 0 then evens l + 1 else evens l) = if n % 2 = 0 then evens l + 1 else evens l
```

| Tactic | After |
|---|---|
| `have hg : … := by omega` | `hg : 3 * n % 2 = 0 ↔ n % 2 = 0 ⊢ (if 3 * n % 2 = 0 then evens l + 1 else evens l) = if n % 2 = 0 then evens l + 1 else evens l` |

---

## Part 5 · `compile_correct`

Statement: `lookup (compile p) pk = eval p pk`. The table and the policy do the same to every packet: the same writes,
or drop. Induct on the policy (R6). The packet stays fixed, because every branch gets the same packet.

**R15 · `simp only [f, ← ih]`** changes the **goal**: it unfolds `f`, then uses `ih` from right to left. For a compiler
this turns the meaning of the parts back into runs of compiled code, so that only compiled code is left.
Placeholders: `(a b : Exp)`, and the hypotheses in the table.

| Before | After |
|---|---|
| `iha : (flat a).sum = val a, ihb : (flat b).sum = val b ⊢ P (val (a.plus b))` | `⊢ P ((flat a).sum + (flat b).sum)` |

**R16 · `cases ho : o with | none => … | some a => …`** changes the **goal list**: `o` is replaced by `none` in one
goal and by `some a` in the other. The equation `ho` records which. `o` may be a whole expression, such as a function
call. Placeholders: `(o : Option α)`.

| Before | After |
|---|---|
| `⊢ P o` | `ho : o = none ⊢ P none`, `ho : o = some val✝ ⊢ P (some val✝)` |

**R17 · `match` and `Option.map` on a known value** change the **goal**: they compute. `simp` does this by itself.
Placeholders: `(g : α → β) (a : α) (b : β)`.

| Tactic | Before | After |
|---|---|---|
| `simp only` | `⊢ P (match none with \| none => b \| some x => g x)` | `⊢ P b` |
| `simp only` | `⊢ P (match some a with \| none => b \| some x => g x)` | `⊢ P (g a)` |
| `simp only [Option.map_some]` | `⊢ P (Option.map g (some a))` | `⊢ P (some (g a))` |
| `simp only [Option.map_none]` | `⊢ P (Option.map g none)` | `⊢ P none` |

**W3: a compiler proof.** `flat` uses `map` and `++`. So there is one lemma for `map` (`sum_dbl`: the sum of the
doubled list is twice the sum) and one for `++` (Mathlib's `List.sum_append`), and each case of
`(flat e).sum = val e` is one `simp only` with R15 and the lemma.

**W4: a `match` on an unknown option.** `simp only` cannot compute before R16 has named the value:

| Before | After `cases ho : o` |
|---|---|
| `⊢ (match Option.map (fun n => n + 1) o with \| none => 0 \| some n => n) = match o with \| none => 0 \| some n => n + 1` | `ho : o = none ⊢ (match Option.map (fun n => n + 1) none with \| none => 0 \| some n => n) = match none with \| none => 0 \| some n => n + 1` |

---

## Part 6 · `compile_size`

Statement: `(compile p).length ≤ size p`. The table has at most one rule per node of the policy. Flow tables
sit in small, expensive memory, so this is a promise a real compiler has to make. It also limits your answer to
question c of the `compile` skeleton: you can afford one extra rule per `ite`.

This is the short part. Once `compile` is right, `induction p <;> grind [compile, size]` also proves it: `grind`
finds the length lemmas of R18 by itself. The steps below show what it does. The same line does not prove
`compile_correct`.

**R18 · `List.length_append`, `List.length_map`, `List.length_cons`** change the **goal**: the length of a list built
from pieces becomes a sum. `omega` treats `(l ++ m).length` as one unknown number, so do this first. Placeholders:
`(g : α → β) (l : List α) (b : β) (m : List β)`.

| Before | After `rw [List.length_append]` | After `rw [List.length_map]` | After `rw [List.length_cons]` |
|---|---|---|---|
| `⊢ P (List.map g l ++ b :: m).length` | `⊢ P ((List.map g l).length + (b :: m).length)` | `⊢ P (l.length + (b :: m).length)` | `⊢ P (l.length + (m.length + 1))` |

---

## Traps

- The first `#eval` test prints `some ![7, 5]` instead of `none`: a packet that the policy drops was caught by a rule
  of the other branch. No proof can repair that. Go back to question c of the `compile` skeleton.
- Unfolding `guardRule` too early. In `firstMatch_guard`, `simp only [List.map_cons, firstMatch, ih, guardRule, …]`
  unfolds `guardRule f v r` on the left, but not inside `Option.map (guardRule f v) …`, where its last argument is
  still missing. After `simp`, this is left over, although both sides are the same rule:
  `{ pat := (f, v) :: r.pat, action := r.action } = guardRule f v r`. (`rfl` closes it.) Keep `guardRule` folded and
  use the fact `hg`.
- `rw [matches_cons]` on `Matches (guardRule f v r).pat pk` says `Did not find an occurrence of the pattern`.
  The pattern is a `::` only after unfolding, and `rw` does not unfold. Use R12.
- Unfolding `lookup` before you use `ihp` and `ihq`. They speak about `lookup (compile p) pk`. After
  `simp only [compile, eval, lookup, …]`, a `rw [← ihp]` puts a folded `lookup (compile p) pk` on the right, while the
  left side has the unfolded `match`. Do R15 first, in a step of its own.
- `omega could not prove the goal` in `compile_size`: look at the last line of the message. If it says
  `e := ↑(List.map … ++ … :: compile q).length`, the length is still one unknown. Use R18.
- `rfl` proves the cases `drop` and `act`, but not `ite`: there `pk f = v` is not decided, so nothing computes.
  The message is `Tactic rfl failed: The left-hand side … is not definitionally equal to the right-hand side`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one line per constructor | `\| .c x y => …` | R1 |
| a record, a one-element list, `x` in front | `⟨a, b⟩`, `[x]`, `x :: l` | R2 |
| change one field; do it to every element | `{ r with a := … }`, `l.map (g k)` | R3 |
| a named proposition → its definition | `simp only [Name]` | R4 |
| `∀ x ∈ a :: l, …` → two parts | `rw [List.forall_mem_cons]` | R5 |
| one goal per constructor | `induction x with \| … => …` | R6 |
| first element out of `++` / `map` | `rw [List.cons_append]` / `rw [List.map_cons]` | R7, R11 |
| unfold and use `ih` | `simp only [f, ih]` | R8 |
| decide every `if` in the goal | `split_ifs with h` | R9 |
| `(some a).or o`, `none.or o` | `rfl` or `simp` | R10 |
| a fact worded like the goal | `have h : T := lemma …` | R12 |
| two cases | `by_cases h : p` | R13 |
| take the right branch of each `if` | `simp [h]` | R14 |
| meaning of the parts → compiled parts | `simp only [f, ← iha, ← ihb]` | R15 |
| split on the value of an option | `cases ho : o with \| none => … \| some a => …` | R16 |
| compute `match`, `Option.map` | `simp` | R17 |
| length of a built list → a sum | `simp only [List.length_append, List.length_map, List.length_cons]` | R18 |
| linear arithmetic over ℕ | `omega` | |
| see the state | infoview | |
