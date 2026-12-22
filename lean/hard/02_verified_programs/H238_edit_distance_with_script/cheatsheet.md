# H238 · Edit distance with an optimal script: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): pattern-matching `def`, `inductive`, `List`, `intro`, `exact`,
`obtain`, `have`, `rw`, `simp`, `omega`, `cases` and `induction … with`, anonymous constructors `⟨_, _⟩`.
**New here:** core Lean only (no Mathlib): induction on a *derivation* (a proof that an inductive relation
holds); a table built row by row, and the recurrence that gives its cells a meaning; the list functions `[i]?`,
`[i]!` and `List.drop`; `fun_induction` on a function that walks along two lists and two positions; an
optimality statement (no other script is cheaper).

The problem in one paragraph. `Edits ops a b` is a relation with one rule per edit step, so the proof
`h : Edits ops a b` is a list of steps, and you can do induction on it. `editScript` never looks at all scripts:
it fills a table from the last row up and from the right end of each row, then walks through it from cell (0, 0).
The bridge is the recurrence `ed a b` (keep or replace both front letters, delete the front letter of `a`, or
insert the front letter of `b`; take the cheapest). Every script costs at least `ed a b`, every cell of the
table is `ed` of two suffixes, and the walk returns a script that costs exactly `ed a b`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal": the step changes only the part inside `P (…)`. `G : Prop` is a goal that the
  step does not touch.
- Placeholders are written as Lean binders. `{α : Type}` is any type (the type of the letters in the exercise).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.
  `∅` means the goal is closed.
- The guide's own functions: `steps l m` (the number of steps of a merge of two lists), `ups s` (the number of
  `true`s in `s`), `sums l` (the sums of all suffixes of `l`, longest first), `quick l` (the same list, each sum
  computed from the next one), `marks A l i` (which elements of `l` equal the cell of `A` at their position,
  starting at position `i`), `both l` (a pair, defined with a `let`). `Stair s n` is a relation with three
  rules: the moves `s` lead from the floor to stair `n`; `true` is one stair up, `false` one down.

## Reading the goals

| You see | It means |
|---|---|
| `Edits ops a b` | the script `ops` turns `a` into `b`. A rule such as `Edits.del` builds a longer derivation from a shorter one (R16) |
| `Op.keep`, `Op.sub c`, `Op.ins c`, `Op.del` | the four steps; the problem writes `.keep` and so on where the type is known |
| `min p (min q r)` | the least of three numbers: keep/replace, delete, insert |
| `l[i]?` | `some` of the element at position `i` of `l`, or `none` if `l` is too short (R10) |
| `l[i]!` | the element at position `i`, or a default value (`0` for `Nat`) outside; needs no bound proof (R14) |
| `T[i]![j]!` | the cell in row `i`, column `j` of the array of arrays `T` |
| `List.drop i a` | `a.drop i`: `a` without its first `i` letters (R11) |
| `(List.map List.toArray (table b a)).toArray` | the list of rows as an array of arrays: the `T` of `editScript` |
| `(editScript a b).fst`, `(editScript a b).snd` | `(editScript a b).1`, the number, and `(editScript a b).2`, the script |
| `match e with \| right :: row => … \| [] => …` | a case distinction that is not decided yet: Lean does not know the shape of `e` (R12) |
| `h✝`, `head✝` | a name you cannot type. Name it with `next h => …` or in the `with \| …` pattern |
| `default` | the default value of a type; for `Nat` it is `0` |

---

## Part 1 · `ed_step` (MILESTONE)

Statement: `ed (x :: a) b ≤ ed a b + 1` and `ed a (y :: b) ≤ ed a b + 1`: one letter more, in either word, costs
at most 1 more. Used in Part 2.

**R1 · `rw [f]`** changes the **goal**: a call of the recursive function `f` becomes the body of the clause that
fits its arguments. It unfolds one call (and its copies), not the calls inside the body. When several calls fit,
it takes the first one it finds, which may not be the one you want, and `rw [f x y]` with arguments is an error:
unfold them all with `simp only [f]` (R6). Placeholders: `(x y z : Nat) (l m : List Nat)`, `P` a claim about one
number, or about two.

| Before | After |
|---|---|
| `⊢ P (steps (x :: l) (y :: m))` | `⊢ P ((if x ≤ y then steps l (y :: m) else steps (x :: l) m) + 1)` |
| `⊢ P (steps (x :: l) (y :: m)) (steps (x :: l) (z :: y :: m))` | `⊢ P ((if x ≤ y then steps l (y :: m) else steps (x :: l) m) + 1) (steps (x :: l) (z :: y :: m))` |

**R2 · `omega`** **closes** linear arithmetic over `Nat`, `min` included. A term that it does not know, such as
`f x` or `ed a b`, counts as one unknown number. It uses the hypotheses. Placeholders:
`(f : Nat → Nat) (x y a : Nat)`.

| Before | After |
|---|---|
| `⊢ min (f x + a) (min (f y + 1) (f a + 1)) ≤ f y + 1` | ∅ |

---

## Part 2 · `lower` (MILESTONE)

Statement: if `Edits ops a b`, then `ed a b ≤ cost ops`. Used in Part 7. R6 also serves Part 1.

**R3 · `induction h with | rule h ih => …`** changes the **goal list**: one goal per rule that can end the
derivation `h`. The lists get the shape that the rule gives them, and `ih` is the claim for the rule's premise.
Write `| @up s n h ih` to name the implicit arguments of the rule as well. Placeholders:
`(Q : List Bool → Nat → Prop)`, a claim about `s` and `n`, for `h : Stair s n`.

| Before | After, the goal of the rule `up` |
|---|---|
| `h : Stair s n ⊢ Q s n` | `ih : Q s n ⊢ Q (true :: s) (n + 1)` |

**R4 · `rw [if_pos h]`** changes the **goal**: an `if` whose condition is proved by `h` becomes its first branch.
`if_pos rfl` fits a condition `x = x`. Placeholders: `(c : Prop) [Decidable c]` (Lean can compute whether `c`
holds; equality of letters qualifies by `[DecidableEq α]`), `(x y : Nat) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `hc : c ⊢ P (if c then x else y)` | `hc : c ⊢ P x` |

**R5 · `split`** changes the **goal list**: one goal per branch of an `if`, with the condition, or its negation,
in the context. `split <;> omega` closes both. Placeholders: as in R4.

| Before | After |
|---|---|
| `⊢ P (if c then x else y)` | `h✝ : c ⊢ P x`, `h✝ : ¬c ⊢ P y` |

**R6 · `simp only [f]`** changes the **goal**: every call of `f` whose arguments show the clause becomes its body.
`cost` and `ups` end with a catch-all clause `| _ :: s => …`; `simp only` checks by itself that the clauses above
do not match. `simp [f]` does the same and then simplifies. With `at h` it changes a hypothesis. Placeholders:
`(s : List Bool) (P : Nat → Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P (ups (true :: s)) (ups (false :: s))` | `⊢ P (ups s + 1) (ups s)` |

**W1.** A bound by induction on a derivation: `n ≤ ups s` from `h : Stair s n`. After `induction h` (R3), each
rule is `simp only [ups]` (R6) and `omega` (R2), which uses `ih`:

```lean-goal
⊢ n ≤ ups s
```

---

## Part 3 · `nextRow_eq` (MILESTONE)

Statement: `nextRow x b (row a b) = row (x :: a) b`: the program computes the right row from the right row below.
Used in Part 4.

**R7 · `simp only [f] at ih ⊢`** changes the **context and the goal**: it unfolds `f` in both. Afterwards `ih`
speaks about the same terms as the goal. Placeholders: `(y z : Nat) (l : List Nat) (P Q : List Nat → Prop)`.

| Before | After |
|---|---|
| `ih : P (sums (z :: l)) ⊢ Q (sums (y :: z :: l))` | `ih : P ((z + l.sum) :: sums l) ⊢ Q ((y + (z :: l).sum) :: (z + l.sum) :: sums l)` |

**W2.** A function that matches on its own recursive call: `quick l = sums l`, with a second `cases` inside the
induction. The step is: unfold, then rewrite with `ih`, and the `match` can be decided.

```lean-goal
⊢ quick (x :: y :: l) = (x + (y :: l).sum) :: (y + l.sum) :: sums l
⊢ (match quick (y :: l) with | s :: t => (x + s) :: s :: t | [] => []) = (x + (y :: l).sum) :: (y + l.sum) :: sums l
⊢ (match (y + l.sum) :: sums l with | s :: t => (x + s) :: s :: t | [] => []) = (x + (y :: l).sum) :: (y + l.sum) :: sums l
```

---

## Part 4 · `cell` (MILESTONE)

Statement: for `i ≤ a.length` and `j ≤ b.length`, cell `(i, j)` of the table is `ed (a.drop i) (b.drop j)`. Used
in Parts 6 and 7. Prove it for one row and for the list of rows first, with `[ ]?`.

**R8 · `induction l generalizing i with`** changes the **goal list**. `ih` holds for **every** index `i`, so in
the case `cons` you can use it at a smaller one. Placeholders: `(Q : List Nat → Nat → Prop)`.

| Before | After, the case `cons` |
|---|---|
| `⊢ Q l i` | `ih : ∀ (i : Nat), Q l i, i : Nat ⊢ Q (x :: l) i` |

**R9 · `obtain rfl : i = 0 := by simpa using hi`** changes the **context and the goal**: it proves `i = 0` from
the bound `hi`, then replaces `i` by `0` everywhere. Placeholders: `{α : Type} (i : Nat) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `hi : i ≤ [].length ⊢ P i` | `hi : 0 ≤ [].length ⊢ P 0` |

**R10 · `List.getElem?_cons_zero`, `List.getElem?_cons_succ`** change the **goal**:
`(x :: l)[0]? = some x` and `(x :: l)[i + 1]? = l[i]?`. `simp` applies both by itself. Placeholders:
`{α : Type} (x : α) (l : List α) (i : Nat)`.

| Before | After the first | After the second |
|---|---|---|
| `⊢ P (x :: l)[0]? (x :: l)[i + 1]?` | `⊢ P (some x) (x :: l)[i + 1]?` | `⊢ P (some x) l[i]?` |

**R11 · `List.drop_zero`, `List.drop_succ_cons`** change the **goal**: `l.drop 0 = l` and
`(x :: l).drop (i + 1) = l.drop i`. `simp` applies both by itself. Placeholders: as in R10.

| Before | After the first | After the second |
|---|---|---|
| `⊢ P (List.drop 0 l) (List.drop (i + 1) (x :: l))` | `⊢ P l (List.drop (i + 1) (x :: l))` | `⊢ P l (List.drop i l)` |

**R12 · `cases hT : e with | nil => … | cons s t => …`** changes the **goal list**: one goal per shape of the
value `e`, and `hT` remembers which. Then `simp only [f, hT]` decides a `match e with …` in the body of `f`.
Placeholders: `(x s : Nat) (l t : List Nat) (P : List Nat → Prop)`.

| Step | Before | After |
|---|---|---|
| `cases hT : quick l` | `⊢ P (quick l)` | `hT : quick l = [] ⊢ P []`, `hT : quick l = head✝ :: tail✝ ⊢ P (head✝ :: tail✝)` |
| `simp only [quick, hT]` | `hT : quick l = s :: t ⊢ P (quick (x :: l))` | `hT : quick l = s :: t ⊢ P ((x + s) :: s :: t)` |

**R13 · `obtain rfl : y = x := by simpa using h`** changes the **context and the goal**: `simp` reduces
`(y :: l)[0]? = some x` to `y = x`, and `rfl` merges the two names (here Lean keeps `y`). When `x` is a longer
term, as `row a b` is, the variable `y` is replaced by it. Placeholders: `{α : Type} (x y : α) (l : List α)`.

| Before | After |
|---|---|
| `h : (y :: l)[0]? = some x, g : P x ⊢ P y` | `h : (y :: l)[0]? = some y, g : P y ⊢ P y` |

**R14 · `simp [h]` on a cell `[i]!`** changes the **goal**. The lemmas are `List.getElem!_toArray` and
`List.getElem!_eq_getElem?_getD`: `[i]!` is `[i]?` with a default value, `o.getD d`. Then `h` gives the element,
and `(some v).getD d = v`. `simp [h]` does all of it. Placeholders: `(l : List Nat) (i v : Nat)`.

| Before | After the two lemmas | After `rw [h]` | After `rw [Option.getD_some]` |
|---|---|---|---|
| `h : l[i]? = some v ⊢ P l.toArray[i]!` | `⊢ P (l[i]?.getD default)` | `⊢ P ((some v).getD default)` | `⊢ P v` |

**R15 · `List.getElem?_map`** changes the **goal**: `(l.map f)[i]? = l[i]?.map f`. With `h`, it is
`some (f v)`. `simp [h]` does all of it. Placeholders: `{α β : Type} (f : α → β) (l : List α) (i : Nat) (v : α)`.

| Before | After | After `rw [h]` | After `rw [Option.map_some]` |
|---|---|---|---|
| `h : l[i]? = some v ⊢ P (List.map f l)[i]?` | `⊢ P (Option.map f l[i]?)` | `⊢ P (Option.map f (some v))` | `⊢ P (some (f v))` |

**W3.** Position `i` of a row belongs to the suffix from `i` on. The proof is R8, then R9 for `nil`, and
`cases i` with R10 and R11 for `cons`:

```lean-goal
⊢ (sums l)[i]? = some (List.drop i l).sum
```

---

## Part 5 · `trace_spec` (MILESTONE)

Statement: let `T` be a table whose cells hold `ed` of the suffixes of `a₀` and `b₀` (hT). Then the walk from cell
`(i, j)`, on `a = a₀.drop i` and `b = b₀.drop j`, returns a script that turns `a` into `b` and costs `ed a b`.
Used in Part 6.

**R16 · `refine ⟨.rule h, ?_⟩`** changes the **goal**: the rule, applied to a shorter derivation, proves the first
half; the second half is left. `exact ⟨.rule h, by …⟩` proves both at once. Lean finds the relation's name from
the goal, so `.up` is `Stair.up`. Placeholders: `(s : List Bool) (n : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `h : Stair s n ⊢ Stair (true :: s) (n + 1) ∧ G` | `h : Stair s n ⊢ G` |

**R17 · `have h' := congrArg f h`** changes the **context**: it applies `f` to both sides of the equation `h`.
Useful functions here: `List.length`, `List.tail` (the list without its first element). Placeholders:
`{α β : Type} (f : α → β) (a b : α)`.

| Before | After |
|---|---|
| `h : a = b ⊢ G` | `h : a = b, h' : f a = f b ⊢ G` |

**R18 · `List.length_drop`, `List.tail_drop`** change the **goal**: `(l.drop i).length = l.length - i` and
`(l.drop i).tail = l.drop (i + 1)`. Use them `at h'`; `simp` applies both by itself. Placeholders:
`{α : Type} (l : List α) (i : Nat)`.

| Before | After the first | After the second |
|---|---|---|
| `⊢ P (List.drop i l).length (List.drop i l).tail` | `⊢ P (l.length - i) (List.drop i l).tail` | `⊢ P (l.length - i) (List.drop (i + 1) l)` |

**R19 · `fun_induction f a i with | case1 … => …`** changes the **goal list**: one goal per branch of `f`, in the
order of the definition, with the call replaced by the result of that branch. The context has the tests that lead
to the branch and `ih` for its recursive call. A hypothesis about the arguments, such as `hi`, takes their new
shape, and becomes a premise of `ih`. Placeholders: `(A : Array Nat) (l : List Nat) (i : Nat)`.

| Before | After, the branch `case3` |
|---|---|
| `hi : l.length + i ≤ A.size ⊢ Q l i (marks A l i)` | `h : ¬A[i]! = x, ih : l.length + (i + 1) ≤ A.size → Q l (i + 1) (marks A l (i + 1)), hi : (x :: l).length + i ≤ A.size ⊢ Q (x :: l) i (false :: marks A l (i + 1))` |

**R20 · `rw [H i hi, ← e] at h`** changes the **context**: `H i hi` replaces the cell `A[i]!` by its meaning, and
`← e` gives a long term its short name back. Several cells need several `H _ _ …`. Placeholders:
`(A : Array Nat) (l₀ l : List Nat) (i n k : Nat)`, `H : ∀ i, i ≤ n → A[i]! = (l₀.drop i).sum`.

| Before | After `rw [H i hi] at h` | After `rw [← e] at h` |
|---|---|---|
| `e : l = List.drop i l₀, h : A[i]! = k ⊢ G` | `h : (List.drop i l₀).sum = k ⊢ G` | `h : l.sum = k ⊢ G` |

**R21 · `obtain ⟨rfl, h⟩ := h`** changes the **context and the goal**: it takes `y = x ∧ A` apart, uses the
equation to replace `x` by `y` everywhere, and keeps `h : A`. Placeholders: `(x y : Nat) (A : Prop)`.

| Before | After |
|---|---|
| `h : y = x ∧ A ⊢ P y x` | `h : A ⊢ P y y` |

**R22 · `by_cases hc : c`**, then **`simp only [hc, if_true, true_and] at h ⊢`** change the **goal list**, then the
**context and the goal**: every test on `c` is decided. In the goal with `hc : ¬c`, use `if_false` instead.
When `c` is an equation `x = y`, the step also writes `y` for `x`, so list every hypothesis about `x` after `at`.
Placeholders: `(c A : Prop) [Decidable c] (a b : Nat) (P : Nat → Prop)`; in the last row
`(f : Nat → Nat) (x y k : Nat)`.

| Step | Before | After |
|---|---|---|
| `by_cases hc : c` | `⊢ P (if c then a else b)` | `hc : c ⊢ P (if c then a else b)`, `hc : ¬c ⊢ P (if c then a else b)` |
| `simp only …`, first goal | `h : ¬(c ∧ A), hc : c ⊢ P (if c then a else b)` | `h : ¬A ⊢ P a` |
| `simp only [hc, if_true]` in `e` and the goal | `e : k = f x, hc : x = y ⊢ (if x = y then f x + 1 else 0) = k + 1` | `e : k = f y ⊢ f y + 1 = k + 1` |

**W4.** The last branch of a chain of tests: `m` is the least of three numbers, and it is neither of the first
two. `omega` (R2) closes it from `hm : m = min a (min b c)`, `h1 : ¬m = a`, `h2 : ¬m = b`:

```lean-goal
⊢ c = m
```

---

## Part 6 · `editScript_valid`

Statement: the returned script turns `a` into `b`, and costs the returned number.

**R23 · `simp only [d]`** changes the **goal**: the definition `d` is unfolded, its `let` is filled in, and `.1`
and `.2` (printed `.fst`, `.snd`) pick their part of the pair. Placeholders:
`(l : List Nat) (P : Nat → List Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P (both l).fst (both l).snd` | `⊢ P (sums l).length (sums l)` |

**R24 · `have h := L _ l (F l)`** changes the **context**: lemma `L` speaks about any array `A` with a certain
property, and `F l` proves that property for one array. Lean finds the `_` from the type of `F l`.
`(Nat.zero_le _)` proves `0 ≤ n`. Placeholders: `(Q : Array Nat → Prop) (l : List Nat)`.

| Before | After |
|---|---|
| `⊢ G` | `h : Q (sums l).toArray ⊢ G` |

---

## Part 7 · `editScript_optimal`

Statement: every script `ops` that turns `a` into `b` costs at least the returned number. It needs no new entry:
Part 4 at cell (0, 0) with R23, then Part 2.

---

## Traps

- **`ed` does not compute.** It is defined by recursion on `a.length + b.length` (`termination_by`), and for such
  functions `rfl` and `decide` fail: `ed [x] [] = 1` is not closed by `rfl`. Unfold with R1 or R6.
- **`rw [cost]` on `.ins c :: ops`** leaves a second goal `Op.ins c = Op.keep → False`, because the last clause of
  `cost` is a catch-all. `simp only [cost]` proves it for you (R6).
- **`sub c` on an equal letter** is a legal step, and it costs 1. In the case `sub` of `lower` the test `x = c`
  is therefore open; `omega` alone fails on the `if`, so `split` first (R5).
- **Without `generalizing j`**, `ih` is `j ≤ b.length → …` for the one `j` of the goal, and does not fit the
  smaller position (R8).
- **`nextRow` stays folded** as long as the second cell of the row below is not visible: `row a b` must become
  `ed a (z :: b) :: row a b`. That is why `b` is split a second time.
- **`rw [ed]` with several calls in the goal** may unfold another one than you mean. In `nextRow_eq`, after
  `simp only [nextRow, ih]`, it unfolds `ed (x :: a) (z :: b)` and leaves the new cell `ed (x :: a) (y :: z :: b)`
  folded. `simp only [nextRow, ih, ed]` unfolds both (R1, R6).
- **`simp only [hc, …]` with `hc : x = y`** turns `x` into `y` only where you list it. In case6, if the cost
  equation from `ih` is still a hypothesis at that point, it keeps `ed (x :: a) b` while the goal has
  `ed (y :: a) b`, and `omega` fails. Rewrite the goal with it before the split, or add it after `at` (R22).
- **`(a.map fun _ => .del)` under `cost`** in a lemma of your own fails with "don't know how to synthesize implicit
  argument": `del` holds no letter, so Lean cannot guess the type. Write `(.del : Op β)`.
- **`rw [h0]` before unfolding `editScript`** fails with "Did not find an occurrence of the pattern": the cell is
  hidden inside the definition (R23).
- **`rw [hT] at h` without arguments** rewrites the first cell only, and adds the two bounds as new goals. Give
  the positions and the bounds: `hT i j hi hj` (R20).
- **A helper lemma that does not compare letters** gets the warning "automatically included section variable(s)
  unused", because the file declares `[DecidableEq α]` for all its theorems. It is only a warning. State the lemma
  for its own `{β : Type}` to avoid it.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold one call of a recursive function | `rw [f]`; several calls: `simp only [f]` | R1, R6 |
| inequality with `min` | `omega` | R2 |
| one case per edit step | `induction h with \| nil => … \| keep h ih => …` | R3 |
| decide an `if` with a known test | `rw [if_pos h]` | R4 |
| both answers of a test | `split <;> …` | R5 |
| unfold where the clause shows | `simp only [f]`, also in `ih` | R6, R7 |
| `ih` for every position | `induction l generalizing i with` | R8 |
| the position in the empty list is 0 | `obtain rfl : i = 0 := by simpa using hi` | R9 |
| position 0 / `i + 1` of `x :: l` | `simp`, or `rw [List.getElem?_cons_succ]` | R10 |
| `(x :: l).drop (i + 1)` | `simp`, or `rw [List.drop_succ_cons]` | R11 |
| decide a `match` on a value | `cases hT : e with …`, then `simp only [f, hT]` | R12 |
| `(y :: l)[0]? = some x` into `y = x` | `obtain rfl : y = x := by simpa using h` | R13 |
| `[i]!` from facts about `[i]?` | `simp [h1, h2]` | R14, R15 |
| a longer derivation | `exact ⟨.rule h, …⟩` | R16 |
| length or tail of both sides | `have h' := congrArg List.length h` | R17, R18 |
| one goal per branch of the walk | `fun_induction f a i with \| case1 … => …` | R19 |
| cells in a test into their meaning | `rw [H i hi, ← e] at h` | R20 |
| use `x = y` out of an `∧` | `obtain ⟨rfl, h⟩ := h` | R21 |
| decide all tests on `c` | `by_cases hc : c`, then `simp only [hc, …]` in the goal and in every `h` that needs it | R22 |
| see through a `let` and a pair | `simp only [d]` | R23 |
| a lemma for the table that a fact is about | `have h := L _ a (F a)` | R24 |
