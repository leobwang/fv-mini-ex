# H241 · Union-find with ranks and path compression: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: `intro`, `exact`, `apply`, `rw`, `simp`, `omega`, `induction`,
`fun x => …`). No Mathlib: this is a core-Lean problem.
**New here:** a structure whose fields are arrays, a predicate with named clauses (`structure … : Prop`), a ghost
function `rep` that occurs only in statements, `set!` and what a cell holds after it, a recursion with fuel, an
induction that carries the path walked so far, `List.Nodup` with a pigeonhole argument, and a new ghost function
as the witness of `∃`.

The guide never touches the exercise's functions. It works on `down`, which halves a number and writes a table on
the way back, and on `Meter`, two arrays with a predicate `Ok`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Nat → Prop`, for example). The step changes only the part inside `P (…)`.
- Placeholders are written as Lean binders.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `a[k]!` | the value in cell `k` of `a`, or `default` (for `Nat`: `0`) when `k` is not a position of `a` |
| `a.set! i v` | `a` with `v` in cell `i`; `a` itself if `i` is not a position |
| `a.setIfInBounds i v` | the same array as `a.set! i v`. `simp` writes `set!` this way (R2) |
| `q.fst`, `q.snd` | the two parts of a pair. You may write `q.1`, `q.2` |
| `have r := e; …` inside a goal | a `let` of an unfolded function: `r` stands for `e` (R12 removes it) |
| `{ parent := p, rank := u.rank }` | a forest given by its fields. `{ u with parent := p }` is printed this way |
| `{ parent := p, rank := r }.parent` | just `p`. `simp only` reduces it |
| `rep x` | the representative of `x`: the root of its tree. A ghost function; no program computes it |
| `Valid u rep` | seven clauses; `hv.rank_lt x hx` is the clause `rank_lt` at the element `x` |
| `Joined n s t a b` | on `0, …, n - 1`, the classes of `t` are those of `s`, with the classes of `a` and `b` made one |
| `l.Nodup` | the list `l` has no duplicates |
| `¬a ∈ l` | `a ∉ l`; the infoview prints it this way |
| `h✝`, `ih1✝` | names that Lean made and you cannot type. Name them with `next h => …` (R11) or in the `with` lines (R9) |

---

## Part 1 · `find_spec` (milestones `nodup_length_le`, `set_rep_valid`, `climb_spec`)

Statement: for a valid forest and an element `x`, `find` returns `rep x`; the new forest is valid for **the same**
`rep`; the parent of `x` is now `rep x`; and the number of elements is the same.
`climb` stops when its fuel is 0, even if it is not at a root. So you must show that `u.parent.size` steps are enough.
Ranks grow along the way up, so the nodes of the path are distinct, and there are only `u.parent.size` numbers
below `u.parent.size`.

### Arrays and predicates about them

**R1 · `grind` on `set!`** **closes** a goal about one cell of `xs.set! i v`. State the general fact, one equation with
an `if` for every cell, as your own lemma `get_set`; `grind` proves it too.
Placeholders: `(xs : Array Nat) (i j v : Nat)`.

| Before | After |
|---|---|
| `hi : i < xs.size ⊢ (xs.set! i v)[i]! = v` | closed |
| `hj : j ≠ i ⊢ (xs.set! i v)[j]! = xs[j]!` | closed |

**R2 · `simp`, `simp [h]`** changes the **goal**: `simp` knows that `set!` keeps the size. With `h` in the list it
also decides an `if` and uses the equation `h`. It does not work out a cell: there it only writes `set!` as
`setIfInBounds` (see Traps). Placeholders: `(xs : Array Nat) (i j v k a b : Nat)`.

| Before | After |
|---|---|
| `⊢ P (xs.set! i v).size` | `⊢ P xs.size` |
| `⊢ P (xs.set! i v)[j]!` | `⊢ P (xs.setIfInBounds i v)[j]!` |
| `h : k = i, hab : a ≠ b ⊢ (if k = i then a else b) = if a = b then 0 else a` | closed by `simp [h, hab]` |

**R3 · `have G := fun j => lemma … j …`** changes the **context**: `G` is the lemma with its fixed arguments and its
premise filled in, for every `j`. `rw [G]`, `simp only [G]` and `grind` can then use it for any cell.
Placeholders: `(f g : Nat → Nat)` for "new cell" and "old cell", and a lemma `cell : ∀ i j, i < n → f j = g j`.

| Before | After `have G := fun j => cell i j hi` | After `rw [G]` |
|---|---|---|
| `hi : i < n ⊢ P (f k)` | `G : ∀ (j : Nat), f j = g j ⊢ P (f k)` | `⊢ P (g k)` |

**R4 · `obtain ⟨h1, h2, h3⟩ := hv`** changes the **context**: a conjunction, or a structure in `Prop`, becomes its
parts. `_` drops a part. It also takes a term: `obtain ⟨h1, _, h3⟩ := lemma a b`.
Placeholders: `(m : Meter) (top : Nat → Nat)`.

| Before | After |
|---|---|
| `hv : Ok m top ⊢ G` | `h1 : m.lim.size = m.val.size, h2 : ∀ (i : Nat), i < m.val.size → m.val[i]! ≤ m.lim[i]!, h3 : ∀ (i : Nat), i < m.val.size → m.lim[i]! ≤ top i ⊢ G` |

**R5 · `hv.val_le x hx`** changes the **context**: one clause of the structure, at the element `x`. The last argument
is the bound on `x`. Placeholders: `(m : Meter) (top : Nat → Nat) (x : Nat)`.

| Before | After `have h := hv.val_le x hx` |
|---|---|
| `hv : Ok m top, hx : x < m.val.size ⊢ G` | `h : m.val[x]! ≤ m.lim[x]! ⊢ G` |

**R6 · `constructor`** changes the **goal list**: one goal per clause of the structure, named after the clauses.
Placeholders: `(m : Meter) (top : Nat → Nat)`.

| Before | After |
|---|---|
| `⊢ Ok m top` | len: `⊢ m.lim.size = m.val.size` |
| | val_le: `⊢ ∀ (i : Nat), i < m.val.size → m.val[i]! ≤ m.lim[i]!` |
| | lim_le: `⊢ ∀ (i : Nat), i < m.val.size → m.lim[i]! ≤ top i` |

**R7 · `grind`** **closes** the goal. It uses the `∀` facts of the context at the terms it sees, splits each `if`, and
combines equalities with arithmetic. `t1 <;> grind` runs it on every goal that `t1` leaves.
Placeholders: `(s f g : Nat → Nat) (x y a b n i k v : Nat)`.

| Before | After |
|---|---|
| `h : s x = s a, hy : s y = s b ⊢ (if s x = s b then s a else s x) = if s y = s b then s a else s y` | closed |
| `G : ∀ (j : Nat), f j = if j = i then v else g j, hv : v ≤ 9, hg : ∀ (j : Nat), j < n → g j ≤ 9, hk : k < n ⊢ f k ≤ 9` | closed |

**W3** (in the guide) writes one cell of a `Meter` and shows that `Ok` survives: R4, R3, R2, then
`constructor <;> grind` (R6, R7), and once more by hand. By hand, the clause `val_le` looks like this:

```lean-goal
⊢ (if i = x then v else m.val[i]!) ≤ m.lim[i]!
```

### Recursion with fuel

**R8 · `fun_induction f x y z`** changes the **goal list**: one goal per branch of `f`, with an induction hypothesis
for the recursive call. Placeholders: `(f : Nat) (t : Array Nat) (k : Nat)`.

| Before | After |
|---|---|
| `⊢ (down f t k).snd.size = t.size` | case1 and case2, no call: `⊢ (0, t✝).snd.size = t✝.size` |
| | case3: `ih1✝ : (down f✝ t✝ (k✝ / 2)).snd.size = t✝.size ⊢ (q✝.fst + 1, q✝.snd.set! k✝ q✝.fst).snd.size = t✝.size` |

**R9 · `induction f generalizing x with`** changes the **goal list**: `zero` and `succ`. In `succ`, `ih` holds for every
`x`, and a hypothesis about `x` becomes a premise of `ih`. You need that when the recursive call gets another `x`.
Several names are allowed: `generalizing x path`. Placeholders: `(Q : Nat → Nat → Prop) (f x : Nat)`.

| Before | After |
|---|---|
| `h : 0 < x ⊢ Q f x` | zero: `h : 0 < x ⊢ Q 0 x` |
| | succ: `a✝ : ∀ (x : Nat), 0 < x → Q n✝ x, h : 0 < x ⊢ Q (n✝ + 1) x` |

Write `| succ f ih => …` to name the number and the induction hypothesis.

**R10 · `unfold f`** changes the **goal**: a function with the argument `f + 1` becomes the body of that case; a
definition becomes its body. Placeholders: `(f k : Nat) (t : Array Nat)`.

| Before | After |
|---|---|
| `⊢ P (down (f + 1) t k)` | `⊢ P (if k = 0 then (0, t) else have q := down f t (k / 2); (q.fst + 1, q.snd.set! k q.fst))` |

**R11 · `split`** changes the **goal list**: one goal per branch of the first `if`, with its condition as a new
hypothesis. `next h => …` names it. Placeholders: `(c : Prop) [Decidable c] (x y : Nat)` (`[Decidable c]`: Lean can
compute whether `c` holds, as it can for `=` and `<` on `Nat`).

| Before | After |
|---|---|
| `⊢ P (if c then x else y)` | `h✝ : c ⊢ P x`, `h✝ : ¬c ⊢ P y` |

**R12 · `simp only [h]`** changes the **goal**: with `h : a = b`, **every** `a` becomes `b`. It also reduces `let`s,
`(x, y).fst` and field projections, and turns `b = b` into `True`. `simp only` without a list only reduces.
Placeholders: `(q : Nat × Nat) (b n : Nat)`.

| Before | After |
|---|---|
| `h : q.fst = b ⊢ P (q.fst, 7).fst (q.fst + q.snd)` | `⊢ P b (b + q.snd)` |
| `⊢ let r := (n, 7); P r.fst` | `⊢ P n` |

**R13 · `refine ⟨trivial, by omega, ?_⟩`** changes the **goal list**: it proves the easy parts at once and keeps the
others. `trivial` proves `True`. Placeholders: `(a b : Nat) (Q : Prop)`.

| Before | After |
|---|---|
| `h : a < b ⊢ True ∧ a ≤ b ∧ Q` | `⊢ Q` |

**R14 · `rw [if_neg h]`, `rw [if_pos h]`** change the **goal**: an `if` becomes its `else` branch (`h` proves the
negation) or its `then` branch (`h` proves the condition; `rfl` proves `i = i`). Placeholders: `(i j x y : Nat)`.

| Before | After |
|---|---|
| `hj : ¬j = i ⊢ P (if j = i then x else y)` | `⊢ P y` |
| `⊢ P (if i = i then x else y)` | `⊢ P x` |

**W1** (in the guide) proves `(down f t k).1 ≤ f` with R9, R10, R11 and R12.

### Cases, arithmetic, order

**R16 · `by_cases h : p`** changes the **goal list**: one goal with `h : p`, one with `h : ¬p`.
Placeholders: `(i b : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : i = b ⊢ G`, `h : ¬i = b ⊢ G` |

**R17 · `omega`** **closes** a goal of linear arithmetic over `Nat`. Cells such as `r[x]!` and lengths count as unknown
numbers. If the hypotheses contradict each other, it closes any goal.
Placeholders: `(l : List Nat) (r : Array Nat) (n x y p : Nat)`.

| Before | After |
|---|---|
| `h1 : l.length ≤ n, hf : n < 0 + l.length ⊢ G` | closed |
| `h1 : r[y]! ≤ r[x]!, h2 : r[x]! < r[p]! ⊢ r[y]! ≤ r[p]!` | closed |

**R25 · small terms for premises** **close** the goal. Placeholders: `(a b x y z : Nat) (r : Array Nat)`.

| Before | After |
|---|---|
| `hab : a ≠ b ⊢ b ≠ a` | closed by `exact hab.symm` |
| `⊢ x ≤ x` | closed by `exact Nat.le_refl _` |
| `h1 : x < y, h2 : y ≤ z ⊢ x < z` | closed by `exact Nat.lt_of_lt_of_le h1 h2` |
| `⊢ ∀ (i : Nat), i ≠ a → r[i]! = r[i]!` | closed by `exact fun _ _ => rfl` |

### Lists without duplicates

**R18 · `List.nodup_cons`** changes the **goal**. Statement: `(a :: l).Nodup ↔ a ∉ l ∧ l.Nodup`; `.2` goes from right
to left, so `List.nodup_cons.2 ⟨h1, h2⟩` proves the left side. With it go `List.mem_cons_self` and
`List.length_cons : (a :: l).length = l.length + 1`. Placeholders: `(a n : Nat) (l : List Nat)`.

| Before | After |
|---|---|
| `⊢ (a :: l).Nodup` | `⊢ ¬a ∈ l ∧ l.Nodup` after `apply List.nodup_cons.2` |
| `⊢ a ∈ a :: l` | closed by `exact List.mem_cons_self` |
| `⊢ n < (a :: l).length` | `⊢ n < l.length + 1` after `rw [List.length_cons]` |

**R19 · `intro`** changes the **goal and the context**: the premise of `A → B`, or the variable of `∀ x, …`, goes to the
context. `a ∉ l` means `a ∈ l → False`, and `a ≠ b` means `a = b → False`, so `intro` works on them too.
Placeholders: `(a : Nat) (l : List Nat)`.

| Before | After `intro hm` |
|---|---|
| `⊢ ¬a ∈ l` | `hm : a ∈ l ⊢ False` |

**R20 · `rcases List.mem_cons.1 hy with e | hy`** changes the **goal list**. Statement:
`y ∈ a :: l ↔ y = a ∨ y ∈ l`; `.1` goes from left to right, and `rcases` gives one goal per side of `∨`. For a list
with one element use `List.mem_singleton`. Placeholders: `(y a : Nat) (l : List Nat)`.

| Before | After |
|---|---|
| `hy : y ∈ a :: l ⊢ G` | `e : y = a ⊢ G`, `hy : y ∈ l ⊢ G` |
| `hy : y ∈ [a] ⊢ G` | `e : y = a ⊢ G` after `have e := List.mem_singleton.1 hy` |

**W2** (in the guide) extends a path by a node of larger weight, with R19, R20, R18 and R17.

**R21 · `l.erase n`** is `l` without the first `n`. If `l` has no duplicates (`hl : l.Nodup`), then neither has
`l.erase n`, and `hl.mem_erase_iff : x ∈ l.erase n ↔ x ≠ n ∧ x ∈ l`. `grind` knows how the length changes.
Placeholders: `(l : List Nat) (n x : Nat)`.

| Before | After |
|---|---|
| `hl : l.Nodup ⊢ (l.erase n).Nodup` | closed by `exact hl.erase n` |
| `hx : x ∈ l.erase n ⊢ G` | `h : x ≠ n ∧ x ∈ l ⊢ G` after `have h := hl.mem_erase_iff.1 hx` |
| `⊢ l.length ≤ (l.erase n).length + 1` | closed by `grind` |

**R22 · `cases l with | nil => … | cons a l => …`** changes the **goal list**: the empty list, and a first element with
the rest. `absurd h hn` proves any goal from `h : p` and `hn : ¬p`. Placeholders: `(Q : List Nat → Prop) (a : Nat)`.

| Before | After |
|---|---|
| `⊢ Q l` | nil: `⊢ Q []`, cons: `⊢ Q (head✝ :: tail✝)` |
| `h : a < 0 ⊢ G` | closed by `exact absurd h (by omega)` |

### Fitting a fact to a milestone

**R27 · `simpa only [hz] using hx`** **closes** the goal: it rewrites `hx` and the goal with `hz`, reduces projections,
and compares the two. Use it for a bound that speaks of the size of a new array.
Placeholders: `(m : Meter) (a : Array Nat) (x : Nat)`.

| Before | After |
|---|---|
| `hz : a.size = m.val.size, hx : x < m.val.size ⊢ x < { val := a, lim := m.lim }.val.size` | closed |

---

## Part 2 · `union_size`

Statement: `(union u a b).parent.size = u.parent.size`, for every `u`, valid or not. It needs no new entry: `climb_size`
for the two calls of `find` (R3 turns it into a fact about every forest), then `unfold` (R10), `simp only` (R12) and
one goal per branch of `link` (R11), closed by `simp` with that fact (R2).

---

## Part 3 · `union_spec` (milestones `hang_valid`, `link_spec`)

Statement: for a valid forest there is a new ghost function `rep'` for which the result of `union u a b` is valid, and
`rep'` joins the classes of `a` and `b` and changes no other class. `hang_valid` is the case of one new link between
two roots; `link_spec` chooses the direction by rank.

**R15 · `rw [e] at h`** changes the **context**: it rewrites the hypothesis `h`. `rwa [e] at h` does the same and then
closes the goal with `h`. Placeholders: `(f s : Nat → Nat) (a : Nat)`.

| Before | After |
|---|---|
| `e : s a = a, h : f (s a) = s a ⊢ f a = a` | `h : f a = a ⊢ f a = a` |

**R23 · `rw [← e] at hx ⊢`** changes the **context and the goal**: with `e : m = n`, every `n` becomes `m`, in `hx` and
in the goal. Use it when the facts speak of the old forest and the lemma of the new one.
Placeholders: `(m n x : Nat)`.

| Before | After |
|---|---|
| `e : m = n, hx : x < n ⊢ P n` | `hx : x < m ⊢ P m` |

**R24 · `all_goals` with a block** changes the **goal list**: the indented block runs on every goal that is left.
Placeholders: `(A B : Nat → Prop)`.

| Before | After `all_goals` with the lines `intro i hi` |
|---|---|
| `⊢ ∀ (i : Nat), i < 5 → A i`, `⊢ ∀ (i : Nat), i < 5 → B i` | `hi : i < 5 ⊢ A i`, `hi : i < 5 ⊢ B i` |

**R26 · `refine ⟨_, h, ?_⟩`** changes the **goal**: for `∃ t, A t ∧ B t`, Lean reads the witness `t` off the type of `h`.
The conclusion of `hang_valid` contains the new ghost function, so you do not have to write it again.
Placeholders: `(A B : (Nat → Nat) → Prop) (s : Nat → Nat)`.

| Before | After |
|---|---|
| `h : A fun x => s x + 1 ⊢ ∃ t, A t ∧ B t` | `⊢ B fun x => s x + 1` |

**W4** (in the guide) writes a witness by hand, a ghost function that renames one class:

```lean-goal
⊢ ∃ t, ∀ (x : Nat), t x = 0 ↔ s x = 0 ∨ s x = 5
⊢ (fun x => if s x = 5 then 0 else s x) x = 0 ↔ s x = 0 ∨ s x = 5
```

---

## Traps

- Do not run `simp` on a goal about a cell of `a.set! i v`. It writes `setIfInBounds` for `set!`, and then `rw [G]` and
  `simp only [G]` no longer find the cell, because `get_set` is stated with `set!`. Rewrite with `G` first (R3), then
  use `simp`. If it has already happened, `grind` still closes such a goal (R1), and so does `exact get_set …` when
  the goal is the whole equation.
- `constructor <;> grind` proves `set_rep_valid` only with `G` in the context (R3). Without it, Lean stops at the
  heartbeat limit. For `hang_valid` it stops there even with `G`: split on `i = b` by hand (R16).
- Without `path` in `generalizing x path` (R9), `ih` speaks of the old path only. The error at `ih … (… :: path)` is
  "Application type mismatch".
- The fuel alone proves nothing. `climb 0 p x` returns `x`, which need not be a root. The path is what makes the
  case with fuel 0 impossible.
- After `unfold climb` the recursive call occurs several times behind a `have r := …`. `rw [i1]` rewrites it only in the
  first conjunct; `simp only [i1]` removes the `have` and rewrites every copy (R12).
- `hxs : x < u.parent.size` does not fit where a bound on the compressed array is asked: the error is "Application type
  mismatch". Give the size lemma and use R27.
- The same error in `union_spec` means that ha, hb still speak of the old forest: `rw [← a4] at ha hb ⊢` after the first
  `find_spec`, `rw [← b4] at ha hb ⊢` after the second (R23).
- `rep` must stay the same through `find`. If you look for a new `rep` there, you are proving another theorem; only
  `link` changes it.
- In `hang_valid`, the class of `b` changes its representative, not only `b` itself. The test in the new ghost function is
  `rep x = b`, not `x = b`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| cell of `a.set! i v` | your lemma `get_set`, by `grind` | R1 |
| size of `a.set! i v`, simple `if`s | `simp`, `simp [h, …]` | R2 |
| a lemma for every cell, premise done | `have G := fun j => get_set u.parent b a j hb` | R3 |
| take `Valid` or a conjunction apart | `obtain ⟨h1, h2, …⟩ := h` | R4 |
| one clause at one element | `hv.rank_lt x hx` | R5 |
| prove `Valid` | `constructor`, one goal per clause | R6 |
| `if`s and `∀` facts | `grind`, `constructor <;> grind` | R7 |
| induction along a function | `fun_induction climb f p x <;> grind` | R8 |
| induction on the fuel | `induction f generalizing x path with` | R9 |
| one step of `climb`, body of `link` | `unfold climb` | R10 |
| one goal per branch | `split`, then `· next h => …` | R11 |
| rewrite every copy, remove `let`s | `simp only [i1]` | R12 |
| close easy parts of `∧` | `refine ⟨trivial, by omega, ?_, ?_⟩` | R13 |
| choose a branch of an `if` | `rw [if_pos rfl]`, `rw [if_neg h]` | R14 |
| rewrite a hypothesis, then finish | `rwa [ra] at h` | R15 |
| two cases on a fact | `by_cases h : i = b` | R16 |
| ranks, lengths, contradictions | `omega` | R17 |
| a longer path without duplicates | `List.nodup_cons.2 ⟨hnew, hn⟩` | R18 |
| prove `∉` or `≠` | `intro hm` | R19 |
| cases on `y ∈ a :: l`, `y ∈ [a]` | `rcases List.mem_cons.1 hy with e \| hy`, `List.mem_singleton.1 hy` | R20 |
| remove `n` from a list | `hl.erase n`, `hl.mem_erase_iff.1 hx` | R21 |
| empty list or not | `cases l with \| nil => … \| cons a l => …` | R22 |
| move facts and the goal to the new size | `rw [← a4] at ha hb`, `rw [← a4]` | R23 |
| the same first steps on every goal | `all_goals` and an indented block | R24 |
| premises of a milestone | `Ne.symm h`, `Nat.le_refl _`, `fun _ _ => rfl` | R25 |
| `∃ rep', …` from a milestone | `exact ⟨_, hang_valid …, J1⟩` | R26 |
| a bound for a new array | `by simpa only [hz] using hxs` | R27 |
