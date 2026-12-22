# H239 · BFS computes shortest distances: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** reading an array after a write, counting array
cells with `Array.countP`, `List.Pairwise` for the order of a queue, a loop limited by fuel, and an invariant
that you state yourself. Everything is core Lean; there is no Mathlib.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Several states in one cell are several goals, in the order in which Lean lists them.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `g[u]!` | the target list of vertex `u`; the empty list if `u` is not a vertex |
| `dist[v]!` | cell `v` of `dist`: `none` or `some d`; also `none` if `v` is outside the array |
| `xs[i]` | cell `i`, where Lean has a proof of `i < xs.size` |
| `xs.set! i x` | `xs` with `x` written into cell `i`; `xs` itself if `i` is outside |
| `o.getD 0` | the number in `o : Option Nat`, or `0` if `o` is `none` |
| `Array.size g` | `g.size`, printed this way because `Graph` is an abbreviation |
| `Array.countP (fun x => decide (x = none)) dist` | the number of cells of `dist` that are `none`, which is `unset dist` |
| `decide p` | the truth value (`Bool`) of the proposition `p` |
| `List.Pairwise R q` | `R a b` whenever `a` stands before `b` in `q` |
| `Edge g u v` | there is an edge from `u` to `v`; by definition `v ∈ g[u]!`, so a proof of one is a proof of the other |
| `WF g` | every target of an edge is a vertex; for `hw : WF g` and `he : Edge g u v`, `hw u v he : v < g.size` |
| `Walk g s v k` | there is a walk with `k` edges from `s` to `v`; `.nil` has no edge, `.snoc p he` adds the edge `he` at the end of `p` |
| `Mid g s D q dist` | your invariant (Part 2) for the queue `q` and the array `dist`; `D` is the distance of the vertex in service |
| `Closed g dist u` | `u` is finished: every target of `u` has a distance, at most one more than that of `u` |
| `(q, dist)` | a pair; `visit` returns one, `(q', dist')` |
| `h✝` | a hypothesis without a usable name; name it with `next h => …` or `case … h => …` |

---

## Part 1 · `unset_set` (milestone 1)

Statement: writing `some d` into a cell that was `none` lowers the number of unset cells by exactly 1. It is
stated as `unset (new) + 1 = unset (old)`, so there is no subtraction in it.

**R8 · `simpa [hi] using h`** **closes** the goal: it simplifies `h` and the goal the same way and compares them.
With the bound `hi`, `simp` turns `xs[i]!` into `xs[i]`. Placeholders:
`(xs : Array (Option Nat)) (i : Nat) (hi : i < xs.size)`.

| Before | After |
|---|---|
| `h : xs[i]! = none ⊢ xs[i] = none` | no goal |

**R9 · from `set!` to `set`** changes the **goal**. `set!` is another name for `setIfInBounds`, and that is an `if`
on the bound; `dif_pos hi` picks its `then` branch. Placeholders:
`(xs : Array (Option Nat)) (i : Nat) (x : Option Nat) (hi : i < xs.size)`.

| Step | Goal after it |
|---|---|
| (start) | `⊢ P (xs.set! i x)` |
| `rw [Array.set!_eq_setIfInBounds]` | `⊢ P (xs.setIfInBounds i x)` |
| `rw [Array.setIfInBounds]` | `⊢ P (if h : i < xs.size then xs.set i x h else xs)` |
| `rw [dif_pos hi]` | `⊢ P (xs.set i x hi)` |

**R10 · `rw [Array.countP_set]`** changes the **goal**: the count after a write is the old count, minus 1 if the
old cell was counted, plus 1 if the new value is. Placeholders:
`(xs : Array Nat) (p : Nat → Bool) (i x : Nat) (hi : i < xs.size)`.

| Before | After |
|---|---|
| `⊢ P (Array.countP p (xs.set i x hi))` | `⊢ P ((Array.countP p xs - if p xs[i] = true then 1 else 0) + if p x = true then 1 else 0)` |

**R11 · `rw [Array.countP_pos_iff]`** changes the **goal**: a count is positive when some element satisfies `p`.
Give the element with `⟨xs[i], Array.getElem_mem hi, …⟩`. Placeholders: as in R10.

| Before | After |
|---|---|
| `⊢ 0 < Array.countP p xs` | `⊢ ∃ a, a ∈ xs ∧ p a = true` |

**R13 · `omega`** **closes** linear arithmetic over `Nat` and `Int` and uses the hypotheses. Terms it does not
know, such as `unset dist`, count as unknown numbers. Placeholders: `(n a b c f : Nat)`.

| Before | After |
|---|---|
| `hpos : 0 < n ⊢ n - 1 + 1 = n` | no goal |
| `h1 : a + 1 + b ≤ f + 1, h2 : c = a + b ⊢ c ≤ f` | no goal |

**W1: a write that raises a count.** A lamp array `a`, where the lamp `i` is off. R8, R9, R10, then
`simp [ho']` evaluates the two `if`s and closes the goal. Before that `simp`:

```lean-goal
⊢ ((Array.countP (fun x => decide (x = true)) a - if decide (a[i] = true) = true then 1 else 0) + if decide (true = true) = true then 1 else 0) = Array.countP (fun x => decide (x = true)) a + 1
```

---

## Part 2 · `Mid` (milestone 2)

`Mid g s D q dist` is the invariant, a definition that you write. The SKELETON gives the roles of its five parts.
Test your version on the example of the GOAL: with source 0, the queue and its distances are
`[0]` (0); `[1, 2]` (1, 1); `[2, 3]` (1, 2); `[3]` (2); `[]`. So the queue holds at most two levels, in order.

A `def` with a conjunction as its body is opened by `obtain ⟨h1, …, h5⟩ := hm` (R14) and proved by
`refine ⟨?_, …, ?_⟩` (R37); no `unfold` is needed. To state the order of a list, use `List.Pairwise` (R21).

---

## Part 3 · `visit_spec` (milestone 3)

Statement: let `u` have a walk with `D` edges, and let `vs` be targets of `u`. Then `visit (D + 1) vs` keeps `Mid`;
keeps every stored distance; leaves every vertex of `vs` with a distance ≤ D + 1; removes nothing from the queue;
puts every newly discovered vertex into the queue; and keeps queue length + unset cells the same.

### Cells after a write

**R1 · `rw [Array.getElem!_set!_self xs i x hi]`** changes the **goal**: the cell just written holds the new value.
Placeholders: `(xs : Array (Option Nat)) (i : Nat) (x : Option Nat) (hi : i < xs.size)`.

| Before | After |
|---|---|
| `⊢ P (xs.set! i x)[i]!` | `⊢ P x` |

**R2 · `rw [Array.getElem!_set!_ne xs i j x hij]`** changes the **goal**: every other cell is as before. `i` is the
written cell and `j` the one you read. Placeholders: `(i j : Nat) (hij : i ≠ j)`.

| Before | After |
|---|---|
| `⊢ P (xs.set! i x)[j]!` | `⊢ P xs[j]!` |

**R3 · `by_cases h : p`** changes the **goal list**: one goal per answer. Use it for "is it the written cell?".

| Before | After |
|---|---|
| `⊢ G` | `h : p ⊢ G`, `h : ¬p ⊢ G` |

**R4 · `cases h`** on an equation between two `Option`s changes the **context**: from `some x = some y` it replaces
`y` by `x`. If the two sides can never be equal, as in `none = some d`, it **closes** the goal. It also works for
pairs, `(a, b) = (c, d)`.

| Before | After |
|---|---|
| `h : some x = some y, hp : P x ⊢ P y` | `hp : P x ⊢ P x` |
| `h : none = some d ⊢ G` | no goal |

**R5 · `rw [h1] at h2`** changes the **context**: it rewrites a hypothesis. Two facts about the same cell become an
equation between values, for R4. Placeholders: `(c : Option Nat) (d e : Nat)`.

| Before | After |
|---|---|
| `h1 : c = some d, h2 : c = some e ⊢ G` | `h2 : some d = some e ⊢ G` |

**R6 · `subst h`** changes the **context and the goal**: with `h : i = j` it replaces `j` by `i` everywhere.

| Before | After |
|---|---|
| `h : i = j, hp : P i ⊢ P j` | `hp : P i ⊢ P i` |

**R7 · `have keep := fun w => old v w hn`** changes the **context**: it adds a lemma with some arguments filled in.
Placeholders: `(old : ∀ v w, A v → f' w = f w) (hn : A v)`.

| Before | After |
|---|---|
| `hn : A v ⊢ P (f' w)` | `keep : ∀ (w : Nat), f' w = f w ⊢ P (f' w)` |

### Taking facts apart

**R14 · `obtain ⟨x, h1, h2⟩ := h`** changes the **context**: it splits `∃` and `∧`. Placeholders:
`(A B : Nat → Prop)`. To read one part without splitting: `∧` nests to the right, so the parts of
`h : A ∧ B ∧ C ∧ D` are `h.1`, `h.2.1`, `h.2.2.1` and `h.2.2.2`. This also works on `hm : Mid …`.

| Before | After |
|---|---|
| `h : ∃ x, A x ∧ B x ⊢ G` | `x : Nat, h1 : A x, h2 : B x ⊢ G` |

**R37 · `refine ⟨?_, ?_, ?_⟩`** changes the **goal list**: one goal per `?_`. You can write a proof of a part in
place of its `?_`. Placeholders: `(A B C : Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ B ∧ C` | `⊢ A`, `⊢ B`, `⊢ C` |

**R15 · `rcases h with h | h`** changes the **goal list**: one goal per side of `∨`. Placeholders: `(A B : Prop)`.
`rcases h with rfl | h` also substitutes when the left side is an equation.

| Before | After |
|---|---|
| `h : A ∨ B ⊢ G` | `h : A ⊢ G`, `h : B ⊢ G` |

**R16 · `right`** (or `left`) changes the **goal**: you choose the side to prove. As terms, write `.inr b` and `.inl a`.

| Before | After `right` |
|---|---|
| `⊢ A ∨ B` | `⊢ B` |

**R17 · `rw [Option.ne_none_iff_exists'] at h`** changes the **context**: a cell that is not `none` holds some
number. As a term: `Option.ne_none_iff_exists'.1 h`. Placeholders: `(o : Option Nat)`.

| Before | After |
|---|---|
| `h : o ≠ none ⊢ G` | `h : ∃ x, o = some x ⊢ G` |

The other direction **closes** its goal: `simp [hd]` proves `o ≠ none` from the value.

| Before | After `simp [hd]` |
|---|---|
| `hd : o = some d ⊢ o ≠ none` | no goal |

### The queue as a list

**R19 · `rw [List.mem_cons] at h`** changes the **context**. As a term: `List.mem_cons.1 h`, which is what `rcases`
takes. The other direction: `List.mem_cons_self : y ∈ y :: l`, and `List.mem_cons_of_mem y h` from `h : x ∈ l`.

| Before | After |
|---|---|
| `h : x ∈ y :: l ⊢ G` | `h : x = y ∨ x ∈ l ⊢ G` |

**R20 · `List.mem_append`, `List.mem_singleton`** change the **context**. The other direction:
`List.mem_append_left _ h`, `List.mem_append_right _ h`.

| Before | After `rw [List.mem_append] at h` | After `rw [List.mem_singleton] at h` |
|---|---|---|
| `h : x ∈ l ++ [y] ⊢ G` | `h : x ∈ l ∨ x ∈ [y] ⊢ G` | `h : x ∈ l ∨ x = y ⊢ G` |

**R22 · `rw [List.pairwise_append]`** changes the **goal**: the order of `l ++ m` is the order of `l`, the order of
`m`, and every element of `l` against every element of `m`. For `m = [y]` the middle part is
`List.pairwise_singleton _ _`. Placeholders: `(R : Nat → Nat → Prop) (l m : List Nat)`.

| Before | After |
|---|---|
| `⊢ List.Pairwise R (l ++ m)` | `⊢ List.Pairwise R l ∧ List.Pairwise R m ∧ ∀ (a : Nat), a ∈ l → ∀ (b : Nat), b ∈ m → R a b` |

**R23 · `apply List.Pairwise.imp_of_mem _ hR`** changes the **goal**: from an order `R` that you have to an order `S`
that you want, pair by pair. You may use that both elements are in the list, which you need here, because only
queue members are known to have a distance. Placeholders: `(R S : Nat → Nat → Prop)`.

| Before | After |
|---|---|
| `hR : List.Pairwise R l ⊢ List.Pairwise S l` | `⊢ ∀ {a b : Nat}, a ∈ l → b ∈ l → R a b → S a b` |

**R35 · lengths as sums** changes the **context** (or the goal). Do it before `omega`.

| Before | After | Lemma |
|---|---|---|
| `h : (l ++ [x]).length = n ⊢ G` | `h : l.length + [x].length = n ⊢ G` | `rw [List.length_append] at h` |
| `h : l.length + [x].length = n ⊢ G` | `h : l.length + 1 = n ⊢ G` | `rw [List.length_singleton] at h` |
| `h : (x :: l).length = n ⊢ G` | `h : l.length + 1 = n ⊢ G` | `rw [List.length_cons] at h` |

**W3** puts R22, R37 and R20 together: a sorted list stays sorted when a largest element joins the back. After R22, two
parts are known, and the third is:

```lean-goal
⊢ ∀ (a : Nat), a ∈ l → ∀ (b : Nat), b ∈ [x] → a ≤ b
```

### Induction on a recursion with a state

**R25 · `induction l generalizing a with`** changes the **goal list**: `nil` and `cons`. Because of `generalizing a`,
`ih` holds for every state, and a hypothesis about `a` is a premise of `ih`. For a number, such as the fuel, the
two goals are `zero` and `succ`. Placeholders: `(Q : Nat → Prop) (f : Nat → Nat → Nat)`.

| Before | After |
|---|---|
| `h : Q a ⊢ Q (List.foldl f a l)` | `⊢ Q (List.foldl f a [])`, `⊢ Q (List.foldl f a (head✝ :: tail✝))` |

In the second goal, the induction hypothesis is `∀ (a : Nat), Q a → Q (List.foldl f a tail✝)`. The names with `✝`
become your names in `| cons x l ih => …`.

**R26 · `unfold f at h`** changes the **context** (or the goal, without `at h`): one step of the recursion. `turnOn` is
the guide's example: it switches on the lamps of a list and counts them.

| Before | After |
|---|---|
| `h : turnOn (i :: is) (n, a) = r ⊢ G` | `h : (if a[i]! = false then turnOn is (n + 1, a.set! i true) else turnOn is (n, a)) = r ⊢ G` |

**R27 · `split at h`** changes the **goal list**: one goal per branch of the `if`. Name the condition with
`· next hc => …`. Without `at h` it splits an `if` in the goal. Placeholders: `(c : Prop) [Decidable c] (x y r : Nat)`;
`[Decidable c]` means Lean can test `c`, as it can for `dist[v]! = none`.

| Before | After |
|---|---|
| `h : (if c then x else y) = r ⊢ G` | `h✝ : c, h : x = r ⊢ G`, `h✝ : ¬c, h : y = r ⊢ G` |

**W2** is the whole pattern on `turnOn`: a lamp that is on stays on. R25, then R4 for `nil`; for `cons` R26, R27,
and `ih` at the new state.

---

## Part 4 · `loop_spec` (milestone 4)

Statement: start from `Mid`. Let every discovered vertex be in the queue or finished (`Closed`), and let the fuel be
at least queue length + unset cells. Then the loop ends with an empty queue: `Mid` holds with `[]`, and every
discovered vertex is finished.

**R24 · `rw [List.length_eq_zero_iff] at h`** changes the **context**. As a term: `List.length_eq_zero_iff.1 h`.

| Before | After |
|---|---|
| `h : l.length = 0 ⊢ G` | `h : l = [] ⊢ G` |

**R21 · `rw [List.pairwise_cons] at h`** changes the **context**: the first element against all others, and the order
of the rest. Placeholders: `(R : Nat → Nat → Prop) (x : Nat) (l : List Nat)`.

| Before | After |
|---|---|
| `h : List.Pairwise R (x :: l) ⊢ G` | `h : (∀ (a' : Nat), a' ∈ l → R x a') ∧ List.Pairwise R l ⊢ G` |

**R28 · `cases h : e with`** changes the **goal list**: one goal per constructor. `e` is replaced in the goal, and `h`
remembers its value. For a pair it gives names to the two parts (`| mk a b => …`). `cases q with` splits a list
variable into `[]` and `x :: l`. Placeholders: `(f : Nat → Nat × Nat) (o : Option Nat)`.

| Before | After |
|---|---|
| `⊢ P (f n)` | `h : f n = (fst✝, snd✝) ⊢ P (fst✝, snd✝)` |
| `⊢ P o` | `h : o = none ⊢ P none`, `h : o = some val✝ ⊢ P (some val✝)` |

**R29 · `apply ih`** changes the **goal list**: one goal per premise. `apply ih x a` fills in the first arguments.

| Before | After |
|---|---|
| `ih : A → B → Q ⊢ Q` | `⊢ A`, `⊢ B` |

**R30 · `rw [h, Option.getD_some]`** changes the **goal**: `.getD 0` of a known cell is its number.
Placeholders: `(o : Option Nat) (d : Nat) (h : o = some d)`.

| Before | After `rw [h]` | After `rw [Option.getD_some]` |
|---|---|---|
| `⊢ P (o.getD 0)` | `⊢ P ((some d).getD 0)` | `⊢ P d` |

**R18 · the impossible case** **closes** the goal. `absurd a na` proves anything from `a : A` and `na : ¬A`.
`h.resolve_left na` turns `h : A ∨ B` into `B`. Nothing is in the empty list: `List.not_mem_nil`.

| Before | After |
|---|---|
| `a : A, na : ¬A ⊢ G` | no goal, by `exact absurd a na` |
| `h : x ∈ [] ∨ B ⊢ B` | no goal, by `exact h.resolve_left List.not_mem_nil` |

**W4** is a loop with fuel, `drain`, which adds up a queue. In `zero`, the bound makes the queue empty (R24). In
`succ`, `cases` on the queue, `unfold`, and `ih` for the shorter queue; `omega` proves its bound.

---

## Part 5 · `bfs_final` (milestone 5)

Statement: for some `D`, `Mid` holds for the result of `bfs` with an empty queue, and every discovered vertex is
finished. This is milestone 4 with the start state of `bfs`: the queue `[s]`, and an array that is `none` except for
`some 0` at `s`.

**R34 · `grind`** **closes** goals about cells of a concrete array. It knows `Array.replicate n x` (an array of `n`
cells that all hold `x`), `set!`, bounds and `if`. Use it to state all cells of the first array as one `if`.

| Before | After |
|---|---|
| `hi : i < n ⊢ ((Array.replicate n none).set! i (some true))[v]! = if v = i then some true else none` | no goal |

**R36 · `rw [if_pos hc]`, `rw [if_neg hc]`** change the **goal**: they evaluate an `if` whose condition you can prove or
refute. If the condition is `s = s`, write `rw [if_pos rfl]`. Placeholders:
`(c : Prop) [Decidable c] (x y : Option Nat)`.

| Before | After | Tactic |
|---|---|---|
| `hc : c ⊢ P (if c then x else y)` | `⊢ P x` | `rw [if_pos hc]` |
| `hc : ¬c ⊢ P (if c then x else y)` | `⊢ P y` | `rw [if_neg hc]` |

**R12 · `Array.countP_replicate`** changes the **goal**: the count in an array of equal cells. With
`simp [Array.countP_replicate]` the `if` is evaluated too. Placeholders: `(n x : Nat) (p : Nat → Bool)`.

| Before | After |
|---|---|
| `⊢ P (Array.countP p (Array.replicate n x))` | `⊢ P (if p x = true then n else 0)` |

---

## Part 6 · `bfs_src`

Statement: the source has the distance 0. This is one part of `Mid`, so milestone 5 and R14 are enough.

---

## Part 7 · `bfs_dist`

Statement: `bfs` stores `some d` at `v` exactly when there is a walk with `d` edges from `s` to `v` and no walk is
shorter. `Mid` gives the walk. For "no walk is shorter", show that every walk with `k` edges ends at a vertex with a
distance ≤ k. This needs induction on the walk, because each edge raises the distance by at most 1 (`Closed`).
Milestone 5 gives `Closed` only for a cell that is `≠ none`; from `hd : (bfs g s)[u]! = some d`, `by simp [hd]` proves
that (R17).

**R31 · a constructor as a proof** changes the **goal**: `apply Climb.two` asks for the premise of the constructor;
`exact .two p` gives it at once. `Climb h k` is the guide's predicate: `k` moves of 2 or 3 rungs reach height `h`.

| Before | After |
|---|---|
| `p : Climb h k ⊢ Climb (h + 2) (k + 1)` | `⊢ Climb h k` |

**R32 · `induction p with`** for a proof `p` of an inductive predicate changes the **goal list**: one goal per
constructor. In a step, `ih` is the claim for the shorter one. Write `| @snoc u v k p he ih` to name the implicit
arguments too. Placeholders: `(Q : Nat → Nat → Prop) (p : Climb h k)`.

| Before | After |
|---|---|
| `p : Climb h k ⊢ Q h k` | `⊢ Q 0 0`, `a_ih✝ : Q h✝ k✝ ⊢ Q (h✝ + 2) (k✝ + 1)`, `a_ih✝ : Q h✝ k✝ ⊢ Q (h✝ + 3) (k✝ + 1)` |

**R33 · `apply Nat.le_antisymm`** changes the **goal list**: an equation becomes two inequalities. As a term:
`Nat.le_antisymm h1 h2`.

| Before | After |
|---|---|
| `⊢ m = n` | `⊢ m ≤ n`, `⊢ n ≤ m` |

**W5** is an induction on a climb with an `∃` in the claim: `obtain` the witness from `ih`, then give the new one.

---

## Part 8 · `bfs_unreachable`

Statement: `bfs` stores `none` at `v` exactly when no walk from `s` ends at `v`. A walk gives a distance (the lemma of
Part 7), and a distance gives a walk (`Mid`). Look at the cell with `cases hd : …` (R28) and use R18.

---

## Traps

- The `f` in `loop g f (q, dist)` is the fuel, the number of rounds still allowed. If the fuel ran out with vertices
  still in the queue, the result could be wrong, so the bound in `loop_spec` is part of the correctness. "Each round
  removes one vertex" is not enough by itself, because `visit` adds vertices. The sum queue length + unset cells is
  what goes down by 1.
- The bound on stored distances is `D + 1`, not `D`: the vertices found in this round are one level further.
- `D` changes. When `u` leaves the queue, `Mid` holds again with the distance of `u` for `D`. So generalize `D` in the
  induction on the fuel (R25), or `ih` is about the old `D`.
- `Nat` subtraction stops at 0. After R10 the goal has `n - 1 + 1 = n`, which is false for `n = 0`: prove `0 < n` first.
- `Array.getElem!_set!_ne` wants `written ≠ read` in this order. For the other order use `Ne.symm h`.
- `rw` needs the same text. `simp` turns `set!` into `setIfInBounds`, so do not call it before a `rw` with a fact about
  `set!`. For the same reason `simp [h0]` fails in `bfs_final` where `rw [h0, if_pos rfl]` works.
- `unfold visit at hr` must come after `induction`. Before it, `vs` is a variable: `unfold` leaves a `match` on `vs`,
  and `split at hr` then splits that `match` instead of the `if`.
- R1 and milestone 1 need `v < dist.size`, not `v < g.size`. For a target `v` of `u`, `hw : WF g` gives `v < g.size`, and
  the size part of `Mid` turns it into `v < dist.size`. Without `WF`, a write outside the array would change nothing.
- `Closed` gives the distance `d'` of `u` under a new name. Compare it with the distance you already know (R5, R4),
  or `omega` cannot connect the two.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read the written cell | `rw [Array.getElem!_set!_self _ v _ hv]` | R1 |
| read another cell | `rw [Array.getElem!_set!_ne _ v w _ hvw]` | R2 |
| the same cell or not | `by_cases h : v = w` | R3 |
| use `some x = some y`, refute `none = some d` | `cases h` | R4 |
| two facts about one cell | `rw [h1] at h2; cases h2` | R5, R4 |
| an `if` with a known condition | `rw [if_pos hc]`, `rw [if_neg hc]` | R36 |
| `i = j` between variables | `subst h` | R6 |
| fix arguments of a lemma | `have keep := fun w d => lemma dist v w d x hn` | R7 |
| `xs[i]! → xs[i]` | `simpa [hi] using h` | R8 |
| count after a write | `rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dif_pos hv, Array.countP_set]` | R9, R10 |
| a count is positive | `rw [Array.countP_pos_iff]` | R11 |
| count in a constant array | `simp [Array.countP_replicate]` | R12 |
| arithmetic | `omega` | R13 |
| open `∃`, `∧`, `Mid` | `obtain ⟨h1, h2, h3⟩ := h`; one part: `h.2.2.1` | R14 |
| prove `∧`, `Mid` | `refine ⟨?_, ?_, ?_⟩` | R37 |
| open `∨`, choose a side | `rcases h with h \| h`; `.inl h`, `.inr h` | R15, R16 |
| `o ≠ none` → a value | `obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 h` | R17 |
| a value → `o ≠ none` | `by simp [hd]` | R17 |
| impossible case | `absurd a na`, `h.resolve_left List.not_mem_nil` | R18 |
| membership | `List.mem_cons.1 h`, `List.mem_append.1 h` | R19, R20 |
| order of the queue | `List.pairwise_cons`, `List.pairwise_append`, `List.Pairwise.imp_of_mem` | R21–R23 |
| empty queue from its length | `List.length_eq_zero_iff.1 (by omega)` | R24 |
| induction with a changing state | `induction vs generalizing q dist with` | R25 |
| one step of a recursion | `unfold visit at hr; split at hr` | R26, R27 |
| name a result | `cases hr : e with \| mk q' dist' => …` | R28 |
| use an induction hypothesis | `apply ih` | R29 |
| `(some d).getD 0` | `rw [hd, Option.getD_some]` | R30 |
| extend a walk | `.snoc p he` | R31 |
| induction on a walk | `induction p with \| nil => … \| @snoc u v k p he ih => …` | R32 |
| `m = n` from `≤` | `Nat.le_antisymm h1 h2` | R33 |
| all cells of the first array | `grind` | R34 |
| lengths before `omega` | `rw [List.length_append, List.length_singleton] at h` | R35 |
