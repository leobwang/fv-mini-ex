# H240 · Dijkstra on a weight matrix: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): pattern-matching `def`, `List`, `Option`, inductive types,
`intro`, `exact`, `refine`, `have`, `rw … at h`, `simp`, `omega`, `induction`. No Mathlib: this is a core-Lean
problem. **New here:** `Option Nat` as a distance (`none` is ∞); `Vector` with an index in `Fin n`;
`fun_induction` along a scan and along a loop with fuel; `List.erase`; `grind` as the closing step; an
invariant that you find yourself.

## The algorithm in one example

Five vertices, start `s = 0`, edges `0 →10 1`, `0 →3 2`, `2 →4 1`, `1 →2 3`, `2 →8 3`, `3 →1 0`. No edge leads
to 4. `todo` starts as `[0, 1, 2, 3, 4]`.

| Round | Picked `u`, its distance | `dist` after relaxing the edges of `u` |
|---|---|---|
| start | | `0, ∞, ∞, ∞, ∞` |
| 1 | 0, distance 0 | `0, 10, 3, ∞, ∞` |
| 2 | 2, distance 3 | `0, 7, 3, 11, ∞` |
| 3 | 1, distance 7 | `0, 7, 3, 9, ∞` |
| 4 | 3, distance 9 | `0, 7, 3, 9, ∞` |
| 5 | none: only 4 is left, at ∞ | stop |

The picked distances 0, 3, 7, 9 never go down. An entry of an unsettled vertex can still change (vertex 1 went from
10 to 7), an entry of a settled one cannot. Ask why: the answer is the third part of the invariant.

## How to read an entry

Each entry is one tactic, or one lemma used with `rw`, `simp only` or `exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before and
after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Nat → Prop`, or over another type). The step changes only the part inside
  `P (…)`. In an entry that changes the context, the goal is just `G`.
- Placeholders are written as Lean binders. `{n : Nat}` is any size, `{α : Type}` any type.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that. `∅` means the
  goal is closed.
- The guide uses three objects of its own. `top f xs` scans the list `xs` for an element with the largest `f`
  (`none` for the empty list). `empty f k xs` removes that element again and again, at most `k` times.
  `Hop r a y k` says that `k` steps along `r` lead from `a` to `y`; its constructors are `here` (0 steps) and `next`
  (one step more). `below x b` is a test on an `Option Nat`.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n` | the vertices: numbers `0, …, n - 1` |
| `↑v`, with `v : Fin n` | the number of the vertex, a `Nat` (you type `v.val`) |
| `Vector (Option Nat) n` | exactly `n` entries, each `some d` or `none` |
| `dist[v]`, `dist[↑v]` | the entry of vertex `v`. The two are equal, but they are different text (R10) |
| `some d`, `none` | the distance `d`; the distance ∞ |
| `w u v = some c` | there is an edge `u → v` of weight `c` |
| `closer a b = true` | the distance `a` is strictly less than the distance `b` |
| `match some u with \| none => A \| some u => B` | just `B`. Lean prints the `match`, but `refine` and `exact` see `B` (R5) |
| `if decide (d + c < a) = true then … else …` | the evaluated test of `closer` (R6) |
| `¬x ∈ l` | `x ∉ l` |
| `todo.erase u` | `todo` without its first `u` |
| `List.finRange n` | the list `[0, …, n - 1]` of all vertices |
| `fuel✝.succ` | `fuel + 1` |
| `x✝`, `ih1✝`, `val✝` | names that Lean made and you cannot type. Name them in the pattern of the case (R1, R3) |

---

## Part 1 · Milestone 1, `pick_spec`

Statement: if `pick dist todo` is `some u`, then `u` is in `todo` and has a finite distance `d` that is at most every
finite distance in `todo`. If it is `none`, every vertex of `todo` has distance `none`.

**R1 · `fun_induction f x`** changes the **goal list**: one goal per way through the body of `f`, with the results
of the tests as hypotheses, and `ih` for a recursive call. A hypothesis about arguments that change becomes a premise
of `ih`. Name everything in the pattern: `fun_induction f x with | case1 => … | case2 x xs hp ih => …`.
**Order of the names:** first the variables of the patterns, in the order in which the definition of `f` lists them; then
the results of the tests, each with the variable it binds in front of it; then `ih`. For `empty`, `case3` is
`k xs y hp ih`. Arguments that never change (before the `:` of the definition) are not in the list. Lean does not report
a wrong order at the pattern: it shows up later, as an "Application type mismatch".
Placeholders: `f` is `top f` or `empty f`; `(P : Option Nat → Prop) (Q : List Nat → Prop) (xs : List Nat) (k : Nat)`.

| Before | After: one goal per case |
|---|---|
| `⊢ P (top f xs)` | `⊢ P none`, `x✝ : top f xs✝ = none, ih1✝ : P (top f xs✝) ⊢ P (some x✝¹)`, `x✝ : top f xs✝ = some y✝, h✝ : f y✝ < f x✝¹ ⊢ P (some x✝¹)`, `x✝ : top f xs✝ = some y✝, h✝ : ¬f y✝ < f x✝¹ ⊢ P (some y✝)` |
| `hk : xs.length ≤ k ⊢ Q (empty f k xs)` | `hk : xs✝.length ≤ 0 ⊢ Q xs✝`, `x✝ : top f xs✝ = none ⊢ Q xs✝`, `x✝ : top f xs✝ = some y✝, ih1✝ : (xs✝.erase y✝).length ≤ k✝ → Q (empty f k✝ (xs✝.erase y✝)) ⊢ Q (empty f k✝ (xs✝.erase y✝))` |

**R2 · `simp only [hp] at ih`** changes the **context**: a `match` on a value that `hp` knows becomes the branch
for this value. Placeholders: `(hp : top f xs = some y) (A : Prop) (B : Nat → Prop)`; before the step,
`ih : match top f xs with | none => A | some z => B z`.

| Before | After |
|---|---|
| `hp : top f xs = some y ⊢ G` | `ih : B y ⊢ G` |

**R3 · `cases hv : e with | none => … | some a => …`** changes the **goal list**: one goal per form of `e`.
`hv` records the form. In the goal, `e` is replaced; hypotheses you already have keep `e`.
Placeholders: `(e : Option Nat) (P : Option Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P e` | `hv : e = none ⊢ P none`, `hv : e = some val✝ ⊢ P (some val✝)` |

**R4 · `obtain ⟨hu, d, hd, hmin⟩ := h`** changes the **context**: it takes nested `∧` and `∃` apart, in one
pattern. `_` drops a part. Placeholders: `(A : Prop) (B C : Nat → Prop)`.

| Before | After |
|---|---|
| `h : A ∧ ∃ d, B d ∧ C d ⊢ G` | `hu : A, d : Nat, hd : B d, hmin : C d ⊢ G` |

**R5 · `refine ⟨hu, d, hd, ?_⟩`** changes the **goal**: you give the parts you have, and `?_` is the new goal. It
works while the goal is still printed as a `match` on a known value. Placeholders:
`(A : Prop) (B : Nat → Prop) (C D : Nat → Nat → Prop) (y d : Nat)`. Before the step the goal is
`match some y with | none => A | some z => B z ∧ ∃ d, C z d ∧ D z d`.

| Context | After |
|---|---|
| `hu : B y`, `hd : C y d` | `⊢ D y d` |

**R6 · `simp only [f, hv] at hc`, then `decide_eq_true_eq`** changes the **context**: a `Bool` test becomes the
statement it tests. The lemma is `decide_eq_true_eq : (decide p = true) = p`. Name both in one call:
`simp only [f, hv, decide_eq_true_eq] at hc`. If the test is false, `simp [f, hv] at hc` closes the goal.
Placeholders: `(x : Option Nat) (a b : Nat)`, and `f` is `below`.

| Before | After `simp only [hv, below] at hc` | After `simp only [decide_eq_true_eq] at hc` |
|---|---|---|
| `hv : x = some a, hc : below x b = true ⊢ G` | `hc : decide (a < b) = true ⊢ G` | `hc : a < b ⊢ G` |

| Before | After `simp [hv, below] at hc` |
|---|---|
| `hv : x = none, hc : below x b = true ⊢ G` | ∅ |

**R7 · `List.mem_cons_self`, `List.mem_cons_of_mem`** **close** a goal about the members of `x :: xs`. The second is
`List.mem_cons_of_mem x : y ∈ xs → y ∈ x :: xs`. Placeholders: `(x y : Nat) (xs : List Nat)`.

| Before | After |
|---|---|
| `⊢ x ∈ x :: xs` | ∅ |
| `h : y ∈ xs ⊢ y ∈ x :: xs` | ∅ |

**R8 · `grind`** **closes** the goal. It uses hypotheses with `∀`, splits `x ∈ v :: vs`, `∨` and `if`, knows that
`some a = some b` means `a = b`, and does linear arithmetic. It does not unfold your definitions (evaluate them
first, R6; it can read the `decide (…) = true` that is left), and it finds no induction. `grind [lem]` may also use the theorem `lem`: with
the right lemmas by name, it can close every case after R1 (last example of W2). Placeholders:
`(g : Nat → Option Nat) (v a d : Nat) (vs : List Nat)`.

| Before | After |
|---|---|
| `hv : g v = some a, hc : a < d, hmin : ∀ (x : Nat), x ∈ vs → ∀ (e : Nat), g x = some e → d ≤ e ⊢ ∀ (x : Nat), x ∈ v :: vs → ∀ (e : Nat), g x = some e → a ≤ e` | ∅ |

**R9 · `exact absurd h hn`** **closes** any goal: `h` and `hn` contradict each other. Placeholders: `(p G : Prop)`.

| Before | After |
|---|---|
| `h : p, hn : ¬p ⊢ G` | ∅ |

**W1** in the guide is a fact about the scan `top`, stated with a `match` on its result and proved with these
entries.

---

## Part 2 · Milestone 2, `relax_spec`

Statement, when `dist[u] = some d`, for one entry `v`. (a) If the new entry is `some e`, then the old one is `some e`,
or `e = d + c` for an edge `u → v` of weight `c`. (b) If the old entry is `some e`, then the new one is some `e' ≤ e`.
(c) If `u → v` is an edge of weight `c`, then the new entry is some `e' ≤ d + c`. After R10 and R11, use R3, R6
and R8.

**R10 · `Fin.getElem_fin`** changes the **goal**, or a hypothesis with `at`: the index `v : Fin n` becomes the
number `↑v`. The library lemmas about entries are stated for numbers. Placeholders:
`{n : Nat} (xs : Vector (Option Nat) n) (v : Fin n)`.

| Before | After |
|---|---|
| `⊢ P xs[v]` | `⊢ P xs[↑v]` |

A hypothesis `hd` about an entry can rewrite the goal only if both have the same form of index. So change both, with
`simp only [Fin.getElem_fin] at hd ⊢` (`⊢` is the goal):

| Before | After R10 in `hd` and in the goal | After `simp only [hd]` |
|---|---|---|
| `hd : xs[v] = some d ⊢ P xs[v]` | `hd : xs[↑v] = some d ⊢ P xs[↑v]` | `⊢ P (some d)` |

**R11 · `Vector.getElem_ofFn`, then `Fin.eta`** change the **goal**. `Vector.ofFn f` is the vector whose entry
at `v` is `f v`. The first lemma leaves the index `⟨↑v, ⋯⟩`, which is `v` taken apart; `Fin.eta` makes it `v`.
Placeholders: `(f : Fin n → Option Nat) (v : Fin n)`.

| Before | After `simp only [Vector.getElem_ofFn]` | After `simp only [Fin.eta]` |
|---|---|---|
| `⊢ P (Vector.ofFn f)[↑v]` | `⊢ P (f ⟨↑v, ⋯⟩)` | `⊢ P (f v)` |

---

## Part 3 · Milestones 3 and 4, `Inv` and `step`

Statement: if `Inv` holds for `todo` and `dist`, and `u` is picked, then `Inv` holds for `todo.erase u` and
`relax w u dist`. You state `Inv`; its SKELETON names the parts. If `step` needs a fact that you do not have, `Inv` is
too weak. If you cannot prove one of its parts again, that part is too strong, or another part is missing. Also use
R4 and R8.

**R12 · `have keep : ∀ x e, A x e → B x e := by …`** changes the **context**: a fact that you prove once and then
use for any `x` and `e`. The proof starts with `intro x e hx`. Placeholders: `(A B : Nat → Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `keep : ∀ (x e : Nat), A x e → B x e ⊢ G` |

**R13 · `obtain ⟨e', h1, h2⟩ := (hrelax v).2.1 e hv`** changes the **context**: it uses one part of a fact
`hrelax` with `∀` and `∧`. For `hrelax v : A ∧ B ∧ C`, `(hrelax v).1` is `A`, `(hrelax v).2.1` is `B`,
`(hrelax v).2.2` is `C`. Then come the arguments of that part. Placeholders:
`(A C : Nat → Prop) (B D : Nat → Nat → Prop) (v e : Nat)`.

| Before | After |
|---|---|
| `hrelax : ∀ (v : Nat), A v ∧ (∀ (e : Nat), B v e → ∃ e', D v e' ∧ e' ≤ e) ∧ C v, hv : B v e ⊢ G` | `e' : Nat, h1 : D v e', h2 : e' ≤ e ⊢ G` |

**R14 · `have h' := List.mem_of_mem_erase h`** changes the **context**. The lemma is `a ∈ l.erase b → a ∈ l`.
Placeholders: `(l : List (Fin n)) (a b : Fin n)`.

| Before | After |
|---|---|
| `h : a ∈ l.erase b ⊢ G` | `h' : a ∈ l ⊢ G` |

**R15 · `by_cases hxu : x = u`, then `subst hxu`** changes the **goal list**: the case `x = u` and the case
`¬x = u`. In the first, `subst hxu` replaces `u` by `x` everywhere, and `u` is gone. Placeholders: `(x u : Fin n)`.

| Before | After `by_cases hxu : x = u` |
|---|---|
| `⊢ P x u` | `hxu : x = u ⊢ P x u`, `hxu : ¬x = u ⊢ P x u` |

| Before | After `subst hxu` |
|---|---|
| `hxu : x = u ⊢ P x u` | `⊢ P x x` |

**R16 · `rw [List.mem_erase_of_ne hxu] at hx`** changes the **context**. The lemma is
`a ≠ b → (a ∈ l.erase b ↔ a ∈ l)`. Placeholders: `(l : List (Fin n)) (x u : Fin n)`.

| Before | After |
|---|---|
| `hxu : ¬x = u, hx : ¬x ∈ l.erase u ⊢ G` | `hx : ¬x ∈ l ⊢ G` |

**R17 · `rcases h with h | ⟨c, hc, rfl⟩`** changes the **goal list**: one goal per side of `∨`. The pattern `rfl`
for `e = d + c` replaces `e` by `d + c` everywhere. Placeholders: `(A : Prop) (B P : Nat → Prop) (d e : Nat)`.

| Before | After |
|---|---|
| `h : A ∨ ∃ c, B c ∧ e = d + c ⊢ P e` | `h : A ⊢ P e`, `c : Nat, hc : B c ⊢ P (d + c)` |

**R18 · `exact .next p hr`, `exact .here`** **close** a goal of an inductive relation with one of its constructors.
Lean finds the type from the goal, so `.next` is enough. Placeholders:
`(r : Nat → Nat → Bool) (a x y k : Nat)`.

| Before | After |
|---|---|
| `p : Hop r a x k, hr : r x y = true ⊢ Hop r a y (k + 1)` | ∅ |
| `⊢ Hop r a a 0` | ∅ |

**R19 · `omega`, `Nat.le_trans`** **close** goals with `≤`, `<`, `+` over `Nat`. Placeholders:
`(a b c d d' e e' : Nat)`.

| Before | After |
|---|---|
| `h1 : e' ≤ e, h2 : e ≤ d + c, h3 : d ≤ d' ⊢ e' ≤ d' + c` | ∅ with `omega` |
| `h1 : a ≤ b, h2 : b ≤ c ⊢ a ≤ c` | ∅ with `exact Nat.le_trans h1 h2` |

---

## Part 4 · Milestone 5, `loop_spec`

Statement: from `Inv`, with at least as much fuel as unsettled vertices, the loop ends with `Inv` for some list
`todo'` whose vertices all have distance `none`. It is R1 on the loop, and then R8 with milestones 1 and 4 by
name. By hand, R2 puts the result of `pick` into milestone 1, and R20, R21 and R19 deal with the fuel.

**R20 · `apply ih hi`** changes the **goal list**: one goal per premise that you did not give. Placeholders:
`(A B Q : Prop)`.

| Before | After |
|---|---|
| `ih : A → B → Q, hi : A ⊢ Q` | `⊢ B` |

**R21 · `rw [List.length_erase_of_mem ha]`** changes the **goal**. The lemma is
`a ∈ l → (l.erase a).length = l.length - 1`. Placeholders: `(l : List (Fin n)) (a : Fin n)`.

| Before | After |
|---|---|
| `ha : a ∈ l ⊢ P (l.erase a).length` | `⊢ P (l.length - 1)` |

**W2** in the guide is a loop with fuel, `empty`, that uses W1 in each round.

---

## Part 5 · `dijkstra_src`

Statement: `(dijkstra w s)[s] = some 0`. The work is the lemma `dijkstra_inv`: `Inv` holds for the start vector, so
`loop_spec` applies. The start vector is `(Vector.replicate n none).set s (some 0)`. Also use R9, R10, R12, R15, R18,
R20 and R26.

**R22 · `Vector.getElem_set`, `Vector.getElem_replicate`, `Fin.ext_iff`** change the **goal**. `xs.set i a` is `xs`
with entry `i` replaced by `a`. `Vector.replicate n a` has `n` entries `a`. The first lemma compares numbers
(`↑s = ↑v`), so turn `s = v` into the same form with `Fin.ext_iff : a = b ↔ ↑a = ↑b`. Placeholders:
`(s v : Fin n) (a b : Nat)`.

| Before | After `simp only [Vector.getElem_set]` | After `simp only [Vector.getElem_replicate]` |
|---|---|---|
| `⊢ P ((Vector.replicate n b).set (↑s) a ⋯)[↑v]` | `⊢ P (if ↑s = ↑v then a else (Vector.replicate n b)[↑v])` | `⊢ P (if ↑s = ↑v then a else b)` |

| Before | After `simp only [Fin.ext_iff]` |
|---|---|
| `⊢ P (s = v)` | `⊢ P (↑s = ↑v)` |

**R23 · `List.mem_finRange v`, `List.length_finRange`**: `List.finRange n` contains every `v : Fin n`, and its length
is `n`. The first **closes** a goal; the second changes the **goal** (`simp` knows it). Placeholders:
`{n : Nat} (v : Fin n)`.

| Before | After |
|---|---|
| `⊢ v ∈ List.finRange n` | ∅ |
| `⊢ P (List.finRange n).length` | `⊢ P n` |

**R24 · `split at hd`** changes the **goal list**: one goal per branch of the `if` in `hd`. Write
`· next h => …` to name the condition. Placeholders: `(c : Prop) [Decidable c] (x y z : Option Nat)`.

| Before | After |
|---|---|
| `hd : (if c then x else y) = z ⊢ G` | `h✝ : c, hd : x = z ⊢ G`, `h✝ : ¬c, hd : y = z ⊢ G` |

---

## Part 6 · `dijkstra_least`

Statement: `(dijkstra w s)[v] = some d ↔ Path w s v d ∧ ∀ k, Path w s v k → d ≤ k`. The work is the lemma
`dijkstra_bound`: for a path from `s` to `v` of weight `k`, the entry of `v` is finite and at most `k`. Also use R4,
R5, R12, R13 and R19.

**R25 · `induction p with | here => … | @next x y k q hr ih => …`** changes the **goal list**: one goal per
constructor of the relation. `ih` speaks about the shorter path. `@` lets you name the implicit arguments too.
Placeholders: `(p : Hop r a y k) (P : Nat → Nat → Prop)`.

| Before | After |
|---|---|
| `p : Hop r a y k ⊢ P y k` | `⊢ P a 0`, `a✝¹ : Hop r a x✝ k✝, a✝ : r x✝ y✝ = true, a_ih✝ : P x✝ k✝ ⊢ P y✝ (k✝ + 1)` |

**R26 · `rw [hd] at h`, then `cases h`** changes the **context**: two values of the same entry are equal. After the
`rw`, `h : some d = some e`, and `cases h` replaces `e` by `d`. If the `rw` gives `h : none = some e`, then
`cases h` closes the goal. Placeholders: `(x : Option Nat) (d e : Nat)`.

| Before | After `rw [hd] at h` | After `cases h` |
|---|---|---|
| `hd : x = some d, h : x = some e ⊢ P e` | `h : some d = some e ⊢ P e` | `⊢ P d` |

| Before | After `rw [hv] at h` | After `cases h` |
|---|---|---|
| `hv : x = none, h : x = some e ⊢ G` | `h : none = some e ⊢ G` | ∅ |

**R27 · `constructor` on `↔`, and `intro ⟨p, hmin⟩`** change the **goal list** and the **context**. The two goals are
the two directions. `intro` with a pattern takes the conjunction apart. Placeholders: `(A B C : Prop)`.

| Before | After `constructor` |
|---|---|
| `⊢ A ↔ B ∧ C` | `⊢ A → B ∧ C`, `⊢ B ∧ C → A` |

| Before | After `intro ⟨p, hmin⟩` |
|---|---|
| `⊢ B ∧ C → A` | `p : B, hmin : C ⊢ A` |

**R28 · `rw [Nat.le_antisymm h1 h2]`** changes the **goal**. The lemma is `a ≤ b → b ≤ a → a = b`. Placeholders:
`(a b : Nat)`.

| Before | After |
|---|---|
| `h1 : a ≤ b, h2 : b ≤ a ⊢ P a` | `⊢ P b` |

**W3** in the guide is an induction on a path that gives a bound.

---

## Part 7 · `dijkstra_unreachable`

Statement: `(dijkstra w s)[v] = none ↔ ∀ k, ¬ Path w s v k`. `¬ Path w s v k` is a function from a path to `False`, so
`intro hv k p` introduces the path too. No new entries: R3, R4, R9, R13, R26 and R27.

---

## Traps

- **`Inv` without the greedy comparison.** The source, "every finite entry is the weight of a path" and "the edges of
  settled vertices are relaxed" are not enough: `step` must know that relaxing the edges of `u` does not lower an entry
  that is settled already.
- In the statement of `keep` (R12), write the type of the vertex: `∀ (v : Fin n) e, dist[v] = some e → …`. With
  `∀ v e, …`, nothing else in the statement fixes the type of `v`, and Lean reports "failed to prove index is valid".
- `rw [Vector.getElem_ofFn]` fails on `(Vector.ofFn f)[v]` with `v : Fin n` ("did not find an occurrence of the
  pattern"): the index must be `↑v` first (R10). The same holds for `Vector.getElem_set`.
- In `relax_spec`, R10 on the goal alone leaves `hd : dist[u] = some d` and `dist[↑u]` in the goal, and `simp only [hd]`
  reports "`simp` made no progress". Use `at hd ⊢`.
- After R10 the goal says `dist[↑v]`. Both `cases hv : dist[v.val] with` and `cases hv : dist[v] with` work there,
  but `hv` keeps the form you typed. Type `dist[v.val]` if a later `rw [hv]` must find `dist[↑v]`.
- `rw [hp] at ih` in place of R2 leaves `match some u with …` in `ih`. This is correct, but hard to read.
- `cases hv : dist[v]` does not change a hypothesis that you already have, such as `hc : closer dist[v] dist[u] = true`.
  Put `hv` into it (R6).
- `grind` does not know `closer`, not even on `closer (some a) (some d) = true`. Evaluate it first (R6).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction along a scan or a loop | `fun_induction f x with \| case1 … => …`; names: pattern variables, tests, `ih` | R1 |
| `match pick … with` → its branch | `simp only [hp] at ih` | R2 |
| is an entry finite? | `cases hv : dist[v] with \| none => … \| some a => …` | R3 |
| take `∧`, `∃` apart | `obtain ⟨hu, d, hd, hmin⟩ := h` | R4 |
| give a member, a distance, a proof | `refine ⟨hu, d, hd, ?_⟩` | R5 |
| evaluate a `Bool` test | `simp only [f, hv, decide_eq_true_eq] at hc` | R6 |
| `x ∈ x :: xs`; `y ∈ x :: xs` | `List.mem_cons_self`; `List.mem_cons_of_mem x h` | R7 |
| close: `∀` facts, `some a = some b`, `≤` | `grind`; with a theorem: `grind [lem]` | R8 |
| a contradiction | `exact absurd h hn` | R9 |
| `dist[v]` → `dist[↑v]` | `simp only [Fin.getElem_fin]`; in a hypothesis `hd` too | R10 |
| an entry of `Vector.ofFn f` | `simp only [Vector.getElem_ofFn, Fin.eta]` | R11 |
| one fact for every entry | `have keep : ∀ … := by intro …` | R12 |
| one part of `hrelax v : A ∧ B ∧ C` | `(hrelax v).1`, `(hrelax v).2.1`, `(hrelax v).2.2` | R13 |
| `a ∈ l.erase b` → `a ∈ l` | `List.mem_of_mem_erase h` | R14 |
| is `x` the picked vertex? | `by_cases hxu : x = u`, `subst hxu` | R15 |
| `x ∉ l.erase u` → `x ∉ l` | `rw [List.mem_erase_of_ne hxu] at hx` | R16 |
| split `A ∨ ∃ c, …` | `rcases h with h \| ⟨c, hc, rfl⟩` | R17 |
| build a path | `exact .next p hr`, `exact .here` | R18 |
| `≤` and `+` | `omega`, `Nat.le_trans h1 h2` | R19 |
| use the induction hypothesis | `apply ih hi` | R20 |
| the length after `erase` | `rw [List.length_erase_of_mem ha]` | R21 |
| an entry of the start vector | `simp only [Vector.getElem_set, Vector.getElem_replicate, Fin.ext_iff]` | R22 |
| every vertex is in the list; its length | `List.mem_finRange v`; `simp` | R23 |
| an `if` in a hypothesis | `split at hd` | R24 |
| induction on a path | `induction p with \| here => … \| @next x y k q hr ih => …` | R25 |
| two values of one entry | `rw [hd] at h`, `cases h` | R26 |
| `↔`; `intro` a conjunction | `constructor`; `intro ⟨p, hmin⟩` | R27 |
| `a = b` from `≤` both ways | `Nat.le_antisymm h1 h2` | R28 |
