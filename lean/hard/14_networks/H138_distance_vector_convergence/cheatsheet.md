# H138 · Bellman–Ford distance vectors converge in n − 1 rounds: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `def`, `have`, `induction`, `cases`, `simp`, `rw`, `omega`.
**New here:** a minimum over all nodes with values in `ℕ∞` (natural numbers with infinity), lists that are cut and
joined, lists without repetition (`List.Nodup`), and strong induction on the length of a list. One single round is
the subject of E140; the case where a link fails and the estimates grow forever is M231.

## The model in one paragraph

Time is a count of rounds, and in one round all nodes compute their new estimate from the old ones. No message is
lost and the link costs `c` never change. Node `u` offers node `v` the cost `c v u + D u`, and `v` keeps the
cheapest offer. After `k` rounds, news from `d` has travelled over `k` links, so an estimate can know only the routes
with at most `k` links, that is, `k + 1` nodes. This is `dv_optimal`. A route with more than `n` nodes visits some
node twice. The part between the two visits is a cycle, its cost is not negative, and without it the route is
shorter and not more expensive. So routes with at most `n` nodes are enough, and nothing changes after round `n - 1`.
This is `dv_stable`.

Example with three nodes, `d = 2`, link costs 0→1: 1, 1→2: 1, 0→2: 5, and no other links:

| Round `k` | node 0 | node 1 | node 2 | cheapest route of node 0 with at most `k + 1` nodes |
|---|---|---|---|---|
| 0 | `⊤` | `⊤` | 0 | none |
| 1 | 5 | 1 | 0 | `[0, 2]` |
| 2 | 2 | 1 | 0 | `[0, 1, 2]` |
| 3 | 2 | 1 | 0 | `[0, 1, 2]` |

## How to read an entry

Each entry is one tactic, or one lemma used with `rw`, `exact` or `obtain`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before and
after.

- A proof state is written as hypotheses, then the turnstile, then the goal. A cell shows only the hypotheses that
  change.
- `P` is "the rest of your goal" (for example `P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G` is any goal.
- "no goals" means the tactic closed the goal.
- Names with a dagger, such as `n✝`, are names that Lean made up. Use `with` to choose your own.
- Two functions belong to the guide only. `fade k v` counts down from `v` for `k` steps and stops at 0; in the
  exercise, `dv` plays this role. `rise l` adds up the larger element of each pair of neighbours in the list `l`;
  in the exercise, `pathCost` plays this role.
- Every state in a table is one that Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ℕ∞` | the natural numbers plus one extra element `⊤`; also called `ENat` |
| `⊤` | infinity: `x ≤ ⊤` and `x + ⊤ = ⊤` for every `x`. As a link cost: no link |
| `Fin n` | the numbers 0, …, n − 1; here, the nodes |
| `Finset.univ.inf fun u => …` | the minimum of `…` over all nodes `u` |
| `dv c d k v` | the estimate of node `v` after `k` rounds |
| `pathCost c p` | the sum of the link costs along the list `p` |
| `p.head? = some v` | the first element of `p` exists and is `v` |
| `p.getLast? = some d` | the last element of `p` exists and is `d` |
| `a :: q` | the list with first element `a`, then the list `q` |
| `s ++ x :: t` | the list `s`, then `x`, then the list `t`; read as `s ++ (x :: t)` |
| `x :: t ++ r` | read as `(x :: t) ++ r` |
| `p.Nodup` | no element occurs twice in `p` |
| `[x, x].Sublist p` | `[x, x]` is left when some elements of `p` are deleted, so `x` occurs twice |
| `Fintype.card (Fin n)` | the number of elements of `Fin n` |
| `m_1` | a second variable `m`, renamed by Lean |

---

## Part 1 · `dv_optimal`

Statement: for every number of rounds `k` and node `v`, (1) the estimate is at most the cost of every route from `v`
to `d` with at most `k + 1` nodes, and (2) if the estimate is finite, it is the cost of such a route. Part (2) needs
the condition: if there is no route, then the estimate is `⊤`.

### Rounds and cases

**R1 · `induction k generalizing v with`**, then `| zero => …` and `| succ k ih => …`, changes the **goal list**: one
goal for 0, and one for `k + 1` with the induction hypothesis `ih`. Because of `generalizing v`, `ih` holds for every
`v`: use it as `ih u`. Placeholders: `(Q : ℕ → ℕ → Prop) (k v : ℕ)`. (The guide first writes the tactic without
names.)

| Before | After |
|---|---|
| `k v : ℕ ⊢ Q k v` | `v : ℕ ⊢ Q 0 v`, `a✝ : ∀ (v : ℕ), Q n✝ v, v : ℕ ⊢ Q (n✝ + 1) v` |

**R2 · `simp only [f]`** changes the **goal**: a recursive function takes one step, if the argument has the shape of
one of its defining lines. You can name several functions, `simp only [f, g]`. Placeholders: `(k v a b : ℕ)
(l : List ℕ)`, with the guide's functions `fade` and `rise`.

| Before | After |
|---|---|
| `⊢ P (fade (k + 1) v)` | `⊢ P (if v = 0 then 0 else fade k (v - 1))` |
| `⊢ P (rise (a :: b :: l))` | `⊢ P (max a b + rise (b :: l))` |

**R3 · `split_ifs with h`** changes the **goal list**: one goal per branch of the `if`, with the condition or its
negation as `h`. Placeholders: `(A : Prop) (x y : α)`.

| Before | After |
|---|---|
| `⊢ P (if A then x else y)` | `h : A ⊢ P x`, `h : ¬A ⊢ P y` |

**R4 · `subst h`** changes the **goal and the context**: for `h : a = b` with variables `a` and `b`, one name
replaces the other everywhere, and `h` is gone. It keeps `a` and removes `b`. Placeholders: `(a b : α)`.

| Before | After |
|---|---|
| `h : a = b ⊢ P a b` | `⊢ P a a` |

**R5 · `cases l with`**, then `| nil => …` and `| cons a q => …`, changes the **goal list**: the empty list, and a
list with a first element. A second `cases` on the tail separates one element from two or more. Placeholders:
`(P : List α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `l : List α ⊢ P l` | `⊢ P []`, `head✝ : α, tail✝ : List α ⊢ P (head✝ :: tail✝)` |

**R6 · `simpa using h`** **closes** the goal if `h` and the goal become equal after `simp`; `simp at h` changes the
**context**, and it closes the goal if `h` is impossible. For a list that starts with `::`, `simp` evaluates `head?`,
`getLast?` and `length`. Placeholders: `(a b v : α) (l : List α)`.

| Before | Tactic | After |
|---|---|---|
| `h : (a :: l).head? = some v ⊢ P a` | `have ha : a = v := by simpa using h` | `ha : a = v ⊢ P a` |
| `h : (a :: b :: l).getLast? = some v ⊢ (b :: l).getLast? = some v` | `simp at h` | `h : (b :: l).getLast? = some v ⊢ (b :: l).getLast? = some v` |
| `h : [].head? = some v ⊢ G` | `simp at h` | no goals |

### The lower bound: the minimum is at most each offer

**R7 · `Finset.inf_le`** is the lemma `i ∈ s → s.inf f ≤ f i`: a minimum over a set is at most the value at any
member. `Finset.mem_univ i` proves `i ∈ Finset.univ`. Placeholders: `(f : Fin n → ℕ∞) (i : Fin n)`.

| Before | After `exact Finset.inf_le (Finset.mem_univ i)` |
|---|---|
| `⊢ Finset.univ.inf f ≤ f i` | no goals |

**R8 · `refine h.trans ?_`** changes the **goal**: with `h : a ≤ b`, it is enough to prove `b ≤ c`. In term form,
`h.trans h'` is a proof of `a ≤ c`. Placeholders: `(a b c : ℕ∞)`.

| Before | After |
|---|---|
| `h : a ≤ b ⊢ a ≤ c` | `⊢ b ≤ c` |

**R9 · `gcongr`** changes the **goal**: an inequality between two sums of the same form becomes an inequality
between the parts that differ. If that is a hypothesis, `gcongr` closes the goal. Placeholders: `(a b c : ℕ∞)`.

| Before | After |
|---|---|
| `⊢ a + b ≤ a + c` | `⊢ b ≤ c` |
| `h : b ≤ c ⊢ a + b ≤ a + c` | no goals |

**W3: a bound on one price bounds the cheapest total.** `refine (Finset.inf_le (Finset.mem_univ i)).trans ?_` does R7
and R8 in one step, then `gcongr` closes the goal:

```lean-goal
⊢ (Finset.univ.inf fun i => fee i + price i) ≤ fee i + b
⊢ fee i + price i ≤ fee i + b
```

### The route that attains the minimum

**R10 · `obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf s hs f`** changes the **context**: it gives a member `u` of
`s` with `s.inf f = f u`. The `-` drops the fact `u ∈ s`. The proof `hs` says that `s` is not empty; for
`Finset.univ` it is `⟨v, Finset.mem_univ v⟩`, with any `v` you have. Placeholders: `(f : Fin n → ℕ∞) (v : Fin n)`.

| Before | After the `obtain` | After `rw [hu]` |
|---|---|---|
| `⊢ P (Finset.univ.inf f)` | `u : Fin n, hu : Finset.univ.inf f = f u ⊢ P (Finset.univ.inf f)` | `⊢ P (f u)` |

Write `rw [hu] at hfin ⊢` to rewrite a hypothesis `hfin` and the goal together.

**R11 · `WithTop.add_ne_top`** is the lemma `a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤`: a sum is finite when both parts are. With
`.1` it changes the **context**. Placeholders: `(a b : ℕ∞)`.

| Before | After `have h' := WithTop.add_ne_top.1 h` |
|---|---|
| `h : a + b ≠ ⊤ ⊢ b ≠ ⊤` | `h' : a ≠ ⊤ ∧ b ≠ ⊤ ⊢ b ≠ ⊤` |

**W2: if the cheapest total is finite, some price is finite.** The states after R10 and after `rw [hu] at h`:

```lean-goal
⊢ ∃ i, price i ≠ ⊤
```

| After | State |
|---|---|
| the `obtain` of R10 | `h : (Finset.univ.inf fun i => fee i + price i) ≠ ⊤, hu : (Finset.univ.inf fun i => fee i + price i) = fee u + price u ⊢ ∃ i, price i ≠ ⊤` |
| `rw [hu] at h` | `h : fee u + price u ≠ ⊤ ⊢ ∃ i, price i ≠ ⊤` |

### Closing small goals

**R12 · `zero_le` and `le_rfl`** **close** `0 ≤ a` and `a ≤ a`. Here `zero_le` takes no argument: write `zero_le`, not
`zero_le _`. Placeholders: `(a : ℕ∞)`.

| Before | Tactic | After |
|---|---|---|
| `⊢ 0 ≤ a` | `exact zero_le` | no goals |
| `⊢ a ≤ a` | `exact le_rfl` | no goals |

**R13 · `exact ⟨w, ⟨h1, h2⟩, h3⟩`** **closes** "there is an `x` with …": first the witness `w`, then one proof per
part. A part that is itself an "and" gets its own brackets. With `refine` and `?_` in the place of a proof, that part
stays as the **goal**. For a concrete list, `rfl` proves facts about `head?` and `getLast?`. Placeholders:
`(A B C : α → Prop) (w : α)`, `(a b : α)`.

| Before | Tactic | After |
|---|---|---|
| `h1 : A w, h2 : B w, h3 : C w ⊢ ∃ x, (A x ∧ B x) ∧ C x` | `refine ⟨w, ⟨h1, h2⟩, ?_⟩` | `h3 : C w ⊢ C w` |
| `⊢ [a, b].head? = some a ∧ [a, b].getLast? = some b` | `exact ⟨rfl, rfl⟩` | no goals |

In the exercise, `IsRoute d v p` is such an inner "and": a proof is `⟨h1, h2⟩`, with `h1` about the first node and `h2`
about the last one. `obtain` takes the same brackets: `obtain ⟨p, ⟨hh, hd⟩, hl, hc⟩ := …`. For a route with one node,
`pathCost` is 0 by definition, so `rfl` proves that too.

**R14 · `absurd ha hn`** **closes** any goal from a fact `ha : A` and its negation `hn : ¬A`. `x ≠ x` is the negation
of `x = x`, which `rfl` proves. Placeholders: `(A G : Prop)`.

| Before | Tactic | After |
|---|---|---|
| `ha : A, hn : ¬A ⊢ G` | `exact absurd ha hn` | no goals |
| `⊢ ⊤ ≠ ⊤ → G` | `exact fun h => absurd rfl h` | no goals |

**W1: an induction that needs `generalizing`.** `fade k v ≤ v`: in the step, `fade (k + 1) v` calls `fade k (v - 1)`,
so the induction hypothesis is used at `v - 1`. In the exercise it is used at a neighbour `u` of `v`.

---

## Part 2 · `pathCost_append` (milestone 1)

Statement: the cost of `l ++ x :: m` is the cost up to and including `x`, plus the cost from `x` on. The node `x`
belongs to both parts, because the link into `x` is counted in the first part and the link out of `x` in the second.

**R15 · `induction l with`**, then `| nil => …` and `| cons a l ih => …`, changes the **goal list**: the empty list,
and a list `a :: l` with `ih` for `l`. Placeholders: `(P : List α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `l : List α ⊢ P l` | `⊢ P []`, `tail_ih✝ : P tail✝ ⊢ P (head✝ :: tail✝)` |

**R16 · `rw [List.cons_append]`** changes the **goal**. The lemma is `(a :: l) ++ m = a :: (l ++ m)`. With `←` it
goes the other way. In `simp only [List.cons_append]` it is used as often as possible. Placeholders:
`(a : α) (l m : List α)`.

| Before | Tactic | After |
|---|---|---|
| `⊢ P (a :: l ++ m)` | `rw [List.cons_append]` | `⊢ P (a :: (l ++ m))` |
| `⊢ P (a :: (l ++ m))` | `rw [← List.cons_append]` | `⊢ P (a :: l ++ m)` |

**R17 · `rw [add_assoc]`** changes the **goal**: the brackets of a sum move to the right. If the two sides are then
the same, `rw` closes the goal. Placeholders: `(a b c : ℕ∞)`.

| Before | After |
|---|---|
| `⊢ P (a + b + c)` | `⊢ P (a + (b + c))` |

**W5: the sum of a joined list,** by R15, then R16 with the lemma for the sum of `a :: l`, then `ih` and R17. `sum`
looks at one element per step, so one case split is enough. `pathCost` looks at two, so the exercise needs R5 inside
the `cons` case.

---

## Part 3 · `cut_cycle` (milestone 2)

Statement: if a route visits some node twice, there is a shorter route with the same ends that is not more expensive.

### Finding the repeated node

**R18 · `rw [List.nodup_iff_sublist] at h`** changes the **context**. The lemma says that `l` has no repetition
exactly when `[a, a]` is not a sublist of `l`, for every `a`. Placeholders: `(l : List α)`.

| Before | After |
|---|---|
| `h : ¬l.Nodup ⊢ G` | `h : ¬∀ (a : α), ¬[a, a].Sublist l ⊢ G` |

**R19 · `push Not at h`** changes the **context**: it moves a negation inside, so "not for all, not" becomes "there
is". Placeholders: `(Q : α → Prop)`.

| Before | After |
|---|---|
| `h : ¬∀ (a : α), ¬Q a ⊢ G` | `h : ∃ a, Q a ⊢ G` |

**R20 · `rw [List.cons_sublist_iff] at h`** changes the **context**: `a :: l` is a sublist of `m` exactly when `m`
splits into two parts, with `a` in the first and `l` a sublist of the second. Then `obtain` opens it. `rfl` in the
place of `m = r₁ ++ r₂` replaces `m` by `r₁ ++ r₂` everywhere. Placeholders: `(a : α) (l m : List α)`.

| Before | After the `rw` | After `obtain ⟨r₁, r₂, rfl, h1, h2⟩ := h` |
|---|---|---|
| `h : (a :: l).Sublist m ⊢ P m` | `h : ∃ r₁ r₂, m = r₁ ++ r₂ ∧ a ∈ r₁ ∧ l.Sublist r₂ ⊢ P m` | `h1 : a ∈ r₁, h2 : l.Sublist r₂ ⊢ P (r₁ ++ r₂)` |

**R21 · `rw [List.singleton_sublist] at h`** changes the **context**: `[a]` is a sublist of `l` exactly when `a` is
an element of `l`. Placeholders: `(a : α) (l : List α)`.

| Before | After |
|---|---|
| `h : [a].Sublist l ⊢ G` | `h : a ∈ l ⊢ G` |

**R22 · `obtain ⟨s, t, rfl⟩ := List.append_of_mem h`** changes the **goal and the context**: a list that contains `a`
has the form `s ++ a :: t`, and this form replaces the list everywhere. Placeholders: `(a : α) (l : List α)`.

| Before | After |
|---|---|
| `h : a ∈ l ⊢ P l` | `s t : List α ⊢ P (s ++ a :: t)` |

**W4: a list with a repeated element has at least two elements.** R18 to R22 in the order of the exercise. The goal
after each `obtain`, and after R25:

```lean-goal
⊢ 2 ≤ (r₁ ++ r₂).length
⊢ 2 ≤ (s ++ a :: t ++ r₂).length
⊢ 2 ≤ (s ++ a :: t ++ (s' ++ a :: t')).length
⊢ 2 ≤ s.length + (t.length + 1) + (s'.length + (t'.length + 1))
```

### The four facts about the shorter route

**R23 · `rw [← List.append_assoc]`** changes the **goal**. The lemma is `(l ++ m) ++ k = l ++ (m ++ k)`; with `←` the
brackets move to the left. Placeholders: `(l m k : List α)`.

| Before | Tactic | After |
|---|---|---|
| `⊢ P (l ++ (m ++ k))` | `rw [← List.append_assoc]` | `⊢ P (l ++ m ++ k)` |
| `h : P (l ++ (m ++ k)) ⊢ G` | `rw [← List.append_assoc] at h` | `h : P (l ++ m ++ k) ⊢ G` |

**R24 · `rw [List.getLast?_append_cons]`** changes the **goal**: the last element of `l ++ a :: m` does not depend on
`l`. Placeholders: `(a b : α) (l m : List α)`.

| Before | Tactic | After |
|---|---|---|
| `⊢ P (l ++ a :: m).getLast?` | `rw [List.getLast?_append_cons]` | `⊢ P (a :: m).getLast?` |
| `h : (l ++ a :: m).getLast? = some b ⊢ G` | `rw [List.getLast?_append_cons] at h` | `h : (a :: m).getLast? = some b ⊢ G` |

In the exercise you know the last node of the old route and want that of the new one. Use R23 and R24 on the
hypothesis (`at`), so that it speaks about `x :: t'`. The new route `s ++ x :: t'` needs only R24, on the goal.

**R25 · `simp only [List.length_append, List.length_cons]`** changes the **goal**: the length of a joined list
becomes a sum, and then `omega` can finish. Placeholders: `(a : α) (l m : List α)`.

| Before | After |
|---|---|
| `⊢ P (l ++ a :: m).length` | `⊢ P (l.length + (m.length + 1))` |

**R26 · `le_add_self`** **closes** `a ≤ b + a`. Placeholders: `(a b : ℕ∞)`.

| Before | After `exact le_add_self` |
|---|---|
| `⊢ a ≤ b + a` | no goals |

---

## Part 4 · `simple_route` (milestone 3)

Statement: for every route there is a route with the same ends that has at most `n` nodes and is not more expensive.
One use of `cut_cycle` makes the route shorter, but the result can still have a cycle. So repeat, which is an
induction on the length.

**R27 · `induction hm : l.length using Nat.strong_induction_on generalizing l with`**, then `| _ m ih => …`, changes
the **context**: `hm` says that the length of the current list is `m`, and `ih` holds for every list whose length is
smaller than `m`. To use it for a list `q`, write `ih q.length hlt q rfl`, with `hlt : q.length < m`. If the theorem
has a hypothesis about the list, as `hp` in the exercise, `ih` takes it between `q` and `rfl`. Placeholders:
`(P : List α → Prop) (l : List α)`. (The guide first writes the tactic without names, then renames.)

| Before | After |
|---|---|
| `l : List α ⊢ P l` | `m : ℕ, ih : ∀ m_1 < m, ∀ (l : List α), l.length = m_1 → P l, hm : l.length = m ⊢ P l` |

**R28 · `by_cases h : A`** changes the **goal list**: the same goal twice, first with `h : A`, then with `h : ¬A`.
Placeholders: `(A G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : A ⊢ G`, `h : ¬A ⊢ G` |

**R29 · `have h' := h.length_le_card`** changes the **context**. This is the lemma `List.Nodup.length_le_card`: a
list without repetition is at most as long as the number of elements of its type (the pigeonhole principle).
Placeholders: `(l : List (Fin n)) (h : l.Nodup)`.

| Before | After |
|---|---|
| `h : l.Nodup ⊢ G` | `h' : l.length ≤ Fintype.card (Fin n) ⊢ G` |

**R30 · `rw [Fintype.card_fin]`** changes the **goal** (or `h`, with `at h`): `Fin n` has `n` elements.
Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Fintype.card (Fin n))` | `⊢ P n` |

**W6: a repeated shortening.** Drop the first two elements again and again until fewer than two are left. The shape
is that of the exercise: R27, then R28 "is it short enough?", and in the second case `ih` for the shorter list.

---

## Part 5 · `dv_mono` (milestone 4)

Statement: if `j ≤ k`, the estimate after `k` rounds is at most the estimate after `j` rounds. An estimate after `j`
rounds is `⊤` or the cost of a route, and that route is also allowed for `k` rounds. So both parts of `dv_optimal`
together prove it, with R28 for the two cases.

**R31 · `le_top`** **closes** `a ≤ ⊤`. If the right side is only known to be `⊤`, rewrite first. Placeholders:
`(a b : ℕ∞) (h : b = ⊤)`.

| Before | After `rw [h]` | After `exact le_top` |
|---|---|---|
| `h : b = ⊤ ⊢ a ≤ b` | `⊢ a ≤ ⊤` | no goals |

---

## Part 6 · `dv_stable`

Statement: for every `k ≥ n - 1`, the estimates after `k` rounds are those after `n - 1` rounds. The two sides are
functions of the node, so the goal is an equation between functions.

**R32 · `funext v`** changes the **goal and the context**: two functions are equal when they agree at every `v`.
Placeholders: `(f g : α → β)`.

| Before | After |
|---|---|
| `⊢ f = g` | `v : α ⊢ f v = g v` |

**R33 · `apply le_antisymm`** changes the **goal list**: an equation becomes two inequalities. Placeholders:
`(a b : ℕ∞)`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ a ≤ b`, `⊢ b ≤ a` |

---

## Traps

- Without `generalizing v` in R1, `ih` is only about `v` itself. Then `ih b` fails with "Function expected at ih".
- Without `generalizing p` in R27, `ih` is only about `p` itself, and `ih q.length hlt q` fails with "Application type
  mismatch: The argument q has type List (Fin n)".
- `zero_le _` fails with "Function expected at zero_le". In this version of Mathlib `zero_le` has no explicit
  argument.
- `gcongr` does not unfold `pathCost`. On `c a b + dv c d k b ≤ pathCost c (a :: b :: q)` it fails with "gcongr did not
  make progress". Do R2 first.
- `simp only [pathCost]` cannot unfold `pathCost c (a :: l)` when `l` is a variable: Lean cannot tell whether `l` is
  empty. If there is nothing else to simplify, it fails with "`simp` made no progress"; otherwise this term just
  stays as it is. Split `l` first (R5).
- In `cut_cycle`, give `pathCost_append` its arguments. With `rw [pathCost_append, pathCost_append]` the second
  rewrite hits the result of the first one, and you get a useless summand `pathCost c [x]`.
- `rw` looks for the text of the pattern. `s ++ x :: t ++ (s' ++ x :: t')` and `s ++ x :: (t ++ s' ++ x :: t')` are the
  same list but different text, so `pathCost_append` at the first `x` fails with "Did not find an occurrence of the
  pattern" until you rewrite with the `have` of the SKELETON.
- `omega` treats `(s ++ x :: t').length` as an unknown number, and fails. Do R25 first.
- In `simple_route`, `cut_cycle` gives `q.length < p.length`, but `ih` wants `q.length < m`. Use `rw [hm] at hlt`.
- `List.not_nodup_iff` does not exist ("Unknown constant"). Use R18 and R19.
- `push_neg` still works, but gives a warning that it is deprecated. Write `push Not`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on rounds, for every node | `induction k generalizing v with` | R1 |
| unfold a recursive function one step | `simp only [f]` | R2 |
| split an `if` | `split_ifs with h` | R3 |
| use `a = b` between variables | `subst h` | R4 |
| look at the shape of a list | `cases l with` | R5 |
| first or last node of `a :: q` | `simpa using h`, `simp at h` | R6 |
| minimum ≤ one offer, then go on | `refine (Finset.inf_le (Finset.mem_univ u)).trans ?_` | R7, R8 |
| `a + b ≤ a + c → b ≤ c` | `gcongr` | R9 |
| the node that attains the minimum | `obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf …` | R10 |
| a part of a finite sum is finite | `(WithTop.add_ne_top.1 h).2` | R11 |
| `0 ≤ a`, `a ≤ a`, `a ≤ b + a`, `a ≤ ⊤` | `zero_le`, `le_rfl`, `le_add_self`, `le_top` | R12, R26, R31 |
| "there is an `x` with …" | `exact ⟨w, ⟨h1, h2⟩, h3⟩` | R13 |
| contradiction | `absurd ha hn` | R14 |
| induction on a list | `induction l with` | R15 |
| move `::` or brackets in `++` | `List.cons_append`, `List.append_assoc` | R16, R23 |
| regroup a sum | `rw [add_assoc]` | R17 |
| repeated element → `[a, a]` | `rw [List.nodup_iff_sublist] at h; push Not at h` | R18, R19 |
| `[a, a]` → two memberships | `rw [List.cons_sublist_iff] at h`, `rw [List.singleton_sublist] at h` | R20, R21 |
| membership → `s ++ a :: t` | `obtain ⟨s, t, rfl⟩ := List.append_of_mem h` | R22 |
| last element of `l ++ a :: m` | `rw [List.getLast?_append_cons]` | R24 |
| length of a joined list | `simp only [List.length_append, List.length_cons]` | R25 |
| induction on the length | `induction hm : l.length using Nat.strong_induction_on generalizing l with` | R27 |
| case split on a fact | `by_cases h : A` | R28 |
| no repetition → at most `n` elements | `h.length_le_card`, `Fintype.card_fin` | R29, R30 |
| `f = g` for functions | `funext v` | R32 |
| `a = b` from two bounds | `apply le_antisymm` | R33 |
| see the state | infoview | |
