# M230 · Updating routes destination-first keeps every packet delivered: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `have`, `rw`, `∃`, `∨`, `if`, induction on `ℕ`.
**New here:** a routing table as a function that is applied again and again (`f^[k]`), strong induction on
a rank, and a counterexample made of concrete functions on `Fin 3`.

A *next-hop table* tells every switch which switch gets the packet next. All tables here are for one
destination `d`, so a table is a function `f : V → V`, and a packet from `v` visits `v`, `f v`, `f (f v)`, ….
It is delivered if one of these is `d`.

A *rank* for a table is a natural number per switch that drops at every hop, for example the number of hops
left. A table with a rank has no loop, because a natural number cannot drop forever.

A routing change replaces `old` by `new`, but the switches do not change at the same instant. In between,
some use `old` and some use `new`, and this *mixed* table can have a loop although neither table has one. The
*destination-first* order avoids that: a switch changes only after its new next hop has changed, or if its new
next hop is `d`. So at every moment the new next hop of an updated switch is updated or is `d`. That is
`DestFirst`.

`ro` and `rn` rank different tables. When a packet leaves a switch that is not updated, `ro` drops, but `rn`
may grow, so neither rank covers the whole trip. The trip has two phases instead: first old hops, then,
from the first updated switch on, only new hops.

## How to read an entry

Each entry is one tactic, one lemma or one proof term. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `Q x` is a statement about `x` that you want to prove.
- Placeholders are written as Lean binders. `{α : Type}` is any type, such as the exercise's `V`.
- Four toy definitions stand in for the exercise's. `AllReach a f` says that repeating `f` leads from every
  start to `a`. `cap n` is `if n ≤ 10 then n else 10`. `Moves a f` says that `f x ≠ x` for every `x ≠ a` in
  `Fin 3`. `pour` takes one cup out of a pair of jugs, and `cups` counts the cups left.
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `f^[k] v` | `f` applied `k` times to `v`: where a packet from `v` is after `k` hops. `f^[0] v` is `v` |
| `f^[k] (f v)` | one hop from `v`, then `k` more |
| `f (f^[k] v)` | `k` hops from `v`, then one more |
| `mixed old new upd v` | the next hop of `v` now: `new v` if `v` is updated, and `old v` if not |
| `upd v = true` | switch `v` is updated. `upd` is a function to `Bool` |
| `¬v = d` | the same as `v ≠ d` |
| `![a, b, c]` | the function on `Fin 3` with `0 ↦ a`, `1 ↦ b`, `2 ↦ c` |
| `![1, 2, 2] v` | that function applied to `v` |
| `∀ m < n, …` | for every `m` with `m < n` |
| `hn.2` | the second part of `hn : A ∧ B`; also when `hn` is stated with a definition such as `Ranked` |

---

## Part 1 · `ordered_update_delivers`

Statement: `old` has rank `ro`, `new` has rank `rn`, and the set of updated switches satisfies `DestFirst`.
Then the mixed table leads from every switch to `d`.

### Induction on a rank

**R1 · `intro x`** changes the **goal and the context**: it takes an arbitrary `x`. It also works when a
definition hides the `∀`, as `AllReach` does here and `Delivers` does in the exercise. Placeholders:
`{α : Type} (a : α) (f : α → α)`.

| Before | After |
|---|---|
| `⊢ AllReach a f` | `x : α ⊢ ∃ k, f^[k] x = a` |

**R2 · `induction hr : r x using Nat.strong_induction_on generalizing x with`**, then `| _ n ih => …`, changes
the **context**. This is *strong* induction on the number `r x`: you may use the statement for every
element whose `r` is smaller, not only for `n - 1`. `hr :` keeps the link between `n` and `r x`.
`generalizing x` makes `ih` speak about every element, not only about this `x`. Placeholders:
`{α : Type} (r : α → ℕ) (Q : α → Prop) (x : α)`.

| Before | After |
|---|---|
| `⊢ Q x` | `n : ℕ, ih : ∀ m < n, ∀ (x : α), r x = m → Q x, x : α, hr : r x = n ⊢ Q x` |

**R3 · `subst hr`** changes the **context**: it uses up the equation and writes `r x` for `n` everywhere.
Placeholders: as in R2, with `(n : ℕ)`.

| Before | After |
|---|---|
| `ih : ∀ m < n, ∀ (y : α), r y = m → Q y, hr : r x = n ⊢ Q x` | `ih : ∀ m < r x, ∀ (y : α), r y = m → Q y ⊢ Q x` |

**R4 · `by_cases hd : x = a`** changes the **goal list**: the same goal twice, once with `hd : x = a` and once
with its negation. Any proposition works, for example `by_cases hv : upd v = true`. Placeholders:
`{α : Type} (a x : α) (Q : α → Prop)`.

| Before | After |
|---|---|
| `⊢ Q x` | `hd : x = a ⊢ Q x`, `hd : ¬x = a ⊢ Q x` |

**R5 · `exact ⟨0, hd⟩`** **closes** the goal when `x` is `a` already: zero steps are enough, because `f^[0] x`
is `x` by computation. Placeholders: `{α : Type} (a x : α) (f : α → α)`.

| Before | After |
|---|---|
| `hd : x = a ⊢ ∃ k, f^[k] x = a` | no goals |

### One hop

**R6 · `have hc : cap n = n := if_pos h`** changes the **context**: it adds the value of a definition by `if`.
`if_pos` takes a proof of the condition and gives the `then` branch. `if_neg` takes a proof of its negation and
gives the `else` branch. Lean unfolds the definition because you wrote the equation yourself. Placeholders:
`(n : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : n ≤ 10 ⊢ P (cap n)` | `h : n ≤ 10, hc : cap n = n ⊢ P (cap n)` |
| `h : ¬n ≤ 10 ⊢ P (cap n)` | `h : ¬n ≤ 10, hc : cap n = 10 ⊢ P (cap n)`, by `if_neg h` |

**R7 · `rcases hu x hx with h | h`** changes the **goal list**: `hu x hx` applies the "for every" fact `hu` to
`x` and to the proof `hx` of its premise. The result is an `∨`, and you get one goal per side. If there are
two premises, give two proofs. Placeholders: `{α : Type} (A B C : α → Prop) (x : α) (G : Prop)`.

| Before | After |
|---|---|
| `hu : ∀ (y : α), A y → B y ∨ C y, hx : A x ⊢ G` | `h : B x ⊢ G`, `h : C x ⊢ G` |

**R8 · `ih (r y) hlt y rfl`** is the induction hypothesis of R3 for one element `y`. Its arguments are, in order,
the smaller rank, the proof that it is smaller, the element, and the proof of `r y = r y`. If `Q` starts
with a premise `… →`, give its proof as one more argument. You can use the term in a `have`, as here, or in an
`exact` or `obtain`. Placeholders: `{α : Type} (r : α → ℕ) (Q : α → Prop) (x y : α) (G : Prop)`.

| Before | After `have hy := ih (r y) hlt y rfl` |
|---|---|
| `ih : ∀ m < r x, ∀ (z : α), r z = m → Q z, hlt : r y < r x ⊢ G` | `hy : Q y ⊢ G` |

### Counting steps

**R9 · `obtain ⟨k, hk⟩ := h`** changes the **context**: it takes the number out of an `∃`. The term after `:=`
can also be an application, such as the one in R8. Placeholders: `{α : Type} (a x : α) (f : α → α) (G : Prop)`.

| Before | After |
|---|---|
| `h : ∃ k, f^[k] x = a ⊢ G` | `k : ℕ, hk : f^[k] x = a ⊢ G` |

**R10 · `refine ⟨k + 1, ?_⟩`** changes the **goal**: you give the number, and its property is left to prove.
Placeholders: `{α : Type} (a x : α) (f : α → α) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ ∃ j, f^[j] x = a` | `⊢ f^[k + 1] x = a` |

**R11 · `rw [Function.iterate_succ_apply]`** changes the **goal**. The lemma is `f^[k + 1] x = f^[k] (f x)`: it
splits off the **first** step. Placeholders: `{α : Type} (f : α → α) (x : α) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (f^[k + 1] x)` | `⊢ P (f^[k] (f x))` |

### Worked combination (W1, not the exercise's objects)

**W1: one induction on a rank.** Pouring out one cup at a time empties both jugs: `AllReach (0, 0) pour`. The
rank is `cups`. The guide's lemma `cups_pour p hd` says that it drops. After R1, R2 and R3, the second goal
of R4 is

```lean-goal
⊢ ∃ k, pour^[k] p = (0, 0)
```

R8 and R9 give `hk : pour^[k] (pour p) = (0, 0)`. Then R10 and R11:

```lean-goal
⊢ pour^[k + 1] p = (0, 0)
⊢ pour^[k] (pour p) = (0, 0)
```

The exercise needs this shape twice, once per phase. There the hop is `mixed old new upd v`, so a further
`rw [hm]`, with the fact of R6, turns it into `new v` or `old v`.

---

## Part 2 · `unordered_update_loops`

Statement: on three switches with destination 2, there are two tables, each with a rank, and a set of updated
switches such that the mixed table does **not** deliver from every switch. The hypotheses are those of Part 1
without `DestFirst`, so Part 1 is false without it.

### Giving the functions

**R12 · `refine ⟨![1, 2, 2], ?_, ?_⟩`** changes the **goal list**: it gives the function and leaves one goal per
`?_`. For several functions, list them in the order of the `∃`. A `Bool` function is written
`![false, true, false]`. Placeholders: `(A B : (Fin 3 → Fin 3) → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ f, A f ∧ B f` | `⊢ A ![1, 2, 2]`, `⊢ B ![1, 2, 2]` |

**R13 · `unfold D`, then `decide`** changes the **goal**, then **closes** it. `unfold` replaces the name by its
body, and `decide` evaluates the statement for each of the three elements.

| Before | After `unfold Moves` | After `decide` |
|---|---|---|
| `⊢ Moves 1 ![2, 1, 0]` | `⊢ ∀ (x : Fin 3), x ≠ 1 → ![2, 1, 0] x ≠ x` | no goals |

**R14 · `intro h`** on a negation changes the **goal and the context**: `¬A` means `A → False`. Placeholders:
`(A : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬A` | `h : A ⊢ False` |

### Something that holds after every number of steps

`decide` cannot check infinitely many `k`. Find a property of the position that every hop keeps, and prove it by
induction on `k`.

**R15 · `induction k with`**, then `| zero => …` and `| succ k ih => …`, changes the **goal list**: one goal for
`0`, and one for `k + 1` with the statement for `k` as `ih`. Placeholders: `(Q : ℕ → Prop) (k : ℕ)`.

| Before | After |
|---|---|
| `k : ℕ ⊢ Q k` | `⊢ Q 0`, `k : ℕ, ih : Q k ⊢ Q (k + 1)` |

**R16 · `rw [Function.iterate_succ_apply']`** changes the **goal**. The lemma, with a prime at the end, is
`f^[k + 1] x = f (f^[k] x)`: it splits off the **last** step. Then `ih` speaks about the argument of `f`.
Placeholders: `{α : Type} (f : α → α) (x : α) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (f^[k + 1] x)` | `⊢ P (f (f^[k] x))` |

**R17 · `decide`** **closes** an `∨` of equations between concrete values: it computes both sides, and it finds
the true one itself. Here it computes through the definition of `cap`. The second row starts with a case split:
`t <;> u` runs `u` on every goal that `t` leaves, so one line rewrites both cases, and a further `<;> decide`
closes both.

| Before | After |
|---|---|
| `⊢ cap 12 = 10 ∨ cap 12 = 11` | no goals, by `decide` |
| `h : x = 3 ∨ x = 12 ⊢ cap x = 3 ∨ cap x = 10` | `⊢ cap 3 = 3 ∨ cap 3 = 10`, `⊢ cap 12 = 3 ∨ cap 12 = 10`, by `rcases h with h0 \| h0 <;> rw [h0]` |

**R18 · `rw [h0] at hk`**, then **`exact absurd hk (by decide)`** changes the **context**, then **closes** any goal.
`absurd` takes a statement and a proof of its negation. Here `hk` is a false equation between numerals, and
`decide` proves that it is false. Placeholders: `(x : Fin 4) (G : Prop)`.

| Before | After `rw [h0] at hk` | After `exact …` |
|---|---|---|
| `h0 : x = 1, hk : x = 3 ⊢ G` | `h0 : x = 1, hk : 1 = 3 ⊢ G` | no goals |

### Worked combination (W2, not the exercise's objects)

**W2: a goal that is never reached.** `add2 n` is `n + 2`. Starting from 1 it never reaches 4, because the number
stays odd. The induction step, before and after R16:

```lean-goal
⊢ add2^[k + 1] 1 % 2 = 1
⊢ add2 (add2^[k] 1) % 2 = 1
```

With `hodd : ∀ k, add2^[k] 1 % 2 = 1` proved, assume `h : AllReach 4 add2` (R14) and use it for the start 1 with
`obtain ⟨k, hk⟩ := h 1` (R9). Then `hodd k` becomes `4 % 2 = 1` after `rw [hk]`, which is false (R18).

---

## Traps

- Without `generalizing x`, R2 gives `ih : ∀ m < n, r x = m → Q x`. It speaks only about the `x` you started
  with, so it says nothing about the next hop.
- Without `hr :`, R2 gives `ih : ∀ m < n, ∀ (x : α), Q x`, and nothing links `n` to `x`. You can no longer
  prove `m < n` for the rank of the next hop.
- The first explicit argument of `ih` is the rank, not the element. With `r : ℕ → ℕ`, `ih y hlt` fails with
  "Application type mismatch: The argument `hlt` has type `r y < r x` but is expected to have type `y < r x`".
  Lean can also find the rank and the element: `ih _ hlt _ rfl`.
- `rw [if_pos h]` cannot see an `if` inside a definition: "Did not find an occurrence of the pattern
  `if n ≤ 10 then ?m.9 else ?m.10` in the target expression `P (cap n)`". Use R6.
- The two iterate lemmas differ by a prime. With the primed one in Part 1, `exact hk` fails: `hk` has type
  `f^[k] (f x) = a` "but is expected to have type `f (f^[k] x) = a`". With the unprimed one in Part 2, the goal
  becomes `m^[k] (m 0) = 0 ∨ …`, and `ih` does not speak about that.
- `decide` alone on `Moves 1 ![2, 1, 0]` gives "failed to synthesize `Decidable (Moves 1 ![2, 1, 0])`". It does
  not look inside a definition of a statement, so `unfold` it first (R13). It does compute functions such as
  `cap` (R17).
- The third goal of Part 2 has a `∃ k : ℕ`, which `decide` cannot search. That is why it needs `hinv`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| start on "from every `x`" | `intro x` | R1 |
| strong induction on a rank | `induction hr : r x using Nat.strong_induction_on generalizing x with`, then `\| _ n ih => …` | R2 |
| replace `n` by `r x` | `subst hr` | R3 |
| is `x` equal to `a`? | `by_cases hd : x = a` | R4 |
| already there | `exact ⟨0, hd⟩` | R5 |
| the value of a definition by `if` | `have hc : D x = … := if_pos h` (or `if_neg h`) | R6 |
| use a fact that ends in `∨` | `rcases hu x hx with h \| h` | R7 |
| use the strong induction hypothesis for `y` | `ih (r y) hlt y rfl` | R8 |
| take `k` out of `∃ k, …` | `obtain ⟨k, hk⟩ := h` | R9 |
| give the number of steps | `refine ⟨k + 1, ?_⟩` | R10 |
| split off the first step | `rw [Function.iterate_succ_apply]` | R11 |
| give concrete functions | `refine ⟨![1, 2, 2], ?_, ?_⟩` | R12 |
| finite check behind a definition | `unfold D`, then `decide` | R13 |
| prove `¬A` | `intro h` | R14 |
| "for every `k`" | `induction k with`, then `\| zero => …` and `\| succ k ih => …` | R15 |
| split off the last step | `rw [Function.iterate_succ_apply']` | R16 |
| an `∨` between concrete values | `decide` | R17 |
| the same steps in every case | `rcases h with h0 \| h0 <;> rw [h0] <;> decide` | R17 |
| a false equation between numerals | `exact absurd hk (by decide)` | R18 |
| see the state | infoview | |
