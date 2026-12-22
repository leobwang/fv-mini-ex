# M229 · Next hops chosen on shortest paths cannot loop: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `∀`, `∨`, `have`, `rw`, induction on `ℕ`.
**New here:** a next-hop table as a function, a packet's position after `k` hops as an iterate `nh^[k] v`, and
a *potential*: a natural number that drops at every step and so bounds the number of steps.
`grind` and `try?` are banned here: once `key` (SKELETON, step 2) is written down, `grind` proves both halves
from it. In the induction step for `key`, after the rewrite (R5) and the case split (R6), it closes both cases too.
Those arguments are the exercise.

Every node `v` stores one entry for the destination `d`: its *next hop* `nh v`. A packet for `d` that is at `v`
goes to `nh v`, then to `nh (nh v)`, and so on. Nothing in such a table prevents a *routing loop*, where the
packet comes back to a node it has already visited and then circulates forever.

The *distance labels* `D` prevent it. If `nh v` is the first node on a shortest path from `v` to `d`, then the
distance of `v` is the cost of the first link plus the distance of `nh v`. `Consistent` states exactly this. It
does not say that the labels are the smallest possible, because the proof does not need that. Its first part,
`D d = 0`, is there because it is part of what a distance label means; the proof does not need it either.

There is no list of links: `c` gives a cost to every pair of nodes, and `hc` makes all of them positive. For a pair
without a link, take any positive cost. The proof only looks at the costs `c v (nh v)`.

- With positive link costs, the label drops at every hop until the packet is at `d`. This is the potential.
- With zero costs, the label can stay the same, and the argument breaks. The second theorem shows that the
  statement breaks too.

## How to read an entry

Each entry is one tactic, one lemma or one proof term. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type; in the exercise it is the type `V` of
  nodes.
- Some entries use the guide's toy, a machine that makes parts until it breaks. `f x` is its state one minute
  after state `x`, `m x : ℕ` counts the parts made so far, and `B x` says that it is broken. `Works f m B` says
  that a broken machine stays broken, and that a working one makes at least one part in a minute. In the
  exercise, `nh` works like `f`, "is `d`" works like `B`, and `D` works like `m`, except that `D` goes down.
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `D v` | the distance label of node `v`, a natural number |
| `nh v` | the next hop of node `v` |
| `c v u` | the cost of the link from `v` to `u` |
| `nh^[k] v` | `nh` applied `k` times to `v`: the packet's position after `k` hops |
| `nh^[D v] v` | the same, where the number of hops is the label of `v` |
| `nh (nh^[k] v)` | one more hop after the first `k` |
| `¬nh^[k] v = d` | the same as `nh^[k] v ≠ d` |
| `Fin 3` | the type with the three elements 0, 1, 2 |
| `![1, 0, 2]` | the function on `Fin 3` with `0 ↦ 1`, `1 ↦ 0`, `2 ↦ 2` |
| `fun x x_1 => 0` | the function of two arguments that is always 0; you can write `fun _ _ => 0` |
| `![1, 0, 2] ^[2] 0` | that function applied twice to 0 |

---

## Part 1 · `loop_free`

Statement: with positive link costs and a consistent table, a packet that starts at `v` is at `d` after `D v`
hops, and if a packet returns to `v` after `k > 0` hops, then `v = d`.

### Before the induction

**R1 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: it splits a hypothesis `A ∧ B`. It also works when `h`
is stated with a definition that unfolds to an `∧`. For `A ∧ B ∧ C`, as in `Consistent`, write three names.
Write `_` for a part you do not need.
Placeholders: `{α : Type} (f : α → α) (m : α → ℕ) (B : α → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `h : Works f m B ⊢ G` | `hB : ∀ (x : α), B x → B (f x), hm : ∀ (x : α), ¬B x → m x < m (f x) ⊢ G` |

### Induction on the number of hops

**R2 · `induction k with | zero => … | succ k ih => …`** changes the **goal list**: one goal for `0` and one for
`k + 1`, where `ih` is the claim for `k`. Write the tactics for each case after its `=>`. (The guide writes `?_`
there and proves the cases afterwards, so that the infoview shows both goals at once.) Placeholders:
`(Q : ℕ → Prop) (k : ℕ)`.

| Before | After |
|---|---|
| `k : ℕ ⊢ Q k` | `⊢ Q 0`, `ih : Q k ⊢ Q (k + 1)` |

**R3 · `left`** and **`right`** change the **goal**: they choose which side of an `∨` to prove. Placeholders:
`(A B : Prop)`.

| Before | After `left` | After `right` |
|---|---|---|
| `⊢ A ∨ B` | `⊢ A` | `⊢ B` |

**R4 · `exact le_rfl`** **closes** `a ≤ a`, also when the two sides are equal only by computation: `f^[0] x`
computes to `x`, and `n + 0` computes to `n`. Placeholders: `{α : Type} (f : α → α) (m : α → ℕ) (x : α)`.

| Before | After |
|---|---|
| `⊢ m (f^[0] x) + 0 ≤ m x` | no goals |

**R5 · `rw [Function.iterate_succ_apply']`** changes the **goal**. The lemma is `f^[k + 1] x = f (f^[k] x)`: it
splits off the last step. `rw` rewrites every copy of `f^[k + 1] x`. Mind the prime (Traps). Placeholders:
`{α : Type} (f : α → α) (x : α) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (f^[k + 1] x)` | `⊢ P (f (f^[k] x))` |

**R6 · `by_cases hw : A`** changes the **goal list**: the same goal twice, once with `hw : A` and once with
`hw : ¬A`. Placeholders: `(A G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hw : A ⊢ G`, `hw : ¬A ⊢ G` |

### Collecting facts for `omega`

**R7 · `have hb := h.resolve_left hn`** changes the **context**: an `∨` whose left side is false gives its right
side. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B, hn : ¬A ⊢ G` | `hb : B ⊢ G` |

**R8 · `have h1 := h _ hx`** changes the **context**: it applies a "for every" fact to one element. Lean reads the
`_` off the type of `hx`. When no such `hx` follows, as with `hc : ∀ v u, 0 < c v u`, write the elements
yourself: `h x y`. Placeholders: `{α : Type} (Q R : α → Prop) (r : α → α → ℕ) (G : Prop) (x y : α)`.

| Before | After |
|---|---|
| `h : ∀ (y : α), Q y → R y, hx : Q x ⊢ G` | `h1 : R x ⊢ G` |
| `h : ∀ (a b : α), 0 < r a b ⊢ G` | `h1 : 0 < r x y ⊢ G` |

`x ≠ d` and `¬x = d` are the same proposition, so `hw : ¬nh^[k] v = d` can be the argument of
`hstep : ∀ (v : V), v ≠ d → …`.

**R9 · `omega`** **closes** linear arithmetic over `ℕ` and `ℤ` from the hypotheses that are `=`, `≤` or `<`
between numbers, also under `¬`, `∧` and `∨`. It treats a term such as `m x` as an unknown number. It also closes any
goal when the numbers in the hypotheses contradict each other.
Placeholders: `{α : Type} (m : α → ℕ) (x y : α) (r k n : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h1 : m x + k ≤ n, h2 : m x = r + m y, h3 : 0 < r ⊢ m y + (k + 1) ≤ n` | no goals |
| `hk : 0 < k, h : n + k ≤ n ⊢ G` | no goals |

### Using the general fact

**R10 · `rcases h x n with h1 | h1`** changes the **goal list**: it applies the general fact to the `x` and `n` you
need, and gives one goal per side of the `∨`. Placeholders:
`{α : Type} (A B : α → ℕ → Prop) (G : Prop) (x : α) (n : ℕ)`.

| Before | After |
|---|---|
| `h : ∀ (y : α) (k : ℕ), A y k ∨ B y k ⊢ G` | `h1 : A x n ⊢ G`, `h1 : B x n ⊢ G` |

**R11 · `by_contra hn`** changes the **goal and the context**: assume the goal is false and look for a
contradiction. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ A` | `hn : ¬A ⊢ False` |

**R12 · `rw [hv] at h`** changes the **context**: it replaces the left side of `hv` by its right side inside `h`.
Placeholders: `{α : Type} (f : α → α) (x : α) (k : ℕ) (P : α → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `hv : f^[k] x = x, h : P (f^[k] x) ⊢ G` | `h : P x ⊢ G` |

### Worked combinations (on the machine)

**W1: nothing can stop the machine.** If it makes at least 2 parts every minute, it has made at least `2 * k`
after `k` minutes. In the second case of the induction, R5 brings the goal to the form that `ih` talks about.
Then R8 (`hm (f^[k] x)`) and R9.

| Before R5 | After R5 |
|---|---|
| `ih : m x + 2 * k ≤ m (f^[k] x) ⊢ m x + 2 * (k + 1) ≤ m (f^[k + 1] x)` | `⊢ m x + 2 * (k + 1) ≤ m (f (f^[k] x))` |

**W2: with a stopping condition, the claim is an `∨`.** Here `Q x` says that the machine is clean. A working minute
keeps it clean (`hQ`), but nothing is known about the minute in which it breaks, so "it is clean after `k` minutes"
cannot be proved. The claim that survives the induction is "it is broken, or it is clean". After R5, R6 asks
whether the machine was broken already:

| After R5 | After `by_cases hw : B (f^[k] x)` |
|---|---|
| `⊢ B (f (f^[k] x)) ∨ Q (f (f^[k] x))` | the same goal twice, with `hw : B (f^[k] x)` and with `hw : ¬B (f^[k] x)` |

In the first case choose `left`: a broken machine stays broken. In the second choose `right`, and use R7 to get what
`ih` says about a working machine:

| After `right` | After R7 |
|---|---|
| `⊢ Q (f (f^[k] x))` | `hq : Q (f^[k] x) ⊢ Q (f (f^[k] x))` |

W1 counts and cannot stop; W2 can stop and does not count. `key` in the exercise does both.

**W3: choosing the number in a general fact.** The machine never makes more than `n` parts, and `key` says that after
`k` minutes it is broken or has made at least `k` parts. To show that it breaks at some point, pick a number of
minutes that rules out the right side, here `n + 1`. Then R10, and on the right side R8 (the bound, for
`f^[n + 1] x`) and R9:

| Goal | After R13 with `n + 1` | Right side of R10, after R8 |
|---|---|---|
| `⊢ ∃ k, B (f^[k] x)` | `⊢ B (f^[n + 1] x)` | `h : m x + (n + 1) ≤ m (f^[n + 1] x), h1 : m (f^[n + 1] x) ≤ n ⊢ B (f^[n + 1] x)` |

---

## Part 2 · `zero_cost_loops`

Statement: there are costs, labels and a table on the three nodes 0, 1, 2 that are consistent for destination 2,
although `nh 0 ≠ 0` and a packet that starts at node 0 is back there after two hops.

**R13 · `refine ⟨a, b, ?_, ?_⟩`** changes the **goal list**: it gives the witnesses of `∃ x y, …` and leaves one goal
per `?_`. A witness that is a function can be `fun _ => 0` (always 0, or `fun _ _ => 0` for two arguments) or a
list of values such as `![1, 1]`. Placeholders: `(Q : (Fin 2 → ℕ) → Prop) (R : (Fin 2 → Fin 2) → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ w g, Q w ∧ R g` | `⊢ Q fun x => 0`, `⊢ R ![1, 1]` |

**R14 · `decide`** **closes** a statement that a finite computation settles, including `∀ i : Fin n`. It does not
look inside your own definitions, so `unfold` them first. The example has
`def Flat (w : Fin 2 → ℕ) : Prop := ∀ i j, w i = w j`.

| Before | After `unfold Flat` | After `decide` |
|---|---|---|
| `⊢ Flat ![4, 4]` | `⊢ ∀ (i j : Fin 2), ![4, 4] i = ![4, 4] j` | no goals |
| `⊢ ![1, 1] ^[3] 0 = 1` | not needed | no goals |

---

## Traps

- A spec theorem ends in `:=`, and the hole is the `sorry` after `-- END SPEC`. Replace it with `by` and
  indented tactics. Without `by`, Lean says "Unknown identifier `exact`" (or whichever tactic comes first).
- Do not drop the left side of `key`. The packet stays at `d` once it is there, so its label stops dropping, and
  `D (nh^[k] v) + k ≤ D v` alone is false for large `k`.
- Without the prime, `rw [Function.iterate_succ_apply]` gives `nh^[k] (nh v)`. Then `rw [hw]` with
  `hw : nh^[k] v = d` fails with "Did not find an occurrence of the pattern".
- `omega` does not apply `hc : ∀ v u, 0 < c v u`. Without `hpos` it fails with "omega could not prove the goal"
  and lists `c (nh^[k] v) (nh (nh^[k] v))` as an unknown that may be 0.
- `omega` can split an `∨` between facts about numbers, but it ignores facts about anything else. From
  `h : v = d ∨ D v + k ≤ D v` it cannot prove `v = d`, because `v` and `d` are nodes. Split the `∨` first (R10):
  the left case is `v = d` itself, and in the right case the numbers contradict each other.
- `rw [hv] at key` fails with "Did not find an occurrence of the pattern": `key` still begins with `∀ v k`, and
  `rw` cannot rewrite under it. Apply `key` to `v` and `k` first.
- `decide` on `Consistent …` fails with "failed to synthesize Decidable (Consistent …)". Unfold it first.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| name the parts of an `∧` | `obtain ⟨_, h2, h3⟩ := h` | R1 |
| state a fact to use later | `have key : ∀ v k, … := by` | TACTIC_STATES |
| induct on the number of steps | `induction k with`, then `\| zero => …` and `\| succ k ih => …` | R2 |
| choose a side of `∨` | `left`, `right` | R3 |
| `a ≤ a`, up to computation | `exact le_rfl` | R4 |
| split off the last step | `rw [Function.iterate_succ_apply']` | R5 |
| is it true or not? | `by_cases hw : A` | R6 |
| an `∨` whose left side is false | `have hb := h.resolve_left hn` | R7 |
| apply a "for every" fact | `have h1 := h _ hx`, or `h x y` | R8 |
| `ℕ` equalities and inequalities | `omega` | R9 |
| one goal per side of an `∨` | `rcases h x n with h1 \| h1` | R10 |
| prove by contradiction | `by_contra hn` | R11 |
| rewrite inside a hypothesis | `rw [hv] at h` | R12 |
| give an example for `∃` | `refine ⟨a, b, ?_, ?_⟩` | R13 |
| constant function, table of values | `fun _ => 0`, `![1, 1]` | R13 |
| finite computation | `unfold D`, then `decide` | R14 |
| see the state | infoview | |
