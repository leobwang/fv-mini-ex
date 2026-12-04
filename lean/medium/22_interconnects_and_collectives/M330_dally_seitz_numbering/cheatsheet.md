# M330 · Dally–Seitz with a channel numbering: no circular wait: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `intro`, `exact`, `have`, `rw`. The CDG vocabulary of
the topic warm-up E173: `Relation.TransGen` with its constructors `single` and `tail`, and `Acyclic`.
**New here:** induction on a chain (`induction` on a `Relation.TransGen` hypothesis), Mathlib's
`Finset` with `Finset.exists_max_image`, the extremal argument, `rintro`/`obtain` patterns, `rw … at`,
and `omega`. And the Dally–Seitz theorem itself:

A router network deadlocks when a set of packets each hold a channel and wait for a channel that
another packet of the set holds: a circular wait. The channel dependency graph (CDG) `dep c c'` lists
the pairs "a packet holding `c` may request `c'`", as the routing function allows them. Dally and Seitz
(1987) showed that routing is deadlock-free when its CDG is acyclic. The standard way to show
acyclicity is a **numbering**: a `rank : C → ℕ` that strictly increases along every dependency, so
every packet always requests a higher-numbered channel than the one it holds. XY routing on a mesh
and dateline virtual channels on a ring (M331, M332) are both proved deadlock-free this way.

| Name | Definition | Meaning |
|---|---|---|
| `dep c c'` | a parameter `C → C → Prop` | a packet holding channel `c` may request channel `c'` next |
| `hrank` | `∀ c c', dep c c' → rank c < rank c'` | `rank` is a Dally–Seitz numbering of the CDG |
| `Acyclic dep` | `∀ c, ¬ Relation.TransGen dep c c` | no channel depends on itself through a chain |
| `held p`, `wants p` | parameters `P → C` | the channel packet `p` holds, and the one it requests |
| `hdep` | `∀ p, dep (held p) (wants p)` | every request is a CDG edge |
| `Deadlock held wants S` | `S.Nonempty ∧ ∀ p ∈ S, ∃ q ∈ S, held q = wants p` | the packets of `S` wait on each other in a circle |

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- The entries use the guide's own objects, not the exercise's. `r Q : C → C → Prop` are any two
  relations, `f` any function into the natural numbers (`f : β → ℕ` in R6 and R8–R9, `f : ℕ → ℕ` in
  R3–R4), `G : Prop` any goal, and a hypothesis
  such as `(hs : ∀ x y, r x y → Q x y)` a fact the example uses to finish.
- Placeholders are written as Lean binders. `{C : Type}` and `{β : Type}` are any types.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Relation.TransGen dep a b` | a chain of one or more `dep` steps leads from `a` to `b` |
| `b✝`, `c✝`, `a✝` | names Lean made up and you cannot type: the chain's new end points and premises after `induction` (R1) |
| `a_ih✝` | the induction hypothesis of the `tail` case, unnamed (name it with R2) |
| `case single`, `case tail` | the goals for the two constructors of the chain |
| `Finset P` | a finite set of packets |
| `S.Nonempty` | `S` has at least one element (`Finset.Nonempty S`) |
| `∀ p ∈ S, ∃ q ∈ S, …` | for every packet `p` of `S` there is a packet `q` of `S` with … |
| `¬Deadlock held wants S` | `Deadlock held wants S → False` |
| `this` | the name `have` gives a fact when you write none: `have := e` |

---

## Part 1 · `numbering_acyclic`

Statement: if `rank` strictly increases along `dep`, then `Acyclic dep`. A cycle `c → … → c` would make
`rank c < rank c`. To get there you need the general fact that `rank` grows along every chain, which is
an induction on the chain. State it for two end points `a`, `b` (Traps: `induction` refuses a chain
from `c` to `c`).

### Induction on a chain

**R1 · `induction h`** with `h : Relation.TransGen r a b` changes the **goal list**: one goal per
constructor. In `single` the chain is one step from `a` to a fresh end point `b✝`. In `tail` it is a
shorter chain from `a` to `b✝`, then one step from `b✝` to the fresh end point `c✝`, and the induction
hypothesis says the goal already holds for the shorter chain. Placeholders: `{C : Type}
(r Q : C → C → Prop) (a b : C)`. The new hypotheses have no usable names; `‹_›` in the guide means "a
hypothesis of the right type". R2 names them.

| Before | After |
|---|---|
| `h : Relation.TransGen r a b ⊢ Q a b` | `b✝ : C, a✝ : r a b✝ ⊢ Q a b✝`, `a✝¹ : Relation.TransGen r a b✝, a✝ : r b✝ c✝, a_ih✝ : Q a b✝ ⊢ Q a c✝` |

**R2 · `induction h with | single hab => … | tail _ hbc ih => …`** gives the same two goals and names
the premises. Each alternative line lists one constructor's explicit premises in order; `_` skips one.
The tactics after `=>` must close that goal. The end points `b✝`, `c✝` stay unnamed, which is fine:
you only use them through `_`.

| Constructor | Premises in R1's goal | Named by `with` |
|---|---|---|
| `single` | `a✝ : r a b✝` | `hab` |
| `tail` | `a✝¹ : Relation.TransGen r a b✝`, `a✝ : r b✝ c✝`, `a_ih✝ : Q a b✝` | `_`, `hbc`, `ih` |

**R3 · `exact lt_trans hxy hyz`** **closes** the goal `f x < f z`. The lemma is
`lt_trans : a < b → b < c → a < c`. In the `tail` case, the induction hypothesis is the first `<` and
`hrank` at the last step is the second. Placeholders: `(f : ℕ → ℕ) (x y z : ℕ)`.

| Before | After |
|---|---|
| `hxy : f x < f y, hyz : f y < f z ⊢ f x < f z` | no goals |

**R4 · `omega`** **closes** a goal of linear arithmetic over `ℕ` or `ℤ` (`+`, `-`, `*` by a numeral,
`<`, `≤`, `=`), using the hypotheses. `False` counts as such a goal when the hypotheses contradict each
other. A term it cannot read, such as `f c`, becomes an unknown number. Placeholders: `(f : ℕ → ℕ)
(c : ℕ)`.

| Before | After |
|---|---|
| `h : f c < f c ⊢ False` | no goals |

---

## Part 2 · `numbering_no_deadlock`

Statement: under a numbering, no nonempty finite set `S` of packets is in circular wait. The extremal
argument: let `p ∈ S` hold the channel of largest rank among the channels held in `S`. Its request
`wants p` ranks higher (`hrank`, `hdep p`). Some `q ∈ S` holds `wants p`, so `rank (held q)` is bigger
than `rank (held p)`, which contradicts the choice of `p`.

### Unpacking the configuration

**R5 · `rintro ⟨h1, h2⟩`** changes the **goal and the context**. `¬ D` means `D → False`, so `rintro`
assumes `D`. When `D` is defined as `A ∧ B` (as `Both A B` is in the guide, and `Deadlock` in the
exercise), it looks through the definition and splits the `∧` into two hypotheses. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬Both A B` | `h1 : A, h2 : B ⊢ False` |

### The extremal choice

**R6 · `obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s f hs`** changes the **context**: it adds an
element `x` of `s` where `f` is largest. The lemma is
`Finset.exists_max_image (s : Finset β) (f : β → α) (h : s.Nonempty) : ∃ x ∈ s, ∀ x' ∈ s, f x' ≤ f x`,
for any `α` with a linear order (`ℕ`, `ℤ`, `ℝ`). `f` can be a `fun`: `(fun p => rank (held p))`, and
`hmax` then reads `∀ x' ∈ S, rank (held x') ≤ rank (held p)`, already simplified.
Placeholders: `{β : Type} (s : Finset β) (f : β → ℕ) (hs : s.Nonempty)`.

| Before | After |
|---|---|
| `hs : s.Nonempty ⊢ G` | `x : β, hx : x ∈ s, hmax : ∀ x' ∈ s, f x' ≤ f x ⊢ G` |

**R7 · `obtain ⟨y, hy, hxy⟩ := h x hx`** changes the **context**. `h x hx` applies
`h : ∀ x ∈ s, ∃ y ∈ s, R x y` at `x` (with `hx : x ∈ s`), giving `∃ y ∈ s, R x y`, and `obtain` names
the witness, its membership and its property. Placeholders: `{β : Type} (s : Finset β)
(R : β → β → Prop) (x : β) (hx : x ∈ s)`.

| Before | After |
|---|---|
| `h : ∀ x ∈ s, ∃ y ∈ s, R x y ⊢ G` | `y : β, hy : y ∈ s, hxy : R x y ⊢ G` |

### Comparing ranks

**R8 · `have h1 := hr _ _ (hd x)`** changes the **context**: it adds a ∀-hypothesis applied to
arguments, with the type Lean computes (no type written). Each `_` is an argument Lean fills from the
later ones: `hd x : r (g x) (k x)` fixes both. Placeholders: `{β : Type} (r : β → β → Prop)
(g k : β → β) (f : β → ℕ) (x : β)`.

| Before | After |
|---|---|
| `⊢ f (g x) < f (k x)` | `h1 : f (g x) < f (k x) ⊢ f (g x) < f (k x)` |

**R9 · `rw [he] at h`** changes the **context**: it rewrites the hypothesis `h` with `he : a = b`,
replacing `a` by `b` there. The goal is unchanged. Placeholders: `{β : Type} (f : β → ℕ) (a b : β)
(n : ℕ)`.

| Before | After |
|---|---|
| `h : f a ≤ n ⊢ f b ≤ n` | `h : f b ≤ n ⊢ f b ≤ n` |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: a chain of "+2" hops keeps the parity.** `skip2 a b` is `b = a + 2` on `ℕ`. Induction on the
chain (R2); in each case unfold the step with `rw [skip2] at …` (R9) so `omega` (R4) can read it. The
statement has two different end points, so `induction` starts:

```lean-goal
⊢ a % 2 = b % 2
```

**W2: no nonempty finite set of naturals is closed under `+ 1`.** The hypotheses are
`hne : s.Nonempty` and `hup : ∀ n ∈ s, n + 1 ∈ s`. R6 with `(fun n => n)` picks the largest element `m`,
R8 applies maximality at `m + 1` (in `s` because `s` is closed), and R4 sees `m + 1 ≤ m`:

```lean-goal
⊢ False
```

---

## Traps

- `induction h` with `h : Relation.TransGen dep c c` (both ends the same variable, as after `intro c h`)
  fails with *Type mismatch when assigning motive*. Induction replaces the end point by a fresh one,
  and `c` is also the start. Prove the fact for two end points first (`have key : ∀ a b, …`), then use
  it at `c c`.
- `omega` does not use equations between channels. With `hqp : held q = wants p`, it still treats
  `rank (held q)` and `rank (wants p)` as two unrelated numbers and reports a counterexample. Rewrite
  first: `rw [hqp] at h2` (R9).
- Choose the packet whose **held** channel has the **largest** rank. With the smallest one
  (`Finset.exists_min_image`) there is no contradiction: the packet it waits for is higher, as allowed.
- The stuck set is a `Finset` for a reason. An infinite set of packets can wait forever without a
  cycle: packet `n` holds channel `n` and wants channel `n + 1`, with `rank = id` on `ℕ`. No largest
  element exists there, and W2 fails for all of `ℕ`.
- `Deadlock` includes `S.Nonempty`: the empty set satisfies the waiting clause vacuously, and
  `Finset.exists_max_image` needs `hne`.
- An alternative with `induction … with` must close its goal: leaving `| single hab => skip` is an
  *unsolved goals* error at that line.
- In `have key : … := by`, indent the proof lines further than `have`. Otherwise they run against the
  outer goal (TACTIC_STATES, "Adding facts").

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact along every chain `a → … → b` | `intro a b h; induction h with \| single hab => … \| tail _ hbc ih => …` | R1, R2 |
| chain two strict inequalities | `exact lt_trans ih (…)` | R3 |
| `x < x`, or contradictory linear facts | `omega` | R4 |
| assume `¬ D` with `D := A ∧ B` | `rintro ⟨h1, h2⟩` | R5 |
| the element of a nonempty `Finset` with the largest `f` | `obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s f hs` | R6 |
| use `∀ x ∈ s, ∃ y ∈ s, …` at `x` | `obtain ⟨y, hy, hxy⟩ := h x hx` | R7 |
| apply a hypothesis, let Lean fill the arguments | `have h1 := hr _ _ (hd x)` | R8 |
| rewrite a hypothesis | `rw [he] at h` | R9 |
| see the state | infoview | |
