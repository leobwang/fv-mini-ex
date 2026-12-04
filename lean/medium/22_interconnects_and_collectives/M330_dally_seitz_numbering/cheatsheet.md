# M330 · Dally–Seitz with a channel numbering: no circular wait: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `intro`, `exact`, `have`, `rw` and `rw … at`,
`rintro`/`obtain` patterns, `omega`. The CDG idea of the topic warm-up E173 (`dep c c'`).
**New here:** Mathlib's `Finset` with `Finset.exists_max_image`, and the extremal argument (pick the
element where a quantity is largest and show something is larger still). And the Dally–Seitz
theorem itself:

A router network deadlocks when a set of packets each hold a channel and wait for a channel that
another packet of the set holds: a circular wait. The channel dependency graph (CDG) `dep c c'` lists
the pairs "a packet holding `c` may request `c'`", as the routing function allows them. Dally and Seitz
(1987) showed that routing is deadlock-free when its CDG is acyclic. The standard way to show
acyclicity is a **numbering**: a `rank : C → ℕ` that strictly increases along every dependency, so
every packet always requests a higher-numbered channel than the one it holds. This exercise proves
the deadlock freedom directly from the numbering. XY routing on a mesh and dateline virtual channels
on a ring (M331, M332) build such numberings and derive acyclicity from them.

| Name | Definition | Meaning |
|---|---|---|
| `dep c c'` | a parameter `C → C → Prop` | a packet holding channel `c` may request channel `c'` next |
| `hrank` | `∀ c c', dep c c' → rank c < rank c'` | `rank` is a Dally–Seitz numbering of the CDG |
| `held p`, `wants p` | parameters `P → C` | the channel packet `p` holds, and the one it requests |
| `hdep` | `∀ p, dep (held p) (wants p)` | every request is a CDG edge |
| `Deadlock held wants S` | `S.Nonempty ∧ ∀ p ∈ S, ∃ q ∈ S, held q = wants p` | the packets of `S` wait on each other in a circle |

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- The entries use the guide's own objects, not the exercise's. `f` is any function into the natural
  numbers (`f : β → ℕ` in R2 and R4–R5, `f : ℕ → ℕ` in R6), `r R : β → β → Prop` are any relations,
  `G : Prop` any goal, and a hypothesis such as `(hG : ∀ y ∈ s, R x y → G)` a fact the example uses
  to finish.
- Placeholders are written as Lean binders. `{β : Type}` is any type.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Finset P` | a finite set of packets |
| `S.Nonempty` | `S` has at least one element (`Finset.Nonempty S`) |
| `∀ p ∈ S, ∃ q ∈ S, …` | for every packet `p` of `S` there is a packet `q` of `S` with … |
| `¬Deadlock held wants S` | `Deadlock held wants S → False` |

---

## Part 1 · `numbering_no_deadlock`

Statement: under a numbering, no nonempty finite set `S` of packets is in circular wait. The extremal
argument: let `p ∈ S` hold the channel of largest rank among the channels held in `S`. Its request
`wants p` ranks higher (`hrank`, `hdep p`). Some `q ∈ S` holds `wants p`, so `rank (held q)` is bigger
than `rank (held p)`, which contradicts the choice of `p`.

### Unpacking the configuration

**R1 · `rintro ⟨h1, h2⟩`** changes the **goal and the context**. `¬ D` means `D → False`, so `rintro`
assumes `D`. When `D` is defined as `A ∧ B` (as `Both A B` is in the guide, and `Deadlock` in the
exercise), it looks through the definition and splits the `∧` into two hypotheses. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬Both A B` | `h1 : A, h2 : B ⊢ False` |

### The extremal choice

**R2 · `obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s f hs`** changes the **context**: it adds an
element `x` of `s` where `f` is largest. The lemma is
`Finset.exists_max_image (s : Finset β) (f : β → α) (h : s.Nonempty) : ∃ x ∈ s, ∀ x' ∈ s, f x' ≤ f x`,
for any `α` with a linear order (`ℕ`, `ℤ`, `ℝ`). `f` can be a `fun`: `(fun p => rank (held p))`, and
`hmax` then reads `∀ x' ∈ S, rank (held x') ≤ rank (held p)`, already simplified.
Placeholders: `{β : Type} (s : Finset β) (f : β → ℕ) (hs : s.Nonempty)`.

| Before | After |
|---|---|
| `hs : s.Nonempty ⊢ G` | `x : β, hx : x ∈ s, hmax : ∀ x' ∈ s, f x' ≤ f x ⊢ G` |

**R3 · `obtain ⟨y, hy, hxy⟩ := h x hx`** changes the **context**. `h x hx` applies
`h : ∀ x ∈ s, ∃ y ∈ s, R x y` at `x` (with `hx : x ∈ s`), giving `∃ y ∈ s, R x y`, and `obtain` names
the witness, its membership and its property. Placeholders: `{β : Type} (s : Finset β)
(R : β → β → Prop) (x : β) (hx : x ∈ s)`.

| Before | After |
|---|---|
| `h : ∀ x ∈ s, ∃ y ∈ s, R x y ⊢ G` | `y : β, hy : y ∈ s, hxy : R x y ⊢ G` |

### Comparing ranks

**R4 · `have h1 := hr _ _ (hd x)`** changes the **context**: it adds a ∀-hypothesis applied to
arguments, with the type Lean computes (no type written). Each `_` is an argument Lean fills from the
later ones: `hd x : r (g x) (k x)` fixes both. Placeholders: `{β : Type} (r : β → β → Prop)
(g k : β → β) (f : β → ℕ) (x : β)`.

| Before | After |
|---|---|
| `⊢ f (g x) < f (k x)` | `h1 : f (g x) < f (k x) ⊢ f (g x) < f (k x)` |

**R5 · `rw [he] at h`** changes the **context**: it rewrites the hypothesis `h` with `he : a = b`,
replacing `a` by `b` there. The goal is unchanged. Placeholders: `{β : Type} (f : β → ℕ) (a b : β)
(n : ℕ)`.

| Before | After |
|---|---|
| `h : f a ≤ n ⊢ f b ≤ n` | `h : f b ≤ n ⊢ f b ≤ n` |

**R6 · `omega`** **closes** a goal of linear arithmetic over `ℕ` or `ℤ` (`+`, `-`, `*` by a numeral,
`<`, `≤`, `=`), using the hypotheses. `False` counts as such a goal when the hypotheses contradict each
other. A term it cannot read, such as `f c`, becomes an unknown number. Placeholders: `(f : ℕ → ℕ)
(c : ℕ)`.

| Before | After |
|---|---|
| `h : f c < f c ⊢ False` | no goals |

### Worked combination (W1, on objects that are not the exercise's)

**W1: no nonempty finite set of naturals is closed under `+ 1`.** The hypotheses are
`hne : s.Nonempty` and `hup : ∀ n ∈ s, n + 1 ∈ s`. R2 with `(fun n => n)` picks the largest element `m`,
R4 applies maximality at `m + 1` (in `s` because `s` is closed), and R6 sees `m + 1 ≤ m`:

```lean-goal
⊢ False
```

---

## Traps

- `omega` does not use equations between channels. With `hqp : held q = wants p`, it still treats
  `rank (held q)` and `rank (wants p)` as two unrelated numbers and reports a counterexample. Rewrite
  first: `rw [hqp] at h2` (R5).
- Choose the packet whose **held** channel has the **largest** rank. With the smallest one
  (`Finset.exists_min_image`) there is no contradiction: the packet it waits for is higher, as allowed.
- The stuck set is a `Finset` for a reason. An infinite set of packets can wait forever without a
  cycle: packet `n` holds channel `n` and wants channel `n + 1`, with `rank = id` on `ℕ`. No largest
  element exists there, and W1 fails for all of `ℕ`.
- `Deadlock` includes `S.Nonempty`: the empty set satisfies the waiting clause vacuously, and
  `Finset.exists_max_image` needs `hne`.
- The proof goes after `-- END SPEC` and must start with `by`. Without it, Lean reads `rintro` as a
  term name: "Unknown identifier `rintro`".

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| assume `¬ D` with `D := A ∧ B` | `rintro ⟨h1, h2⟩` | R1 |
| the element of a nonempty `Finset` with the largest `f` | `obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s f hs` | R2 |
| use `∀ x ∈ s, ∃ y ∈ s, …` at `x` | `obtain ⟨y, hy, hxy⟩ := h x hx` | R3 |
| apply a hypothesis, let Lean fill the arguments | `have h1 := hr _ _ (hd x)` | R4 |
| rewrite a hypothesis | `rw [he] at h` | R5 |
| `x < x`, or contradictory linear facts | `omega` | R6 |
| see the state | infoview | |
