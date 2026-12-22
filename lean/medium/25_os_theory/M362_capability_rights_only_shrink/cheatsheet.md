# M362 · Capability derivation only shrinks rights: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and reading `Function.update f a v` as "`f`, except that it returns
`v` at `a`". **New here:** a *step relation* (`Step s t`: one action takes state `s` to state `t`), Mathlib's
`Relation.ReflTransGen` and `Relation.TransGen`, and the *inductive invariant*: a statement about a state that holds at
the start and that every step preserves, so it holds in every reachable state. A *capability* (cap) is a kernel record
that names one object and holds a set of rights to it. Whoever holds a cap can derive weaker ones to give away, and the
theorem says that this is safe: nothing derived from a cap allows more than the cap itself.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` and `G` are "the rest of your goal". A step changes only the part shown.
- Placeholders are written as Lean binders. `(r : α → α → Prop)` is any relation: `r x y` says that `x` and `y` are
  related.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's example is a water tank: `level` is the water in it, `flow` what one tick of the clock adds. `Act t u` has
two actions, `tick` (`level` becomes `level + flow`) and `open2` (`flow` becomes `flow + 2`, allowed if `flow < 10`).
`BothEven t` says that both numbers are even.

## Reading the goals

| You see | It means |
|---|---|
| `s.live` | the set of caps that exist in state `s` |
| `s.parent c = some p`, `= none` | `c` was derived from `p`; `c` has no parent |
| `s.rights c ⊆ s.rights p` | every right of `c` is a right of `p` |
| `insert c s.live`, `s.live.erase c` | the set with `c` added, with `c` removed |
| `A ∩ mask` | the elements of `A` that are also in `mask` |
| `Relation.ReflTransGen Step init s` | zero or more steps lead from `init` to `s`: `s` is reachable |
| `Relation.TransGen (fun x y => s.parent x = some y) c a` | one or more parent links lead from `c` to `a`: `a` is an ancestor of `c` |
| `{ live := …, parent := …, … }` | a state written out field by field |
| `b✝`, `c✝` | names Lean made up. `c✝` has nothing to do with your `c` |
| `ℕ` | `Nat` |

---

## Part 1 · `Inv`

You write this definition: a statement about the state `s`. It needs no tactic. Test a candidate against the three
requirements in its SKELETON. W1 in Part 3 shows on the tank why the obvious statement can be too weak.

---

## Part 2 · `inv_step`

Statement: if `Step s t` and `Inv s`, then `Inv t`. One action keeps the invariant.

**R1 · `cases hs`** changes the **goal list**: one goal per constructor of the step relation. The new state `u` is
replaced by the state that the constructor builds, and the constructor's arguments and conditions enter the context
(with a `✝`: you cannot type their names, but `grind` sees them). Placeholders: `(t u : Tank) (P : Tank → Prop)`.

| Before | After, `tick` | After, `open2` |
|---|---|---|
| `hs : Act t u ⊢ P u` | `⊢ P { level := t.level + t.flow, flow := t.flow }` | `h✝ : t.flow < 10 ⊢ P { level := t.level, flow := t.flow + 2 }` |

**R2 · `grind [D]`** **closes** the goal or fails. It unfolds the definition `D`, splits cases and tries the `∀` facts of
the context on the terms it sees. It also knows `Function.update`, `insert`, `erase`, `∩` and `⊆`. Placeholders:
`(t : Tank)`; `(A : Finset Nat) (f : Nat → Nat) (a v x : Nat)`. The examples close these goals:

| Before |
|---|
| `h : BothEven t ⊢ BothEven { level := t.level, flow := t.flow + 2 }` |
| `h : ∀ y ∈ A, f y ≤ v, hx : x ∈ insert a A ⊢ Function.update f a v x ≤ v` |

To run it on every goal that `cases` leaves, write `cases hs <;> grind [D]`.

---

## Part 3 · `inv_reachable`

Statement: `Inv s` holds in every state `s` reachable from `init`.

**R3 · `induction h with | refl => ?_ | tail _ hs ih => ?_`** changes the **goal list**. `ReflTransGen r a b` has two
rules: `refl` (zero steps, so `b` is `a`) and `tail` (a run from `a` to some `b✝`, then one step `r b✝ c✝`). `ih` is the
goal for `b✝`. The `_` skips the run to `b✝`. You can write a proof directly in place of each `?_`. Placeholders:
`{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After, `refl` | After, `tail` |
|---|---|---|
| `h : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` | `hs : r b✝ c✝, ih : P b✝ ⊢ P c✝` |

**R4 · `simp [D, start]`** **closes** a claim about a concrete state: it unfolds both names and computes. Placeholders:
none; `start` is the tank with `level := 0` and `flow := 4`. The example closes this goal:

| Before |
|---|
| `⊢ BothEven start` |

**W1: an invariant that is stronger than the claim.** The claim is that the level is even in every reachable state. The
level alone cannot be used as the invariant: from "`level` is even" nothing follows about `level + flow`. With
`BothEven`, each action keeps the invariant (R1, R2), so R3 and R4 give it for every run, and the claim is its first
half. The two goals of the induction:

```lean-goal
⊢ BothEven start
⊢ BothEven c✝
```

`simp [BothEven, start]` closes the first, the lemma for one action, `act_even hs ih`, the second.

---

## Part 4 · `derived_rights_shrink`

Statement: in a reachable state `s`, let `c` be live and `a` an ancestor of `c`. Then `a` is live, `s.obj c = s.obj a`, and
`s.rights c ⊆ s.rights a`. `Inv` covers one link. This part goes from one link to a chain.

**R5 · `induction h with | single hr => ?_ | tail _ hr ih => ?_`** changes the **goal list**. `TransGen r a b` is a chain
of one or more links: `single` is one link `r a b✝`, `tail` is a chain from `a` to `b✝` and one more link `r b✝ c✝`. `ih` is
the goal for `b✝`. Placeholders: `{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After, `single` | After, `tail` |
|---|---|---|
| `h : Relation.TransGen r a b ⊢ P b` | `hr : r a b✝ ⊢ P b✝` | `hr : r b✝ c✝, ih : P b✝ ⊢ P c✝` |

**R6 · `have h := hI x hx y hy`** changes the **context**: it uses the `∀` fact `hI` for one `x` and one `y`. The arguments
come in the order of `hI`'s statement; `∀ i ∈ A` takes two, the element and the proof that it is in `A`. Write `_` for an
argument that Lean can read off a later one, such as `hI _ hx _ hy`. That is the way to pass a `b✝`, whose name you
cannot type. Placeholders: `(A : Finset Nat) (f : Nat → Option Nat) (Q : Nat → Nat → Prop) (x y : Nat)`.

| Before | After |
|---|---|
| `hI : ∀ i ∈ A, ∀ (j : ℕ), f i = some j → Q i j, hx : x ∈ A, hy : f x = some y ⊢ G` | `h : Q x y ⊢ G` |

**R7 · `obtain ⟨h₁, h₂, h₃⟩ := h`** changes the **context**: `h : A ∧ B ∧ C` becomes its three parts. In the other
direction, `exact ⟨h₁, h₂, h₃⟩` closes the goal `A ∧ B ∧ C`. Placeholders: `(A B C G : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ∧ C ⊢ G` | `h₁ : A, h₂ : B, h₃ : C ⊢ G` |
| `h₁ : A, h₂ : B, h₃ : C ⊢ A ∧ B ∧ C` | no goals |

**R8 · `h.trans h'`** joins two facts that share the middle term. For equations it is `Eq.trans`, for subsets
`HasSubset.Subset.trans`. The table uses it in a `have`, so it changes the **context**. Placeholders: `(x y z : Nat)`;
`(A B C : Finset Nat)`.

| Before | After `have h'' := h.trans h'` |
|---|---|
| `h : x = y, h' : y = z ⊢ G` | `h'' : x = z ⊢ G` |
| `h : A ⊆ B, h' : B ⊆ C ⊢ G` | `h'' : A ⊆ C ⊢ G` |

**W2: from one link to a chain.** Each link enlarges a set: `hI : ∀ x y, r x y → f x ⊆ f y`. R5 on a chain from `a` to `b`
gives

```lean-goal
⊢ f a ⊆ f b✝
⊢ f a ⊆ f c✝
```

The first is `hI` for one link (R6). In the second, `ih : f a ⊆ f b✝` and `hI` for the last link join by R8.

**A shorter way.** Steps 3 and 4 of the SKELETON do each link by hand, to show how the facts join. With `hI` in the context,
`grind` can do both: run it on every goal of the induction, as after `cases` in R2, and give it the definition of `Inv`.
It cannot replace `hI` or the induction.

---

## Traps

- `` `grind` failed `` in `inv_step` usually means that `Inv` is wrong. Find the action first: the printed state contains
  `mask` for `derive` and `s.live.erase c` for `deleteLeaf`. Then look for an old state that satisfies your `Inv` while the
  new one does not.
  - `derive` fails if `Inv` does not say that the parent is live: a live cap could then have the free slot `c` as its
    parent, and `derive` overwrites the records of `c`.
  - `deleteLeaf` fails if `Inv` speaks about deleted caps too. Derive 2 from 0 and 3 from 2, then delete 3, then 2: the entry
    `s.parent 3 = some 2` is still there, but 2 is not live.
- An `Inv` that is too weak can also pass `inv_step` and fail only in the last theorem. "The parent of a live cap is live"
  is preserved by both actions, but says nothing about objects and rights.
- Prove `inv_reachable` as a theorem of its own. If you run `induction h` inside `derived_rights_shrink`, the facts `hc` and
  `ha` about `s` are carried along, and the induction hypothesis is only
  `c ∈ b✝.live → Relation.TransGen (fun x y => b✝.parent x = some y) c a → Inv b✝`.
- What the theorem does not say: it compares rights within one state, and it does not say that `a` is still there after
  later steps. It also says nothing about who holds a cap.
- That every ancestor is live depends on the condition `h` of `deleteLeaf`. If this model let a cap with live children be
  deleted, the children would keep a `parent` that is not live.
- The condition `c ∉ s.live` of `derive` matters. If a live slot could be overwritten, a cap with children could be replaced by
  a weaker one, and its children would have more rights than their parent. The same holds for `∩ mask`: with
  `rights := mask`, one step could add rights.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| which action was it? | `cases hs` | R1 |
| close a goal about updates, sets and `Inv` | `grind [D]`, after `cases`: `cases hs <;> grind [D]` | R2 |
| induction over a run | `induction h with \| refl => … \| tail _ hs ih => …` | R3 |
| compute in the start state | `simp [D, start]` | R4 |
| induction over a chain of links | `induction h with \| single hr => … \| tail _ hr ih => …` | R5 |
| use a `∀` fact for one element | `have h := hI _ hx _ hy` | R6 |
| take `∧` apart, put it together | `obtain ⟨h₁, h₂, h₃⟩ := h`, `exact ⟨h₁, h₂, h₃⟩` | R7 |
| join `x = y` and `y = z`, or `A ⊆ B` and `B ⊆ C` | `h.trans h'` | R8 |
