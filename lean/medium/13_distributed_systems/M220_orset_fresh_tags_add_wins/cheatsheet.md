# M220 · OR-set: fresh tags make a concurrent add win: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E138 (a lock server) is the warm-up for induction over a run;
its entries are repeated here. **New here:** finding an inductive invariant yourself, Mathlib's finite sets
(`Finset`) and membership in sets built with `insert`, `∪` and `filter`, and computing a state three steps ahead.

**The model.** A state `s : St α` has three replicas, `s.rep 0`, `s.rep 1`, `s.rep 2`, and the next unused tag
`s.clock`. A replica holds two finite sets of entries `(x, t)`, `adds` and `rems`, both of type `Finset (α × ℕ)`.
Nothing is ever deleted: to remove `x`, a replica copies its own entries of `x` into `rems`, and those entries
stop counting. There is no message channel. `mergeInto s i j` reads the state of `j` in one atomic step, which stands for a message with
that state. A crashed replica is one that takes no more steps, so the runs that lead to `s` include runs with
crashes.

**Why tags.** With one plain set of added elements and one of removed elements, a remove of `x` would hide every
later add of `x`, and also an add that happened at the same time elsewhere. With tags, a remove names the exact
adds it has seen. An add it has not seen has another tag, so it survives the merge: the add *wins*.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". `G : Prop` is a goal that the entry leaves alone.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[DecidableEq α]` is a requirement on `α`
  (a *type class*): equality on α can be computed. `ℕ` and `Fin n` meet it, and so does `α × ℕ` when `α` does.
- "no goals" means the tactic closes the goal.
- Entries that need a protocol use the guide's toy, four boxes of numbers: `b.box k : Finset ℕ`. A `Move` is
  `zero k` (put 0 into box `k`), `next k n` (box `k` holds `n`, so put `n + 2` into it) or `pour k l` (copy box
  `l` into box `k`). `Start b`: all boxes are empty. `AllEven b`: every number in every box is even.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

Which toy step matches which action: `zero` and `next` insert one member, like `add`; `pour` is a union, like
`merge`. The toy has no `filter` (R11).

## Reading the goals

| You see | It means |
|---|---|
| `Fin 3` | the replicas 0, 1, 2 |
| `α × ℕ` | pairs of an element and a tag |
| `p.1`, `p.2` | the element and the tag of the entry `p` |
| `Finset T` | the type of finite sets with elements of type `T` |
| `insert a S` | the finite set `S` with the element `a` added |
| `S ∪ T`, `∅` | the union of two finite sets; the empty set |
| `(s.rep k).adds`, `(s.rep k).rems` | the added entries and the tombstones that replica `k` holds in state `s` |
| `p ∉ S` | `¬ p ∈ S` |
| `{c ∈ S \| q c}` | `S.filter (fun c => q c)`, the members of `S` with property `q` |
| `Relation.ReflTransGen Next s₀ s` | zero or more steps lead from `s₀` to `s` |
| `b✝`, `c✝` | in the `tail` case: the states before and after the last step. `✝` marks a name you did not choose |
| `h✝ : k = i` | a fact with no name; `grind` and `assumption` can still use it |
| `Function.update f i v` | the function `f` with its value at `i` replaced by `v` |
| `if k = i then v else w` | `v` when `k = i`, otherwise `w` |

---

## Part 1 · `Inv`

You write this definition: a statement about a state `s` that holds in every reachable state and is strong
enough for the last theorem. No tactic finds it. This order of work does:

1. **Read off what is needed.** Prove Part 3 up to R14. The goal that is left lists facts about one entry.
2. **Ask whether a step can break them.** An invariant is *inductive* when every step from a state that satisfies
   it leads to a state that satisfies it. The proof of a step knows nothing about the old state except `Inv`.
3. **Strengthen.** If some step breaks the fact, look for a simpler and stronger statement about *all* entries
   that implies it, and check the steps again.

**W2 shows this on the boxes.** The wanted fact is "no box holds 7". It is true in every reachable state, but it
is not inductive: a box with 5 in it has no 7, and `next` then puts 7 there. No run reaches a box with 5, but the
statement "no 7" does not say so. "Every number is even" does. It is kept by every step, and 7 is odd. The goals
of the first `example` of W2, before and after its `refine`:

```lean-goal
⊢ ∃ b b', (∀ (k : Fin 4), 7 ∉ b.box k) ∧ Move b b' ∧ 7 ∈ b'.box 0
⊢ ∀ (k : Fin 4), 7 ∉ { box := fun x => {5} }.box k
⊢ Move { box := fun x => {5} } (putNext { box := fun x => {5} } 0 5)
⊢ 7 ∈ (putNext { box := fun x => {5} } 0 5).box 0
```

---

## Part 2 · `inv_of_reachable`

Statement: every reachable state satisfies your `Inv`. The proof is an induction on the run. At the start the
sets are empty. For a step, take an entry `p` that replica `k` holds afterwards. Either replica `k` did not move,
and it held `p` before; or it moved, and `p` is new or was held before by one of the replicas the step reads.

### Induction over a run

**R1 · `obtain ⟨x, ha, hb⟩ := h`** changes the **context**: it takes an `∃` and the `∧` under it apart. It also
looks through a definition, so it works on `hs : Reachable s` and, with the pattern `⟨hc, he⟩`, on
`h₀ : Init s₀`. Placeholders: `{α : Type} (A B : α → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `h : ∃ x, A x ∧ B x ⊢ G` | `x : α, ha : A x, hb : B x ⊢ G` |

**R2 · `induction hr with | refl => ?_ | tail _ hstep ih => ?_`** changes the **goal list**: one goal per rule of
`Relation.ReflTransGen r a b`. `refl` is the run of zero steps. `tail` is a run to some `b✝` followed by one step
`hstep : r b✝ c✝`; its goal is about `c✝`, and `ih` is the same goal for `b✝`. The `_` skips the run to `b✝`.
You can write each case's proof in place of its `?_`. Placeholders:
`{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` (case `refl`) |
| | `hstep : r b✝ c✝, ih : P b✝ ⊢ P c✝` (case `tail`) |

**R3 · `intro k n hn`** changes the **goal and the context**: a goal that is a name for `∀ …, A → B` becomes `B`,
and the rest enters the context. No `unfold` is needed. Placeholders: `(b : Boxes)`.

| Before | After |
|---|---|
| `⊢ AllEven b` | `k : Fin 4, n : ℕ, hn : n ∈ b.box k ⊢ n % 2 = 0` |

**R4 · `simp [he] at h`** changes the **context**: it simplifies `h`. If `h` becomes `False`, the goal is closed,
whatever it says. Here `h` claims a member of an empty set. `he` may also be a `∀` over the replicas. In the
exercise's `refl` case, `grind` (R12) works in place of this step. Placeholders:
`{α : Type} (S T : Finset α) (a : α) (G : Prop)`.

| Before | After |
|---|---|
| `he : S = ∅ ∧ T = ∅, h : a ∈ S ∨ a ∈ T ⊢ G` | no goals |

### One step of the protocol

**R5 · `cases hstep with | zero k => ?_ | next k n h => ?_ | pour k l => ?_`** changes the **goal list**: one goal
per action. The next state is replaced by the state that the action builds. The names after an action are its
arguments and then its guard; the OR-set's actions have no guard. Placeholders:
`(b b' : Boxes) (P : Boxes → Prop)`.

| Before | After |
|---|---|
| `hstep : Move b b' ⊢ P b'` | `k : Fin 4 ⊢ P (putZero b k)` |
| | `k : Fin 4, n : ℕ, h : n ∈ b.box k ⊢ P (putNext b k n)` |
| | `k l : Fin 4 ⊢ P (pour b k l)` |

**R6 · `have hk := ih k n`** changes the **context**: it adds the old state's invariant for one box and one
number. It looks through the name of the invariant. Placeholders: `(b : Boxes) (k : Fin 4) (n : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `ih : AllEven b ⊢ G` | `ih : AllEven b, hk : n ∈ b.box k → n % 2 = 0 ⊢ G` |

Take it for every box that can have given the member: for `pour i l`, that is `ih k n` and `ih l n`.

**R7 · `simp only [step, Function.update_apply] at h`** changes the **context**: the new state at `k` becomes an
`if`. `step` is the function that builds the state. The lemma is
`Function.update f i v k = if k = i then v else f k`. Write `at h ⊢` to do the same in the goal, when the goal also
mentions the new state. Placeholders: `(b : Boxes) (i l k : Fin 4) (n : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h : n ∈ (pour b i l).box k ⊢ G` | `h : n ∈ if k = i then b.box i ∪ b.box l else b.box k ⊢ G` |

**R8 · `split at h`** changes the **goal list**: one goal per branch of the `if` in `h`. The condition enters the
context without a name. If the same `if` occurs twice in `h`, one `split` settles both. Placeholders:
`{α : Type} (S T : Finset α) (a : α) (i k : Fin 4) (G : Prop)`.

| Before | After |
|---|---|
| `h : a ∈ if k = i then S else T ⊢ G` | `h✝ : k = i, h : a ∈ S ⊢ G` (case `isTrue`) |
| | `h✝ : ¬k = i, h : a ∈ T ⊢ G` (case `isFalse`) |

### Membership in a built set

Use these with `simp only [f, …] at h`, where `f` is the function that builds the sets: `add`, `remove` or `merge`.
Unfolding `f` is the part you need, because `grind` (R12) does not look inside it. `grind` knows the three lemmas
below already. Naming them in the same call only turns `h` into `∨` and `∧`, so that you can read it.

**R9 · `simp only [Finset.mem_insert] at h`** changes the **context**. The lemma is
`a ∈ insert b S ↔ a = b ∨ a ∈ S`. Placeholders: `{α : Type} [DecidableEq α] (S : Finset α) (a b : α)`.

| Before | After |
|---|---|
| `h : a ∈ insert b S ⊢ G` | `h : a = b ∨ a ∈ S ⊢ G` |

**R10 · `simp only [Finset.mem_union] at h`** changes the **context**. The lemma is `a ∈ S ∪ T ↔ a ∈ S ∨ a ∈ T`.
Placeholders: `{α : Type} [DecidableEq α] (S T : Finset α) (a : α)`.

| Before | After |
|---|---|
| `h : a ∈ S ∪ T ⊢ G` | `h : a ∈ S ∨ a ∈ T ⊢ G` |

**R11 · `simp only [Finset.mem_filter] at h`** changes the **context**: a member of a filtered set is a member of
the set that has the property. Placeholders:
`{α : Type} (S : Finset α) (q : α → Prop) [DecidablePred q] (a : α)`, where `[DecidablePred q]` says that `q` can be
computed.

| Before | After |
|---|---|
| `h : a ∈ {c ∈ S \| q c} ⊢ G` | `h : a ∈ S ∧ q a ⊢ G` |

**R12 · `grind`** **closes** a goal that follows from the hypotheses by cases on `∨`, equalities and linear
arithmetic over `ℕ`. It also reads the parts of a pair: from `p = (x, c)` it knows `p.2 = c`. In the second row it
refutes a membership, because `h` would give `a < a`. It does not unfold your definitions unless you name them:
`grind [f]` may unfold `f`. Placeholders:
`(S T : Finset ℕ) (a b c : ℕ)`.

| Before | After |
|---|---|
| `h₁ : a ∈ S → a < c, h₂ : a ∈ T → a < c, h : (a = b ∨ a ∈ S) ∨ a ∈ T, hb : b = c ⊢ a < c + 1` | no goals |
| `h : a ∈ S ∨ a ∈ T → a < a ⊢ a ∉ S ∧ a ∉ T` | no goals |

**W1** proves `CanReach b → AllEven b` with all of these. Its goals after R2 and after R5:

```lean-goal
⊢ AllEven b₀
⊢ AllEven c✝
⊢ AllEven (putZero b✝ i)
⊢ AllEven (putNext b✝ i m)
⊢ AllEven (pour b✝ i l)
```

---

## Part 3 · `concurrent_add_wins`

Statement: take a reachable `s` and two different replicas `i` and `j`. Replica `i` adds `x`, replica `j` removes
`x`, and `i` merges `j`'s state, with no other step in between. Then `x` is in the set at `i`. There is no
induction here. Start with
`have hinv := inv_of_reachable s hs`; you can do that while `Inv` is still `sorry`. R6 and R12 are used again, on
`hinv`.

**R13 · `refine ⟨t, ?_, ?_⟩`** changes the **goal list**: you give the witness of an `∃`, and one goal is left for
each part of the `∧`. It looks through a definition such as `lookup`. Placeholders:
`{α : Type} (A B : α → Prop) (t : α)`.

| Before | After |
|---|---|
| `⊢ ∃ y, A y ∧ B y` | `⊢ A t`, `⊢ B t` |

**R14 · `simp [steps, h, h.symm]`** changes the **goal**: it computes the state after several steps, down to the sets
of the old state. `steps` are the names of all functions that build states. `h : k ≠ l` tells `simp` that an update
at `l` does not touch `k`, and `h.symm : l ≠ k` that an update at `k` does not touch `l`. `simp` knows the
membership lemmas R9–R11 already. Placeholders: `(b : Boxes) (k l : Fin 4) (h : k ≠ l)`.

| Before | After |
|---|---|
| `⊢ 7 ∉ (pour (putNext (putZero b k) l 3) k l).box k` | `⊢ 7 ∉ b.box k ∧ 7 ∉ b.box l` |

**The second `example` of W2** goes from the invariant to the wanted fact: R6 for each box, then R12.

```lean-goal
⊢ 7 ∉ b.box k ∧ 7 ∉ b.box l
```

---

## Traps

- **An invariant that is too weak.** If `grind` fails in an action, read the hypotheses it prints under
  `case grind…`. They describe an old state that your `Inv` allows and the step breaks. Ask whether a run can reach
  that state. If it cannot, `Inv` has to say why.
- **An invariant that is too weak for Part 3.** It can survive every action and still leave `grind` stuck in
  `concurrent_add_wins`. Check both ends before you polish either proof.
- `∪` inside `Inv` fails with "failed to synthesize instance of type class `Union (Finset (α × ℕ))`": a union needs
  `[DecidableEq α]`, which `Inv` does not have. Say `p ∈ … ∨ p ∈ …` instead.
- A long `[grind] Goal diagnostics` listing follows each failure. Ignore everything after the line `⊢ False`.
- Rewrite the goal too: in `add`, the goal mentions the clock of the new state. With `at hp` alone, `grind` is left
  with `(addAt b i x).clock` and fails. Write `at hp ⊢`.
- `split at hp` before the state is evaluated fails with "Tactic `split` failed: Could not split an `if` or `match`
  expression in the type". Unfold the action and name `Function.update_apply` first (R7).
- `split` without `at hp` looks at the goal, where there is no `if`: "Could not split an `if` or `match` expression in
  the goal".
- `grind` does not look inside `add`, `remove` or `merge`. If `hp` still says `(add x … ).adds`, `grind` fails.
  Unfold the function first, with `simp only [add] at hp`, or let `grind [add]` do it. The lemmas of R9–R11 are not
  the missing part: `simp only [Finset.mem_insert] at hp` without `add` fails with "`simp` made no progress".
- Induct on the run `hr`, not on `hs`: `induction hs with | refl …` fails with "Invalid alternative name `refl`:
  Expected `intro`". Take `hs` apart first (R1).
- `Next (s : St α)` has `s` as a parameter, so a pattern names only what follows: `| add i x`. Writing `| add s i x`
  fails with "Too many variable names provided at alternative `add`: 3 provided, but 2 expected".
- In the second goal of Part 3, `simp` with only `hij` or only `hij.symm` leaves `Function.update …` terms (R14).
  The infoview then shows updates instead of three short facts. That is only harder to read: steps 4 and 5 of the
  SKELETON still finish the proof. In the first goal, `hij` alone is enough, and `hij.symm` alone is not.
- `hij : i ≠ j` is needed. A replica that removes its own add has seen the tag and tombstones it.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| find an invariant | read the goal Part 3 leaves, then strengthen it until every step keeps it | W2 |
| take an `∃` with `∧` apart | `obtain ⟨x, ha, hb⟩ := h` | R1 |
| induct over a run | `induction hr with \| refl => ?_ \| tail _ hstep ih => ?_` | R2 |
| fix a replica and an entry | `intro k p hp` | R3 |
| a hypothesis that is impossible | `simp [he] at h` | R4 |
| one goal per action | `cases hstep with \| … => ?_` | R5 |
| the invariant for one replica and entry | `have hk := ih k p` | R6 |
| the new state at `k` | `simp only [step, Function.update_apply] at h` (R7 shows how to include the goal) | R7 |
| cases on the `if` in `h` | `split at h` | R8 |
| see inside `add`, `remove`, `merge` | `simp only [f] at h`, or `grind [f]` | R9–R12 |
| read membership in `insert`, `∪`, `filter` | `simp only [f, Finset.mem_insert] at h` (`mem_union`, `mem_filter`) | R9–R11 |
| cases, equalities, linear arithmetic | `grind` | R12 |
| prove `∃ t, A t ∧ B t` | `refine ⟨t, ?_, ?_⟩` | R13 |
| compute a state several steps ahead | `simp [steps, h, h.symm]` with `h : k ≠ l` | R14 |
| see the state | infoview | |
