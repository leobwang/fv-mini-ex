# M221 · Two-phase commit is atomic: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `inductive`, `induction` and `cases`. E138 (a
lock server) is the warm-up for the induction over a run, but its entries are repeated here.
**New here:** a protocol with messages (`s.net`, the set of everything ever sent), Mathlib's type `Finset` of
finite sets, and finding the inductive invariant yourself. In E138 it was given.

**The model.** One step of `Next` is one atomic action. Its hypotheses are the *guards*: what must hold in the
old state for the step to happen.

| Step | Guard | What changes |
|---|---|---|
| `vote p v` | `p` has not voted | `p`'s vote, and the message `vote p v` is sent |
| `commit` | the coordinator is undecided, and a yes vote from everybody is in the net | the coordinator's decision, and `decision true` is sent |
| `abort` | the coordinator is undecided | the coordinator's decision, and `decision false` is sent |
| `learn p v` | `p` is undecided, and `decision v` is in the net | `p`'s decision |
| `giveUp p` | `p` is undecided and voted no | `p`'s decision, to abort |

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`. `G : Prop` is a goal that
  the entry leaves alone.
- Entries that need a protocol use the guide's toy, a parcel depot. `Depot` has `here : Fin 4 → Bool` (which
  parcels have arrived), `closed : Bool`, and `board : Finset (Fin 4)` (the notes). A `Work` step is `arrive i`
  (parcel `i` arrives and note `i` goes up) or `close` (the clerk sees note 0 and closes). `Morning d` is the
  start, `Wanted d` the property we want, and `Sound d` the inductive invariant.
- From toy to exercise: `board` is like `net`. `arrive` is like `vote` (it changes a fact and sends the news).
  `close` is like `commit` and `learn` (it sees only the news, never the fact).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 3` | the participants 0, 1, 2 |
| `s.vote p = some true`, `= some false`, `= none` | participant `p` voted yes; voted no; has not voted |
| `s.coord = some v`, `s.dec p = some v` | the coordinator, or participant `p`, has decided `v` (`true` is commit); `none` means undecided |
| `s.net : Finset Msg` | `Finset α` is the type of finite sets of elements of `α`; so `s.net` is a finite set of messages |
| `Msg.vote p v ∈ s.net` | the message "`p` votes `v`" was sent |
| `insert m s.net` | the old set of messages, and `m` |
| `b✝`, `c✝` | in the `tail` case: the states before and after the last step. `✝` marks a name you did not choose |
| `{ vote := …, coord := some true, … }` | the state a step builds |
| `{ … }.coord` | the field `coord` of that state (R8 evaluates it) |
| `Function.update f k v` | the function `f` with its value at `k` replaced by `v` |
| `if i = k then v else w` | `v` when `i = k`, otherwise `w` |
| `case tail.commit.refine_2` | last step `commit`, second conjunct of `Inv` |

---

## Part 1 · `Inv`

A property is *inductive* when it holds in every initial state and every step keeps it. You need an inductive
property that implies both theorems.

The two theorems alone are not inductive. Take a state where nobody has decided, but the net holds both
`decision true` and `decision false`. Both theorems are true there. Two `learn` steps later, participant 0 has
committed and participant 1 has aborted. No run reaches that state, but an induction only knows what `Inv` says.
So `Inv` must also describe the messages.

**W1: the same problem on the toy.** `Wanted d` says "if the depot is closed, parcel 0 is here". Try to prove
that a `Work` step keeps it. `arrive` is fine (R5). `close` gets stuck: the clerk saw note 0
(`h : 0 ∈ d.board`), but `ih : Wanted d` says nothing about notes.

```lean-goal
⊢ Wanted { here := d.here, closed := true, board := d.board }
⊢ d.here 0 = true
```

The stuck goal names the missing fact: a note on the board is true. Add it to the invariant as one more
conjunct. That gives `Sound d`:
`(d.closed = true → d.here 0 = true) ∧ (∀ i, i ∈ d.board → d.here i = true)`.

**How to find `Inv`.**

1. Write one conjunct for each role in the SKELETON. Put each `∀ …` and each `… → …` in its own parentheses.
   A conjunct may speak of every `v` at once, or have separate parts for `some true` and `some false`. Both
   work, but separate parts can need R10 in the proofs.
2. Prove the two theorems first (Parts 3 and 4). `inv_of_reachable` can still be `sorry`. If one of them
   fails even with R10, `Inv` is probably too weak.
3. Prove `inv_of_reachable` (Part 2). If a step fails even with R10, R6–R8 show which conjunct and why.
   Change `Inv` and repeat.

---

## Part 2 · `inv_of_reachable`

Statement: `Reachable s → Inv s`. The proof is an induction on the run.

### The induction over a run

**R1 · `obtain ⟨x, ha, hb⟩ := h`** changes the **context**: it takes an `∃` and the `∧` under it apart. It
also looks through a definition, so it works on `hs : Reachable s` and on `h₀ : Init s₀` directly. `Init s₀` has
four parts, so its pattern has four names. Placeholders: `{α : Type} (A B : α → Prop) (G : Prop)`; in the second
row `(d : Depot)`, with the pattern `⟨hp, hc, hb⟩`.

| Before | After |
|---|---|
| `h : ∃ x, A x ∧ B x ⊢ G` | `x : α, ha : A x, hb : B x ⊢ G` |
| `h : Morning d ⊢ G` | `hp : ∀ (i : Fin 4), d.here i = false, hc : d.closed = false, hb : d.board = ∅ ⊢ G` |

**R2 · `induction hr with | refl => ?_ | tail _ hstep ih => ?_`** changes the **goal list**: one goal per
rule of `Relation.ReflTransGen r a b`. `refl` is the run of zero steps, so its goal is about the start `a`.
`tail` is a run to some `b✝` followed by one step `hstep : r b✝ c✝`; its goal is about `c✝`, and `ih` is the
same goal for `b✝`. The `_` skips the run to `b✝`, which you do not need. You can also write each case's
proof in place of its `?_`. Placeholders: `{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` (case `refl`) |
| | `hstep : r b✝ c✝, ih : P b✝ ⊢ P c✝` (case `tail`) |

**R3 · `simp [D, h₁, h₂, …]`** **closes** the goal at the start state: it unfolds the invariant `D` and uses
every fact about that state. `i ∈ ∅` is false and `false = true` is false, so an implication that starts with
one of them holds. In the exercise the facts are the four from `Init s₀`. Placeholders: `(d : Depot)`.

| Before | After |
|---|---|
| `hp : ∀ (i : Fin 4), d.here i = false, hc : d.closed = false, hb : d.board = ∅ ⊢ Sound d` | no goals |

### One step of the protocol

**R4 · `cases hstep`** changes the **goal list**: one goal per step of the protocol. The next state is replaced
by the state the step builds, and the guard enters the context. Fields that the step does not name are copied
from the old state. With `cases hstep with | arrive i h => ?_ | close h => ?_` you choose the names; plain
`cases hstep` gives names with `✝`, which is enough for R5. Placeholders:
`(d d' : Depot) (P : Depot → Prop) (hstep : Work d d')`.

| Before | After |
|---|---|
| `hstep : Work d d' ⊢ P d'` | `i : Fin 4, h : d.here i = false ⊢ P { here := Function.update d.here i true, closed := d.closed, board := insert i d.board }` (case `arrive`) |
| | `h : 0 ∈ d.board ⊢ P { here := d.here, closed := true, board := d.board }` (case `close`) |

**R5 · `grind [D]`** **closes** a goal that follows from the hypotheses by unfolding `D`, case splits and
equalities. It takes conjunctions apart, applies hypotheses that start with `∀`, and knows what
`Function.update` and `insert` mean. It knows that `some a = some b` means `a = b`, and that two different
constructors, such as `Msg.vote …` and `Msg.decision …`, are never equal. For all steps at once, write
`cases hstep <;> grind [D]`. Placeholders: `(d : Depot) (k : Fin 4)`.

| Before | After |
|---|---|
| `ih : Sound d ⊢ Sound { here := Function.update d.here k true, closed := d.closed, board := insert k d.board }` | no goals |

### When a step fails: find the conjunct and read the goal

If your `Inv` has separate parts for `some true` and `some false`, first try
`cases hstep <;> grind [Inv, cases Bool]` (R10 in Part 3). A step can fail without it although `Inv` is right.

The message of a failed `grind` is long. Do not read all of it. Replace `cases hstep <;> grind [Inv]` by

```lean
cases hstep <;> refine ⟨?_, ?_⟩ <;> try grind [Inv]
```

with one `?_` per conjunct of your `Inv` (and `grind [Inv, cases Bool]` if you needed R10). The goals that are
left are the ones `grind` cannot prove. The case name gives the step and the number of the conjunct, and the
guards are in the context.

**R6 · `refine ⟨?_, ?_⟩`** changes the **goal list**: one goal per conjunct. It looks through the name of the
invariant, so no `unfold` is needed. Placeholders: `(d : Depot)`.

| Before | After |
|---|---|
| `⊢ Sound d` | `⊢ d.closed = true → d.here 0 = true`, `⊢ ∀ i ∈ d.board, d.here i = true` |

**R7 · `t <;> try u`** changes the **goal list**: it runs `u` on every goal that `t` leaves, and keeps a goal
unchanged when `u` fails on it. Here `t` is `refine ⟨?_, ?_⟩` and `u` is `exact ha`. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `ha : A ⊢ A ∧ B` | `ha : A ⊢ B` |

**R8 · `simp only [Function.update_apply, Finset.mem_insert]`** changes the **goal**: it says what the new
state holds. The lemmas are `Function.update f k v i = if i = k then v else f i` and
`i ∈ insert k S ↔ i = k ∨ i ∈ S`. `simp only` also reads a field off a state: `{ …, closed := c, … }.closed`
becomes `c`. You need it only to read a goal, because `grind` does this by itself. Placeholders:
`(f : Fin 4 → Bool) (S : Finset (Fin 4)) (c : Bool) (k i : Fin 4)`.

| Before | After |
|---|---|
| `⊢ i ∈ { here := Function.update f k true, closed := c, board := insert k S }.board → { here := Function.update f k true, closed := c, board := insert k S }.here i = true` | `⊢ i = k ∨ i ∈ S → (if i = k then true else f i) = true` |

**W2** proves `CanReach d → Sound d` with this pattern: R1, R2, then R1 and R3 at the start, and R4 and R5 for
the steps. Its goals after R2:

```lean-goal
⊢ Sound d₀
⊢ Sound c✝
```

---

## Part 3 · `decisions_agree`

Statement: if `s` is reachable and somebody has decided `a` and somebody has decided `b`, then `a = b`. There is
no induction here. Start with `have hinv := inv_of_reachable s hs`.

**R9 · `rcases h with hc | ⟨x, hx⟩`** changes the **goal list**: one goal for each side of an `∨`. The pattern
`⟨x, hx⟩` also takes the `∃` on the right side apart. It looks through a definition, so it works on
`ha : Decided s a` directly. Placeholders: `{α : Type} (A : Prop) (B : α → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ ∃ x, B x ⊢ G` | `hc : A ⊢ G`, `x : α, hx : B x ⊢ G` |

Two of them in a row, `rcases … <;> rcases …`, give four goals: coordinator or participant for `a`, and the same
for `b`. Then R5 in each. If it fails, try R10 before you change `Inv`.

**R10 · `cases v`** changes the **goal list**: a Boolean `v` becomes `false` in one goal and `true` in the
other, in the hypotheses too. `grind` does not do this by itself. From `h : o = some v`,
`ht : o = some true → A` and `hf : o = some false → A`, `grind` alone does not prove `A`, but
`cases v <;> grind` does. So use it when `Inv` has separate parts for `some true` and `some false`: here
`cases a <;> cases b <;> grind [Inv]`. `grind [Inv, cases Bool]` makes `grind` split the Booleans itself. That
is shorter after a plain `cases hstep`, where the Boolean has no usable name. Placeholders:
`(P : Bool → Prop) (v : Bool)`.

| Before | After |
|---|---|
| `v : Bool ⊢ P v` | `⊢ P false`, `⊢ P true` |

**W3** uses W2 in the same way. `Busy d` is `d.closed = true ∨ ∃ i, i ∈ d.board`. From `CanReach d` and `Busy d`
it proves that some parcel is here: `have`, then R9, then R5 in both goals.

---

## Part 4 · `commit_needs_every_yes`

Statement: if `s` is reachable and somebody has decided commit, every participant `q` voted yes. The proof has
the shape of Part 3, with one `rcases` (R9): the coordinator committed, or some participant `p` did. Then R5.
Here the Boolean is already `true`, so there is nothing to split.

## Traps

- Parentheses in `Inv`: `∀ p v, A → B ∧ C` means `∀ p v, (A → (B ∧ C))`. Without parentheses around
  each conjunct, the first `∀` contains all the others, and R6 fails with "Invalid `⟨...⟩` notation".
- Induct on the run `hr`, not on `hs`: `hs : Reachable s` is an `∃`, so `induction hs with | refl …` fails
  with "Invalid alternative name `refl`: Expected `intro`". Take it apart first (R1).
- Use all four facts of `Init s₀` in R3. Without the one about the net, `simp` stops at goals such as
  `Msg.vote p false ∉ s₀.net`.
- `grind` does not unfold your definitions unless you name them: `grind` without `[Inv]` fails on every step.
- A failed `grind [Inv]` does not prove that `Inv` is too weak. With a role d such as
  `∀ p, s.dec p = some true → …` next to `∀ p, s.dec p = some false → …`, `decisions_agree` fails until you
  split `a` and `b` (R10).
- `grind [Inv, Next]` without `cases hstep` fails. Split the steps first (R4).
- "Every participant's decision is the coordinator's" is false in this protocol. After the steps `vote 1 false`
  and `giveUp 1`, participant 1 has aborted and the coordinator is undecided.
- `Next (s : St)` has `s` as a parameter, so a step's pattern names only what follows: `| vote p v h`.
  Writing `| vote s p v h` fails with "Too many variable names provided".
- After R2 the context still shows the statement's `s`. It is a leftover name: the goal is about `s₀` or `c✝`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take an `∃`, an `∧`, `Reachable s` or `Init s₀` apart | `obtain ⟨x, ha, hb⟩ := h` | R1 |
| induct over the run | `induction hr with \| refl => ?_ \| tail _ hstep ih => ?_` | R2 |
| the invariant at the start | `simp [D, h₁, h₂, …]` | R3 |
| one goal per step of the protocol | `cases hstep` | R4 |
| close a goal from the invariant | `grind [D]` | R5 |
| the same tactic on every goal | `t <;> u` | TACTIC_STATES |
| one goal per conjunct | `refine ⟨?_, ?_⟩` | R6 |
| keep only the goals that fail | `t <;> try u` | R7 |
| read a goal about the new state | `simp only [Function.update_apply, Finset.mem_insert]` | R8 |
| the invariant of a reachable state | `have hinv := inv_of_reachable s hs` | TACTIC_STATES |
| who decided? | `rcases h with hc \| ⟨x, hx⟩` | R9 |
| split a Boolean | `cases v`, or `grind [D, cases Bool]` | R10 |
| see the state | infoview | |
