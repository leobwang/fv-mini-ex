# H133 · Paxos voting: chosen values agree: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `structure`, `inductive`, `induction` and
`cases`. E135 (majority quorums intersect) and E138 (an inductive invariant over reachable states) are the
warm-ups; everything needed from them is repeated here. **New here:** a consensus protocol, a property that
is *stable* (no step can destroy it), and an inductive invariant that you find yourself.

**The model.** Acceptors vote in numbered ballots. `s.votes a b` is the vote of acceptor `a` at ballot `b`, or
`none`. `s.maxBal a` is a promise: `a` never again votes below that ballot. A step is one action of one acceptor:

- `advance a b`: `a` raises its `maxBal` to `b` without voting. It gives up its unused votes below `b`.
- `vote a b v`: `a` votes for `v` at `b`. The guards are `h` (`a` has not moved past `b`), `hnone` (`a` has not
  voted at `b`), `hsame` (all votes already cast at `b` are for `v`) and `hsafe` (`v` is safe at `b`).

There are no messages in this model: the guards `hsame` and `hsafe` read the votes of all acceptors at once.
Full Paxos gets the same information from messages (one proposer per ballot for `hsame`, the replies of a
majority for `hsafe`). A crashed acceptor takes no more steps, which a run always allows.

**Why `SafeAt` works.** `SafeAt s b v` says for each lower ballot `c`: every member of some majority voted for
`v` at `c`, or did not vote at `c` and no longer can. To choose another value at `c` you need a majority of
votes for it, and that majority shares an acceptor with this one. So nothing but `v` is, or ever will be,
chosen below `b`.

**Plan.** Milestones 1 and 2 are facts about one state. Milestone 3 is about one step, and milestones 4 and 5
are the invariant. The two theorems then need no induction.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`. `G : Prop` is a goal that
  the entry leaves alone.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket is a requirement on `α` (a
  *type class*): `[Fintype α]` says α has finitely many elements, `[DecidableEq α]` says equality on α can be
  computed. `Fin n` meets both.
- Entries that need a protocol use the guide's toy, four water tanks: `Tanks` has a `limit : ℕ` and a
  `level : Fin 4 → ℕ`; `Start t` says the limit is 5 and all tanks are empty; a `Pump` step is `fill k` (one
  more unit in tank `k`; compare `vote`, which changes one acceptor's entry) or `raise` (a higher limit).
- "no goals" means the step closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n` | the acceptors `0, …, n - 1` |
| `V : Type` | the type of the values voted for. It is arbitrary: the proof uses nothing about it |
| `s : St n V` | a state of the protocol: `n` acceptors, votes for values of type `V` |
| `s.maxBal a` | a ballot number: `a` never again votes below it |
| `Finset (Fin n)`, `Q.card` | a finite set of acceptors, and its number of members |
| `Finset.univ` | the set of all acceptors |
| `(Q ∩ Q').Nonempty` | some acceptor is in both sets |
| `∃ a ∈ Q, a ∈ Q'` | how Lean prints `∃ a, a ∈ Q ∧ a ∈ Q'` |
| `∀ a ∈ Q, …`, `∀ c < b, …` | short for `∀ a, a ∈ Q → …` and `∀ c, c < b → …` |
| `s.votes a b = some v`, `s.votes a b = none` | `a` voted for `v` at ballot `b`; `a` has not voted at `b` |
| `A ∨ B ∧ C` | `A ∨ (B ∧ C)` |
| `Relation.ReflTransGen Next s₀ s` | zero or more steps lead from `s₀` to `s` |
| `b✝`, `c✝` | in the `tail` case: the states before and after the last step. `✝` marks a name you did not choose |
| `{ maxBal := …, votes := … }` | the state an action builds |
| `Function.update f k v` | the function `f` with its value at `k` replaced by `v` |
| `(if a = k then f else g) d` | a function chosen by the `if`, applied to `d` |

---

## Part 1 · `majorities_meet` (milestone 1)

Statement: two majorities `Q` and `Q'` have a common member `a`. Their sizes add up to more than `n`.

**R1 · `unfold D at h`** changes the **context**: in the hypothesis `h`, a defined name is replaced by its body.
`unfold D at h h'` does two at once. Placeholders: `D` is `Big`, defined by
`def Big (S : Finset (Fin 10)) : Prop := 5 < S.card`.

| Before | After |
|---|---|
| `hS : Big S ⊢ G` | `hS : 5 < S.card ⊢ G` |

**R2 · `apply Finset.inter_nonempty_of_card_lt_card_add_card hts hus`** changes the **goal**: "they overlap"
becomes a comparison of sizes. The lemma is `t ⊆ s → u ⊆ s → s.card < t.card + u.card → (t ∩ u).Nonempty`. You
give the two subset facts, and `apply` leaves the last hypothesis as the goal. Placeholders:
`{α : Type} [DecidableEq α] (s t u : Finset α) (hts : t ⊆ s) (hus : u ⊆ s)`.

| Before | After |
|---|---|
| `⊢ (t ∩ u).Nonempty` | `⊢ s.card < t.card + u.card` |

**R3 · `Finset.subset_univ s`** **closes** the goal `s ⊆ Finset.univ`. Use it as an argument of R2, with
`Finset.univ` as the big set. Placeholders: `{α : Type} [Fintype α] (s : Finset α)`.

| Before | After |
|---|---|
| `⊢ s ⊆ Finset.univ` | no goals |

**R4 · `rw [Finset.card_univ]`** changes the **goal**: the size of the set of all elements becomes the size of
the type. Placeholders: `{α : Type} [Fintype α]`.

| Before | After |
|---|---|
| `⊢ P Finset.univ.card` | `⊢ P (Fintype.card α)` |

**R5 · `rw [Fintype.card_fin]`** changes the **goal**: `Fin n` has `n` elements. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Fintype.card (Fin n))` | `⊢ P n` |

**R6 · `omega`** **closes** a linear equation or inequality over `ℕ` or `ℤ` that follows from the hypotheses.
Anything it cannot read, such as `Q.card`, is an unknown number. It does not look inside your definitions, so
do R1 first. Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `h₁ : c < 2 * a, h₂ : c < 2 * b ⊢ c < a + b` | no goals |

**R7 · `obtain ⟨a, ha⟩ := h`** changes the **context**: a nonempty set gives an element. Placeholders:
`{α : Type} (s : Finset α)`. The same pattern takes any `∃` or `∧` apart, also straight from a lemma:
`obtain ⟨a, ha, ha'⟩ := majorities_meet Q Q' hQ hQ'`. Write `-` for a part you do not need.

| Before | After |
|---|---|
| `h : s.Nonempty ⊢ G` | `a : α, ha : a ∈ s ⊢ G` |

**R8 · `Finset.mem_inter.1 ha`** changes the **context** (with `have`): a member of `s ∩ t` is a member of both.
It is also the proof you need after the witness in `exact ⟨a, …⟩`. Placeholders:
`{α : Type} [DecidableEq α] (s t : Finset α) (a : α)`.

| Before | After `have hb := Finset.mem_inter.1 ha` |
|---|---|
| `ha : a ∈ s ∩ t ⊢ G` | `hb : a ∈ s ∧ a ∈ t ⊢ G` |

**W1** finds a common member of two sets inside a set `S` with at most 8 members. Its goals:

```lean-goal
⊢ ∃ a ∈ A, a ∈ B
```

The middle step is a `have hne : (A ∩ B).Nonempty := by …` block, with R2 and `omega` inside it.

---

## Part 2 · `chosen_eq_safe` (milestone 2)

Statement: if `v` is chosen at `b`, and `v'` is safe at a higher ballot `b'`, then `v = v'`. This is the heart
of Paxos, and it needs no invariant. One majority voted for `v` at `b`. `SafeAt s b' v'`, used at the lower
ballot `b`, gives another majority. A common acceptor did vote at `b`, so its vote is for `v'` as well.

**R9 · `obtain ⟨x, hx, hall⟩ := h c hc`** changes the **context**. `h` is a `∀ c < b, ∃ …`: it takes the number
`c` and a proof `hc : c < b`, and `obtain` takes the resulting `∃` apart. It also looks through a defined name
(second row): `Stocked t m` is the guide's name for "for every amount below `m`, some set of three or more
tanks holds more than that". When the hypothesis is an `∃` or an `∧` itself, leave out `c hc`. Placeholders:
`{α : Type} (b c : ℕ) (A : α → Prop) (B : ℕ → α → Prop)`; in the second row `(t : Tanks) (m c : ℕ)`, with the
pattern `⟨S, hS, hall⟩`.

| Before | After |
|---|---|
| `h : ∀ c < b, ∃ x, A x ∧ B c x, hc : c < b ⊢ G` | `x : α, hx : A x, hall : B c x ⊢ G` |
| `h : Stocked t m, hc : c < m ⊢ G` | `S : Finset (Fin 4), hS : 2 < S.card, hall : ∀ i ∈ S, c < t.level i ⊢ G` |

**R10 · `have h₁ := hall a ha`** changes the **context**: it adds what `hall` says about the member `a`.
Placeholders: `{α : Type} (s : Finset α) (B : α → Prop) (a : α)`.

| Before | After |
|---|---|
| `hall : ∀ a ∈ s, B a, ha : a ∈ s ⊢ G` | `h₁ : B a ⊢ G` |

**R11 · `grind`** **closes** a goal that follows from the context by case splits and equalities. It knows that
`some a = some b` means `a = b`, and that `some a = none` is false. Placeholders:
`(x : Option ℕ) (a b : ℕ) (B : Prop)`.

| Before | After |
|---|---|
| `h₁ : x = some a, h₂ : x = some b ∨ x = none ∧ B ⊢ a = b` | no goals |

`grind` can also do R10 by itself, from `hall` and `ha`. Writing the two facts out shows you why the proof
works, and what is missing when it does not.

---

## Part 3 · `safeAt_step` (milestone 3)

Statement: if `w` is safe at `c` in the old state, it is safe at `c` after one step. The same majority still
works. The interesting action is `vote k b v`, for a member `k` of it that has not voted at `d` and has
`d < s.maxBal k`: the guard `h : s.maxBal k ≤ b` gives `d < b`, so the new vote is at another ballot.

**R12 · `intro x hx`** changes the **goal and the context**. The goal may be a name for a `∀ x < m, …`: `intro`
looks through it, so no `unfold` is needed. Placeholders: `(t : Tanks) (m : ℕ)`.

| Before | After |
|---|---|
| `⊢ Stocked t m` | `x : ℕ, hx : x < m ⊢ ∃ S, 2 < S.card ∧ ∀ i ∈ S, x < t.level i` |

**R13 · `refine ⟨w, hw, ?_⟩`** changes the **goal**: you give the witness and the proof of the first part, and
the rest is left. Placeholders: `{α : Type} (A B : α → Prop) (w : α) (hw : A w)`.

| Before | After |
|---|---|
| `⊢ ∃ x, A x ∧ B x` | `⊢ B w` |

**R14 · `cases hstep with | fill k h => ?_ | raise h => ?_`** changes the **goal list**: one goal per action.
The next state is replaced by the state the action builds, and the guards enter the context. `hstep` is used
up. Write each case's proof in place of its `?_`. In the exercise the patterns are `| advance k b h` and
`| vote k b v h hnone hsame hsafe`. You choose these names, so choose names that are not in the context yet: in
milestone 5 `b` is already the ballot of the vote you introduced, so write `| advance k c h` and
`| vote k c v h hnone hsame hsafe` there. Placeholders: `(t t' : Tanks) (P : Tanks → Prop) (hstep : Pump t t')`.

| Before | After |
|---|---|
| `hstep : Pump t t' ⊢ P t'` | `k : Fin 4, h : t.level k < t.limit ⊢ P { limit := t.limit, level := Function.update t.level k (t.level k + 1) }` (case `fill`) |
| | `h : t.limit < 100 ⊢ P { limit := t.limit + 1, level := t.level }` (case `raise`) |

**R15 · `simp only [Function.update_apply]`** changes the **goal**: the value of an updated function becomes an
`if`. The lemma is `Function.update f k v i = if i = k then v else f i`. `simp only` also reads a field off a
structure literal (second row). In a table `f : Fin 4 → ℕ → β` with one changed cell, only the outer update
becomes an `if` (third row); that is enough for R16. Placeholders:
`{β : Type} (f : Fin 4 → β) (k i : Fin 4) (v : β) (P : β → Prop)`, and `(m j : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f k v i)` | `⊢ P (if i = k then v else f i)` |
| `⊢ { limit := m, level := Function.update f k v }.level i ≤ { limit := m, level := Function.update f k v }.limit` | `⊢ (if i = k then v else f i) ≤ m` |
| `⊢ P (Function.update f k (Function.update (f k) m v) i j)` | `⊢ P ((if i = k then Function.update (f k) m v else f i) j)` |

**R16 · `grind` on a changed table** **closes** the goal: it splits on `i = k`, then on `j = m`, and uses the
other hypotheses in each case. Placeholders: `(f : Fin 4 → ℕ → Option ℕ) (k i : Fin 4) (m j v w : ℕ)`.

| Before | After |
|---|---|
| `hf : f i j = none, hw : (if i = k then Function.update (f k) m (some v) else f i) j = some w ⊢ w = v` | no goals |

**W2: a stable property.** `Stocked t m → Stocked t' m` for one `Pump` step: the same tanks do it, because
levels only grow. Its goals after R12, R13, `intro i hi`, and R14:

```lean-goal
⊢ Stocked t' m
⊢ ∃ S, 2 < S.card ∧ ∀ i ∈ S, x < t'.level i
⊢ ∀ i ∈ S, x < t'.level i
⊢ x < t'.level i
⊢ x < { limit := t.limit, level := Function.update t.level k (t.level k + 1) }.level i
⊢ x < { limit := t.limit + 1, level := t.level }.level i
```

---

## Part 4 · `Inv` (milestone 4)

You choose this definition: replace the `sorry` by a formula in `s`. An invariant is *inductive* when it holds
in every initial state and every step keeps it. "Chosen values agree" holds in every reachable state, but it is
not inductive. Take three acceptors: 0 voted for `y` at ballot 1 and for `x` at ballot 2, 1 voted for `x` at
ballot 2, and 2 has done nothing yet. Only `x` is chosen. If 2 now votes for `y` at ballot 1, which its guards
allow, `y` is chosen as well. No run reaches the first state (`x` was not safe at ballot 2), but an induction
that knows only "chosen values agree" cannot rule it out.

So speak about single votes. For each guard of `vote`, ask: is what it checked still true later? `hsafe` checked
`SafeAt`, and by milestone 3 that lasts. `hsame` checked the votes of one ballot, and votes never change. The
SKELETON names the two parts. State both with `∀` over acceptors, ballots and values, and join them with `∧`.
The guide's `Sound` is a two-part invariant of the tanks: `(∀ i, t.level i ≤ t.limit) ∧ 5 ≤ t.limit`.

There is no tactic to learn here. Test your formula on the refl case of milestone 5 and on the theorem
`later_votes_agree` before you do the long case.

---

## Part 5 · `inv_reachable` (milestone 5)

Statement: `Reachable s → Inv s`. `Reachable s` is an `∃` with an `∧` inside, so R9 gives `s₀`, `h₀ : Init s₀`
and the run `hr`. Then induct on the run.

**R17 · `induction hr with | refl => ?_ | tail _ hstep ih => ?_`** changes the **goal list**: one goal per rule
of `Relation.ReflTransGen r a b`. `refl` is the run of zero steps. `tail` is a run to some `b✝` followed by one
step `hstep : r b✝ c✝`; `ih` is the goal for `b✝`. The `_` skips the run to `b✝`. Placeholders:
`{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` (case `refl`) |
| | `hstep : r b✝ c✝, ih : P b✝ ⊢ P c✝` (case `tail`) |

**R18 · `simp [D, h₁, h₂]`** **closes** the goal `D t` when the values in it are known: it unfolds `D` and
rewrites with the facts. In the exercise a hypothesis `s₀.votes a b = some w` becomes `none = some w`, which is
false. Only the half of `Init s₀` about votes is needed for that. If you also pass the half about `maxBal`, the
proof still works, but Lean warns "This simp argument is unused". Placeholders: `(t : Tanks)`, and `D` is `Sound`.

| Before | After |
|---|---|
| `h₁ : t.limit = 5, h₂ : ∀ (i : Fin 4), t.level i = 0 ⊢ Sound t` | no goals |

**R19 · `refine ⟨?_, ?_⟩`** changes the **goal list**: a goal that is a name for `A ∧ B` becomes two goals. No
`unfold` is needed. Placeholders: `(t : Tanks)`.

| Before | After |
|---|---|
| `⊢ Sound t` | `⊢ ∀ (i : Fin 4), t.level i ≤ t.limit`, `⊢ 5 ≤ t.limit` |

**R20 · `apply lem hstep`** changes the **goal**: `lem` says that one step keeps `P`, so it is enough to prove
`P` for the old state. Here `lem` is a lemma that you proved before. Placeholders:
`(t t' : Tanks) (P : Tanks → Prop) (hstep : Pump t t') (lem : ∀ {u u' : Tanks}, Pump u u' → P u → P u')`.

| Before | After |
|---|---|
| `hstep : Pump t t' ⊢ P t'` | `hstep : Pump t t' ⊢ P t` |

**R21 · `simp only [Function.update_apply] at h`** changes the **context**: R15 inside a hypothesis. Use
`at h h'` for two. Placeholders: `(f : Fin 4 → ℕ) (k i : Fin 4) (v w : ℕ)`.

| Before | After |
|---|---|
| `h : Function.update f k v i = w ⊢ G` | `h : (if i = k then v else f i) = w ⊢ G` |

**W3: an invariant with two parts.** `CanReach t → Sound t`. The goals after R17, and after R19 in the `tail`
case:

```lean-goal
⊢ Sound t₀
⊢ Sound c✝
⊢ ∀ (i : Fin 4), c✝.level i ≤ c✝.limit
⊢ 5 ≤ c✝.limit
```

---

## Part 6 · `later_votes_agree`

Statement: in a reachable state, if `v` is chosen at `b`, then every vote at `b` or at a higher ballot `b'` is
for `v`. So a chosen value can never be replaced. Start with `inv_reachable hs` and take it apart (R9).

**R22 · `rcases Nat.lt_or_eq_of_le hle with hlt | heq`** changes the **goal list**: from `hle : m ≤ k`, one goal
with `m < k` and one with `m = k`. Placeholders: `(m k : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `hle : m ≤ k ⊢ G` | `hlt : m < k ⊢ G`, `heq : m = k ⊢ G` |

**R23 · `subst heq`** changes the **goal and the context**: `k` is replaced by `m` everywhere, and `heq` is gone.
Placeholders: `(m k : ℕ) (P Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `heq : m = k, h : Q k ⊢ P k` | `h : Q m ⊢ P m` |

**A majority has a member.** Milestone 1 also applies to a majority `Q` and itself. That gives an acceptor in `Q`
with no new counting.

**W4** goes from `<` to `≤` on a function `f : ℕ → ℕ`: R22, the lemma for `<`, then R23 and `rfl`.

```lean-goal
⊢ f m = f k
```

---

## Part 7 · `chosen_values_agree`

Statement: two values chosen in a reachable state are equal. One of the two ballots is the lower one. The value
chosen at the higher one has a vote there, and Part 6 applies to that vote.

**R24 · `rcases le_total m k with hle | hle`** changes the **goal list**: one goal with `m ≤ k` and one with
`k ≤ m`. Placeholders: `(m k : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hle : m ≤ k ⊢ G`, `hle : k ≤ m ⊢ G` |

**R25 · `apply Eq.symm`** changes the **goal**: it turns an equation around. When you have a proof `e` of
`b = a`, write `exact e.symm`; for a lemma with arguments, `exact (lem x y).symm`. Placeholders:
`{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ b = a` |

**W5** proves `f m = f k` for any `m` and `k` from W4: R24, then W4 once as it is and once with the roles
exchanged and `.symm`.

---

## Traps

- **Milestone 3 before `cases`.** `cases hstep` uses `hstep` up. After it, `apply safeAt_step hstep` fails with
  "Unknown identifier `hstep`". Without `safeAt_step` at all, the `advance` case fails with "Type mismatch":
  you have `SafeAt b✝ b w`, and the goal is `SafeAt` of the new state.
- "Tactic `rcases` failed: `ih : …` is not an inductive datatype" in milestone 5: your `Inv` is not a conjunction yet. It is
  still `sorry`, or it has only one part.
- While `Inv` is `sorry`, the refl case of milestone 5 stops at the goal `sorry`. Define `Inv` first.
- `grind` does not read a new vote through the structure literal and the nested `Function.update`. Without R15 or
  R21 it fails in every `vote` case. Its error message is long: read the hypotheses at the top, and ignore the
  "Goal diagnostics" below them.
- In milestone 5 the new vote is in the hypothesis `hw`, not in the goal, so use `at hw`. Without `at` you get
  "`simp` made no progress".
- Do not reuse a name in a `cases` pattern. In milestone 5, after `intro a b w hw`, the pattern `| advance k b h`
  hides your `b`: it is now printed `b✝`, and `b` means the ballot of the step. Then
  `exact ihsafe a b w hw` (`ihsafe` is the first part of `ih`) fails with "Application type mismatch: The
  argument `hw` has type … `.votes a b✝ = some w` but is expected to have type … `.votes a b = some w`". Write
  `| advance k c h`. The same holds for `v` in `| vote k c v …` if one of your votes is already for a `v`.
- Name all guards: `| vote k c v h hnone hsame hsafe`. With fewer names the rest are unnamed, and `hsafe` gives
  "Unknown identifier". The old state is a parameter of `Next`, so `| vote s k b v …` fails with "Too many
  variable names provided".
- Induct on the run `hr`, not on `hs : Reachable s`, which is an `∃`: `induction hs with | refl …` fails with
  "Invalid alternative name `refl`: Expected `intro`".
- Do not start an induction inside `later_votes_agree`. With `hv` and `hw` in the context, `ih` becomes
  `ChosenAt b✝ b v → b✝.votes a b' = some w → v = w`, which is too weak.
- `majorities_meet` takes the two sets first: `majorities_meet Q Q' hQ hQ'`. Without them: "Application type
  mismatch: The argument hQ …".
- `obtain … := hv` removes `hv`. If a later step needs it whole, take it apart inside the case that uses its
  parts.
- `omega` does not unfold `IsMajority`. Without R1 it reports a "possible counterexample".

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a definition in a hypothesis | `unfold D at h` | R1 |
| two sets overlap, by counting | `apply Finset.inter_nonempty_of_card_lt_card_add_card hts hus` | R2 |
| `s ⊆ Finset.univ` | `Finset.subset_univ s` | R3 |
| size of the set of all `Fin n` | `rw [Finset.card_univ, Fintype.card_fin]` | R4, R5 |
| linear arithmetic over `ℕ` | `omega` | R6 |
| a member of a nonempty set | `obtain ⟨a, ha⟩ := h` | R7 |
| member of an intersection | `Finset.mem_inter.1 ha` | R8 |
| use `∀ c < b, ∃ x, …` at one `c` | `obtain ⟨x, hx, hall⟩ := h c hc` | R9 |
| use `∀ a ∈ s, …` at one member | `have h₁ := hall a ha` | R10 |
| finish by cases on `∨` and `some`/`none` | `grind` | R11 |
| prove a named `∀ x < m, …` | `intro x hx` | R12 |
| prove `∃ x, A x ∧ B x` | `refine ⟨w, hw, ?_⟩` | R13 |
| one goal per action | `cases hstep with \| … => … \| … => …` | R14 |
| the new state at one acceptor | `simp only [Function.update_apply]`, also `at h` | R15, R21 |
| split on "is it the changed cell?" | `grind` | R16 |
| induct over the run | `induction hr with \| refl => ?_ \| tail _ hstep ih => ?_` | R17 |
| the initial state | `simp [D, h₁, h₂]` | R18 |
| prove an invariant with two parts | `refine ⟨?_, ?_⟩` | R19 |
| go back to the old state | `apply lem hstep` | R20 |
| split `m ≤ k` | `rcases Nat.lt_or_eq_of_le hle with hlt \| heq` | R22 |
| replace `k` by `m` | `subst heq` | R23 |
| order two numbers | `rcases le_total m k with hle \| hle` | R24 |
| turn an equation around | `apply Eq.symm`, `exact e.symm` | R25 |
| see the state | infoview | |
