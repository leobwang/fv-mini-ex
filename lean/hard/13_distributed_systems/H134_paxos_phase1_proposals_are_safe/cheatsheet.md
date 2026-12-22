# H134 · Paxos: the phase-1 max-vote rule proposes safe values: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `inductive`, `induction` and `cases`. The warm-ups
are E135 (majority quorums intersect), E138 (a lock server) and M221 (two-phase commit) for the induction over a
run, and above all H133 (Paxos voting). H133 has the same ballots, votes, promises, `SafeAt` and `ChosenAt`. If you
solved it, reuse your work: your proof of `majorities_meet` fits milestone 2 as it is, your `safeAt_step` fits
milestone 4 once its cases match the three steps here, and the argument for agreement returns in Part 7. The
entries for all of this are repeated here.
**New here:** proposals. In H133 a guard of `vote` demands `SafeAt` itself. Here a proposer looks at the votes of
one majority and applies the *max-vote rule*. The new work is the phase-1 lemma (the rule gives a safe value,
Part 3), and an invariant that links each vote to the proposal of its ballot.

**The model.** One step of `Next` is one atomic action. Its hypotheses are the *guards*: what must hold in the
old state for the step to happen.

| Step | Guard | What changes |
|---|---|---|
| `promise a b` | `a` has promised less than `b` | `maxBal a` becomes `b` |
| `propose b v Q` | no proposal at `b` yet; every member of the majority `Q` has promised `b` or more; `ShowsSafe s Q b v` | `prop b` becomes `some v` |
| `vote a b v` | `v` is proposed at `b`; `a` has promised at most `b`, and has not voted at `b` | `votes a b` becomes `some v`, and `maxBal a` becomes `b` |

**An example with three acceptors.** 0 and 1 promise ballot 1, 7 is proposed there, and both vote for it. So 7 is
chosen. Then 1 and 2 promise ballot 2, and the proposer of ballot 2 reads the votes of `Q = {1, 2}`. The highest
vote is 7, at ballot 1, so it must propose 7 again. Any majority it could have asked contains 0 or 1.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`. `G : Prop` is a goal that
  the entry leaves alone. "no goals" means that the tactic closed the goal.
- Entries that need a protocol use the guide's toy, a site with four water tanks and a wall of signs. `Site` has
  `level : Fin 4 → ℕ` and `sign : ℕ → Bool`. A `Work` step is `fill k` (one more unit in tank `k`) or `post c`
  (put up sign `c`, after checking `Deep t c`). `Deep t c` says that some set of at least two tanks holds `c`
  units or more. `Honest t` says that every sign on the wall is true.
- From toy to exercise: `Deep` is like `SafeAt` (a claim with a set as witness), and `Honest` is like role b of
  `Inv`. `post` is like `propose`. `fill` is like `promise` and `vote`: it changes what the claim is about. The
  toy has nothing like the max-vote rule: `post` checks `Deep` itself, but `propose` only checks `ShowsSafe`.
- `Big S` says that a set `S` of nodes out of 10 has more than 5 members.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `s.votes a c = some v`, `= none` | acceptor `a` voted for `v` at ballot `c`; `a` has not voted at `c` |
| `s.prop c = some v` | `v` is the proposal of ballot `c` |
| `c < s.maxBal a` | `a` has promised a ballot above `c`, so it will never vote at `c` from now on |
| `A ∨ B ∧ C` | `A ∨ (B ∧ C)`: `∧` binds tighter than `∨` |
| `∃ Q, IsMajority Q ∧ ∀ a ∈ Q, …` | some majority has the property `…` for every member |
| `∀ c < b, …` | `∀ c, c < b → …` |
| `∃ i ∈ A, i ∈ B` | `∃ i, i ∈ A ∧ i ∈ B` |
| `Finset.univ` | the set of all elements of a finite type, here all acceptors |
| `b✝`, `c✝` | in the `tail` case: the states before and after the last step. `✝` marks a name you did not choose |
| `b✝¹` | the old state again, after a plain `cases hstep`: the step's ballot is now called `b✝`, so Lean renames the state. With names for the step's variables (R17) the state stays `b✝` |
| `Function.update f k v` | the function `f` with its value at `k` replaced by `v` |
| `if i = k then v else w` | `v` when `i = k`, otherwise `w` |
| `(if a = a✝ then Function.update (s.votes a✝) b✝ (some v✝) else s.votes a) d` | the vote of `a` at `d` after a `vote` step: `votes` takes two arguments, so one `update` sits inside the other |

---

## Part 1 · `Inv`

A property is *inductive* when it holds in every initial state and every step keeps it. You need an inductive
property that implies both theorems.

Theorem (1), "every proposal is safe", is not inductive alone. Take three acceptors and a state with no
proposals, where 0 has voted for 7 and 1 has voted for 8, both at ballot 1. Both have promised ballot 2, and
acceptor 2 has done nothing. Theorem (1) is true there, since there is no proposal to check. But the max-vote rule
with `Q = {0, 1}` allows the proposal 7 at ballot 2, and 7 is not safe there: acceptor 2 has not promised to stay
out of ballot 1, so its vote could still make 8 chosen there. No run reaches that state, but an induction only
knows what `Inv` says. So `Inv` must also describe the votes.

**How to find `Inv`.**

1. Write one conjunct for each role in the SKELETON. Put each `∀ …` in its own parentheses.
2. Prove `safeAt_of_showsSafe` (Part 3) next. It is the place where `Inv` is used hardest: if one of its cases
   lacks a fact, that fact belongs in `Inv`.
3. Prove the other parts. If you change `Inv`, repeat step 2.

---

## Part 2 · `majorities_meet`

Statement: two sets of acceptors, each with more than half of all `n` acceptors, have a common member.

**R1 · `unfold D at h`** changes the **context**: in `h` the name `D` is replaced by its body. `omega` (R4)
does not look inside names, so do this for both hypotheses: `unfold D at h h'`. Placeholders:
`(S : Finset (Fin 10))`.

| Before | After |
|---|---|
| `hS : Big S ⊢ G` | `hS : 5 < S.card ⊢ G` |

**R2 · `apply Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ _) (Finset.subset_univ _)`**
changes the **goal**. The lemma is `t ⊆ s → u ⊆ s → s.card < t.card + u.card → (t ∩ u).Nonempty`: two subsets
of `s` overlap when their sizes add up to more than the size of `s`. Here `s` is `Finset.univ`, and
`Finset.subset_univ S` proves `S ⊆ Finset.univ`. Placeholders:
`{α : Type} [Fintype α] [DecidableEq α] (S T : Finset α)` (α is finite and has decidable equality, as `Fin n`).

| Before | After |
|---|---|
| `⊢ (S ∩ T).Nonempty` | `⊢ Finset.univ.card < S.card + T.card` |

**R3 · `rw [Finset.card_univ, Fintype.card_fin]`** changes the **goal**: the number of all elements of `Fin n`
is `n`. Placeholders: `(n : ℕ) (P : ℕ → Prop)`.

| Before | After `rw [Finset.card_univ]` | After `rw [Fintype.card_fin]` |
|---|---|---|
| `⊢ P Finset.univ.card` | `⊢ P (Fintype.card (Fin n))` | `⊢ P n` |

**R4 · `omega`** **closes** a goal that is a linear (in)equality over `ℕ` or `ℤ` and follows from the
hypotheses. Anything it cannot read, such as `S.card`, is an unknown number. Placeholders:
`(S T : Finset (Fin 10))`.

| Before | After |
|---|---|
| `h : 3 < S.card, h' : 2 * S.card ≤ T.card ⊢ 7 < T.card` | no goals |

**R5 · `obtain ⟨x, ha, hb⟩ := h`** changes the **context**: it takes an `∃` and the `∧` under it apart. It
also looks through a definition: `Deep t c`, `S.Nonempty` (`∃ x, x ∈ S`), and in the exercise `ChosenAt s b v`,
`SafeAt s c w` at a ballot, `Reachable s` and `Init s₀`. `have ⟨ha, hb⟩ := h` does the same and keeps `h`.
Placeholders: `{α : Type} (A B : α → Prop) (G : Prop)`; then `(t : Site) (c : ℕ)`; then `(S : Finset α)`;
last `(A B : Prop)`.

| Before | After |
|---|---|
| `h : ∃ x, A x ∧ B x ⊢ G` | `x : α, ha : A x, hb : B x ⊢ G` |
| `h : Deep t c ⊢ G` | `S : Finset (Fin 4), hS : 1 < S.card, hall : ∀ i ∈ S, c ≤ t.level i ⊢ G` |
| `h : S.Nonempty ⊢ G` | `x : α, hx : x ∈ S ⊢ G` |
| `h : A ∧ B ⊢ G` | `h : A ∧ B, ha : A, hb : B ⊢ G` (with `have`) |

**R6 · `Finset.mem_inter.1 h`** turns a proof of `a ∈ S ∩ T` into a proof of `a ∈ S ∧ a ∈ T`. The lemma is
`a ∈ S ∩ T ↔ a ∈ S ∧ a ∈ T`, and `.1` is its left-to-right half. `have h₁ := …` changes the **context**.
Placeholders: `{α : Type} [DecidableEq α] (S T : Finset α) (a : α)`.

| Before | After |
|---|---|
| `h : a ∈ S ∩ T ⊢ G` | `h : a ∈ S ∩ T, h₁ : a ∈ S ∧ a ∈ T ⊢ G` |

**W1** chains R1, R2, R4, R5, R6 on two sets inside a set of at most 8 nodes. It also shows how to write
`have hne : … := by` with its own indented proof.

---

## Part 3 · `safeAt_of_showsSafe`

Statement: if every member of the majority `Q` has promised ballot `b`, and `v` follows the max-vote rule for the
votes of `Q`, then `v` is safe at `b`. This is the phase-1 lemma. The rule looks only at one majority, and only at
its highest vote. The claim is about every ballot below `b`, and about every acceptor's future.

**R7 · `intro c hc`** changes the **goal and the context**: the `c` and the condition on it move into the
context. It looks through a definition, so it works on a goal `SafeAt s b v`. `∀ c < b, …` and `∀ a ∈ S, …` also
need two names. Placeholders: `(t : Site)`.

| Before | After |
|---|---|
| `⊢ Honest t` | `c : ℕ, hc : t.sign c = true ⊢ Deep t c` |

**R8 · `rcases h with h₁ | ⟨k, hk, ⟨x, hx⟩, hmax⟩`** changes the **goal list**: one goal for each side of an
`∨`. The pattern of the right side takes the `∃` and the `∧` apart, also the inner `∃`. It looks through a
definition, so it works on `hshow` directly. In `ShowsSafe` the inner `∃ a ∈ Q, …` has three parts (the
acceptor, its membership, its vote), so its pattern has three names. Placeholders:
`{α : Type} (A : Prop) (B C : ℕ → Prop) (D : α → ℕ → Prop)`.

| Before | After |
|---|---|
| `h : A ∨ ∃ k, B k ∧ (∃ x, D x k) ∧ C k ⊢ G` | `h₁ : A ⊢ G` |
| | `k : ℕ, hk : B k, x : α, hx : D x k, hmax : C k ⊢ G` |

**R9 · `refine ⟨S, hS, ?_⟩`** changes the **goal**: you name the witness of an `∃` and prove the first part of
the `∧`; the rest is the new goal. Placeholders: `(t : Site) (c : ℕ) (S : Finset (Fin 4))`.

| Before | After |
|---|---|
| `hS : 1 < S.card ⊢ Deep t c` | `⊢ ∀ i ∈ S, c ≤ t.level i` |

**R10 · `left` / `right`** changes the **goal**: you choose the side of the `∨` that you will prove.
Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ∨ B` | `⊢ A` (`left`) |
| `⊢ A ∨ B` | `⊢ B` (`right`) |

**R11 · `h.trans_le h'`** is a proof of `a < c` from `h : a < b` and `h' : b ≤ c`. With `exact` it **closes** the
goal. It also fits inside a pair: `exact ⟨h₁, h.trans_le h'⟩` proves `A ∧ a < c`. Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `h : a < b, h' : b ≤ c ⊢ a < c` | no goals |

**R12 · `rcases lt_trichotomy a b with hlt | heq | hgt`** changes the **goal list**: one goal for each order of
two numbers. The lemma is `lt_trichotomy a b : a < b ∨ a = b ∨ b < a`. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ G` | `hlt : a < b ⊢ G`, `heq : a = b ⊢ G`, `hgt : b < a ⊢ G` |

**R13 · `subst heq`** changes the **context and the goal**. From `heq : a = b` with `b` a variable, it replaces
`b` by `a` everywhere and removes `heq`. Placeholders: `(a b : ℕ) (P : ℕ → ℕ → Prop)`.

| Before | After |
|---|---|
| `heq : a = b, h : P b b ⊢ P a b` | `h : P a a ⊢ P a a` |

**R14 · `cases hx : f a with | none => … | some w => …`** changes the **goal list**: an `Option` value is
`none` or `some w`. `f a` is replaced in the goal, and `hx` records the case. So where the goal said
`f a = none`, it now says `none = none`: prove that with `rfl`, not with `hx`. Placeholders:
`{α V : Type} (f : α → Option V) (a : α) (P : Option V → Prop)`.

| Before | After |
|---|---|
| `⊢ P (f a)` | `hx : f a = none ⊢ P none`, `w : V, hx : f a = some w ⊢ P (some w)` |

**R15 · `rw [h] at h'`** changes the **context**: inside `h'`, the left side of `h` becomes its right side. Two
facts about the same `x` become one equation. Placeholders: `{V : Type} (x y : Option V) (v : V)`.

| Before | After |
|---|---|
| `h : x = some v, h' : x = y ⊢ G` | `h : x = some v, h' : some v = y ⊢ G` |

**W2** proves a claim for all `c < b` in three zones around a special `k`: R7, R12, then a different reason in
each zone. In the exercise each zone also needs its own majority.

---

## Part 4 · `safeAt_step`

Statement: if `w` is safe at `c`, it is still safe at `c` after any step. The state changes, but the majority that
was the witness before is also the witness after.

**R17 · `cases hstep with | fill k h => ?_ | post c h => ?_`** changes the **goal list**: one goal per step of
the protocol. The next state is replaced by the state the step builds, and the guards enter the context. Plain
`cases hstep` gives names with `✝`, which is enough for R19. Placeholders:
`(t t' : Site) (P : Site → Prop) (hstep : Work t t')`.

| Before | After |
|---|---|
| `hstep : Work t t' ⊢ P t'` | `k : Fin 4, h : t.level k < 100 ⊢ P { level := Function.update t.level k (t.level k + 1), sign := t.sign }` (case `fill`) |
| | `c : ℕ, h : Deep t c ⊢ P { level := t.level, sign := Function.update t.sign c true }` (case `post`) |

**R18 · `simp only [Function.update_apply]`** changes the **goal**: an updated function at `i` becomes an `if`.
The lemma is `Function.update f k v i = if i = k then v else f i`. `simp only` also reads a field off a state.
With `at h` it does the same in the **context**. Placeholders: `(f : Fin 4 → ℕ) (σ : ℕ → Bool) (k i : Fin 4)`,
`(v c d : ℕ)`.

| Before | After |
|---|---|
| `⊢ c ≤ { level := Function.update f k v, sign := σ }.level i` | `⊢ c ≤ if i = k then v else f i` |
| `h : { level := f, sign := Function.update σ c true }.sign d = true ⊢ G` | `h : (if d = c then true else σ d) = true ⊢ G` |

**R19 · `grind`** **closes** a goal by case splits, equalities and linear arithmetic. It splits every `if`, uses
the hypotheses (also those that start with `∀`), and knows that `some a` is never `none`. Placeholders:
`(f : Fin 4 → ℕ) (k i : Fin 4) (c : ℕ)`.

| Before | After |
|---|---|
| `h : c ≤ f i ⊢ c ≤ if i = k then f k + 1 else f i` | no goals |

**W3** proves that a `Work` step keeps `Deep`: take the set, use the same set, fix a member, note the old fact
about it, and split the step last. Before the split the state is
`hold : c ≤ t.level i`, with the goal

```lean-goal
⊢ c ≤ t'.level i
```

---

## Part 5 · `inv_of_reachable`

Statement: `Reachable s → Inv s`. The proof is an induction on the run.

**R21 · `induction hr with | refl => ?_ | tail _ hstep ih => ?_`** changes the **goal list**: one goal per
rule of `Relation.ReflTransGen r a b`. `refl` is the run of zero steps, so its goal is about the start `a`.
`tail` is a run to some `b✝` followed by one step `hstep : r b✝ c✝`; its goal is about `c✝`, and `ih` is the
same goal for `b✝`. Placeholders: `{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` (case `refl`) |
| | `hstep : r b✝ c✝, ih : P b✝ ⊢ P c✝` (case `tail`) |

**R22 · `simp [D, h₁, h₂, …]`** **closes** the goal at the start state: it unfolds the invariant `D` and uses the
facts about that state. An implication that starts with a false equation, such as `false = true` or
`none = some v`, holds. Placeholders: `(t : Site)`.

| Before | After |
|---|---|
| `hs : ∀ (c : ℕ), t.sign c = false ⊢ Honest t` | no goals |

**R23 · `apply l hstep`** changes the **goal**: with a stability lemma `l : r t t' → B t → B t'`, the goal about
the new state becomes the same goal about the old state. In the exercise `l` is `safeAt_step`. Placeholders:
`{α : Type} (r : α → α → Prop) (B : α → Prop) (t t' : α)`.

| Before | After |
|---|---|
| `hstep : r t t' ⊢ B t'` | `⊢ B t` |

**R20 · `split_ifs at h with heq`** changes the **goal list**: one goal per branch of the `if` in `h`. The name
`heq` stands for the condition in the first goal and for its negation in the second. Placeholders:
`{V : Type} (d c : ℕ) (x y z : Option V)`.

| Before | After |
|---|---|
| `h : (if d = c then x else y) = z ⊢ G` | `heq : d = c, h : x = z ⊢ G`, `heq : ¬d = c, h : y = z ⊢ G` |

**R16 · `simpa using h`** **closes** the goal: it simplifies `h` and the goal until they agree. `some a = some b`
becomes `a = b`, and `some a = none` becomes `False`, so a side of an `∨` that needs it disappears. For a smaller
fact, write `have e : w = v := by simpa using h`. Placeholders: `{V : Type} (v w : V) (R : Prop)`.

| Before | After |
|---|---|
| `h : some v = some w ∨ some v = none ∧ R ⊢ v = w` | no goals |

**W4** proves `CanReach t → Honest t` with this pattern. In the `tail` case it fixes a sign `d`, moves the goal to
the old state (R23), and splits the step. A sign is old (use `ih`) or new (use the guard):

```lean-goal
⊢ Deep c✝ d
⊢ Deep b✝ d
```

In the exercise the guard of `propose` is not `SafeAt` but `ShowsSafe`. Part 3 closes that gap.

---

## Part 6 · `proposals_are_safe`

Statement: in a reachable state every proposal is safe. There is no induction here. `have hinv :=
inv_of_reachable s hs` gives `Inv s`, and R5 takes it apart. Role b of `Inv` is the statement.

---

## Part 7 · `chosen_values_agree`

Statement: in a reachable state, if `v` is chosen at `b` and `v'` is chosen at `b'`, then `v = v'`. Again there is
no induction.

The two ballots play different roles: at the later one a proposal was made, and it is safe at the earlier one. So
prove the case `c < c'` once, as a fact `key` inside the proof, and use it for `b < b'` and for `b' < b`.

**W5** shows this on a function `f : ℕ → ℕ`: `have key : ∀ c d, c < d → f c = f d := by …`, then R12 on `a` and
`b`. For `b < a`, `key b a hgt` is the equation the other way round, and `h.symm` turns it. The entries are R5
(take a majority or a pair apart), R7, R12, R13, R15 and R16. After R15 the state has the shape of R16's
**Before** cell.

A majority always has a member: apply `majorities_meet` to the majority and itself.

## Traps

- In zone `c < k` of Part 3, `Q` is the wrong witness. A member of `Q` may have voted for some `w` at `c`, and
  the goal `some w = some v` cannot be proved. Use what `Inv` says about the proposal of ballot `k`.
- In Part 5, `cases hstep` before R23 removes `hstep`, and `apply safeAt_step hstep` then fails with
  "Unknown identifier `hstep`". Use R23 first, and split the step after it.
- In Part 4, `grind` without R18 before it fails on the `vote` step, where one `Function.update` sits inside
  another. `cases hstep <;> grind [SafeAt]` fails for this reason too: it closes `promise` and `propose`, and in
  `vote` it finds the old majority but does not evaluate the nested update. In Part 4, splitting the step last is
  not required. It only keeps the three goals short.
- `cases s.votes a c with` without a name (R14) loses the case: in the `some w` goal nothing says that `w` is a
  vote, so `Inv` cannot be applied. Write `cases hva : s.votes a c with`.
- In the `none` case after that split, `exact ⟨hva, …⟩` fails: "Application type mismatch", `hva` has type
  `s.votes a c = none` "but is expected to have type `none = none`". The split has already rewritten the goal, so
  the first part is `rfl`. In the other two zones there is no split, and there you do need the vote fact.
- `obtain ⟨hvp, hps⟩ := ih` removes `ih`. Milestone 3 needs it as `Inv …`. Use `have ⟨hvp, hps⟩ := ih` (R5).
- `some v = some w` and `some w = some v` are different to `exact` ("Type mismatch"). Use `h.symm`.
- Induct on the run `hr`, not on `hs`: `hs : Reachable s` is an `∃`, so `induction hs with | refl …` fails
  with "Invalid alternative name `refl`: Expected `intro`". Take it apart first (R5).
- `Next (s : St n V)` has `s` as a parameter, so a step's pattern names only what follows: `| promise a b h`.
  Writing `| promise s a b h` fails with "Too many variable names provided".
- `grind [Inv, ShowsSafe, SafeAt]` does not prove Part 3, and its error message is very long. Do not read all of
  it: split into the zones first.
- `Inv` with "every vote is for a safe value" in place of "every vote is for a proposal" is not enough: in zone
  `c = k`, two members of `Q` could then have voted for two different values.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a definition for `omega` | `unfold D at h h'` | R1 |
| two large sets overlap | `apply Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ _) (Finset.subset_univ _)` | R2 |
| count all of `Fin n` | `rw [Finset.card_univ, Fintype.card_fin]` | R3 |
| linear arithmetic | `omega` | R4 |
| take an `∃`, an `∧` or a definition of one apart | `obtain ⟨x, ha, hb⟩ := h` | R5 |
| the same, but keep `h` | `have ⟨ha, hb⟩ := h` | R5 |
| a member of `S ∩ T` | `Finset.mem_inter.1 h` | R6 |
| fix a ballot below `b`, or a member of `Q` | `intro c hc` | R7 |
| which side of an `∨` | `rcases h with h₁ \| ⟨k, hk, ⟨x, hx⟩, hmax⟩` | R8 |
| name the majority | `refine ⟨S, hS, ?_⟩` | R9 |
| choose a side to prove | `left` / `right` | R10 |
| `a < b`, `b ≤ c` give `a < c` | `h.trans_le h'` | R11 |
| compare two ballots | `rcases lt_trichotomy a b with hlt \| heq \| hgt` | R12 |
| use `heq : a = b` everywhere | `subst heq` | R13 |
| voted or not | `cases hx : f a with \| none => … \| some w => …` | R14 |
| `none = none` after that split | `rfl` | R14 |
| two facts about one value | `rw [h] at h'` | R15 |
| `some v = some w` to `v = w` | `simpa using h` | R16 |
| one goal per step of the protocol | `cases hstep` | R17 |
| evaluate the new state | `simp only [Function.update_apply]` (`at h`) | R18 |
| finish by cases | `grind` | R19 |
| split an `if` in a hypothesis | `split_ifs at h with heq` | R20 |
| induct over the run | `induction hr with \| refl => ?_ \| tail _ hstep ih => ?_` | R21 |
| the invariant at the start | `simp [D, h₁, h₂, …]` | R22 |
| move a stable fact to the old state | `apply l hstep` | R23 |
| a fact for both orders | `have key : ∀ c d, c < d → … := by` | W5 |
| see the state | infoview | |
