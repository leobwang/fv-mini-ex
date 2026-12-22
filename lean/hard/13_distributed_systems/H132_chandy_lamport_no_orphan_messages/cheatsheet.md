# H132 · Chandy-Lamport snapshots are consistent: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `inductive`, `induction`, `cases` and lists.
E138 (a lock server) and M221 (two-phase commit) use the same induction over a run; its entries are repeated
here. **New here:** FIFO channels as lists, one per ordered pair of processes, and an inductive invariant that
says *where* in a list something is.

**The algorithm.** A snapshot of a running system cannot stop the clock: each process records its own state at
its own moment. The danger is a message that the snapshot shows as received and not as sent. Markers prevent
it. One step of `Next` is one atomic action, and its hypotheses are the *guards*.

| Step | Guard | What changes |
|---|---|---|
| `send p q` | `p ≠ q` | data goes to the end of the channel `p → q`. It is late if `p` has recorded |
| `initiate p` | `p` has not recorded | `p` records: its flag turns true, and a marker goes to the end of every channel `p → x`, `x ≠ p` |
| `recvData p q` | the head of `p → q` is data | the head is removed. If it is late and `q` has not recorded, `orphan` turns true |
| `recvFirstMarker p q` | the head of `p → q` is a marker, `q` has not recorded | the head is removed, then `q` records as in `initiate` |
| `recvLaterMarker p q` | the head of `p → q` is a marker, `q` has recorded | the head is removed |

**The model.** Channels lose, duplicate and reorder nothing: this is the reliable FIFO model. Without FIFO the
theorem is false, because a late message could overtake the marker. There is no crash action: a crashed process
takes no more steps, and the theorems cover that. What the snapshot records about the channels is not modeled.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`. `G : Prop` is a goal that
  the entry leaves alone.
- Entries that need a protocol use the guide's toy, a post office with four counters. `Office` has
  `line : Fin 4 → List ℕ` (the ticket numbers waiting at each counter; 0 is a closing sign),
  `closed : Fin 4 → Bool` and `evening : Bool`. A `Work` step is `join k x` (ticket `x > 0` joins line `k`),
  `bell` (it is evening, and every line gets a 0 at its end), `serve k x` (a customer leaves the head of the
  line) or `close k` (the clerk meets the 0 and closes). `Morning d` is the start, `Wanted d` the property we
  want, and `Sound d` the inductive invariant.
- From toy to exercise: a `line` is like a channel, and 0 is like a marker. `join` is like `send`, `bell` like
  `initiate` (a definition builds the new state), `serve` like `recvData`, and `close` like `recvFirstMarker`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `s.ch p q` | the channel from `p` to `q`, oldest message first |
| `Msg.data true`, `Msg.data false` | a late message; a message sent before its sender recorded |
| `s.ch p q = m :: rest` | `m` is the message that arrives next, and `rest` is behind it |
| `l ++ [m]` | the list `l` with `m` added at the end |
| `l = xs ++ m :: ys` | `m` is in `l`, `xs` is in front of it, `ys` is behind it |
| `setCh s.ch p q l` | all channels of `s`, with the one from `p` to `q` replaced by `l` |
| `record s p` | the state `s` after `p` has recorded and sent its markers |
| `Function.update f k v` | the function `f` with its value at `k` replaced by `v` |
| `if a = p ∧ b = q then v else w` | `v` for the channel from `p` to `q`, `w` for every other one |
| `s.orphan \|\| late && !s.recd q` | true if `s.orphan` is, or if `late` is true and `s.recd q` is false |
| `b✝`, `c✝` | in the `tail` case: the states before and after the last step. `✝` marks a name you did not choose |

---

## Part 1 · `Inv`

A property is *inductive* when it holds in every initial state and every step keeps it. You need an inductive
property that implies both theorems.

Theorem (1) alone is not inductive. Take a state where nobody has recorded, `orphan` is false, and the head of
some channel is `Msg.data true`. Theorem (1) is true there, and one `recvData` makes it false. No run reaches
that state, but an induction only knows what `Inv` says. So `Inv` must describe the channels.

**W1: the same problem on the toy.** `Wanted d` says "a closed counter means that it is evening". Try to prove
that `close` keeps it. The other counters are fine. For the counter `k` that closes, the proof gets stuck: the
clerk met the sign (`h : d.line k = 0 :: rest`), but `ih : Wanted d` says nothing about lines.

```lean-goal
⊢ d.evening = true
```

The stuck goal names the missing fact: a sign in a line means that it is evening. Add it to the invariant as one
more conjunct. That gives `Sound d`:
`(∀ k, d.closed k = true → d.evening = true) ∧ (∀ k, 0 ∈ d.line k → d.evening = true)`.

**How to find `Inv`.**

1. Take one channel, from `p` to `q`, and ask what it can hold. There are three situations: `p` has not
   recorded; `p` has recorded and `q` has not; both have. The SKELETON's roles b and c are the first two. In
   the third one, nothing needs to be said.
2. Write one conjunct per role, each in its own parentheses. Order matters in role c, so membership (`∈`) is
   not enough: write the list as `xs ++ m :: ys` and say what is in `xs`.
3. Prove the two theorems first (Parts 5 and 6), with `inv_step` still `sorry`. If one fails, `Inv` is too weak.
4. Prove `inv_step` (Part 3). If a step fails, read the goal that is left, change `Inv`, and repeat.

---

## Part 2 · `inv_init`

Statement: `Init s → Inv s`. Take `h₀` apart (R1), then simplify (R3).

**R1 · `obtain ⟨x, ha, hb⟩ := h`** changes the **context**: it takes an `∃` and the `∧` under it apart. It
also looks through a definition, so it works on `Reachable s`, `Init s` and `Inv s` directly. Write one name per
part, and `_` for a part you do not need. Placeholders: `{α : Type} (A B : α → Prop) (G : Prop)`; in the second
row `(d : Office)`, with the pattern `⟨hc, hz⟩`.

| Before | After |
|---|---|
| `h : ∃ x, A x ∧ B x ⊢ G` | `x : α, ha : A x, hb : B x ⊢ G` |
| `h : Sound d ⊢ G` | `hc : ∀ (k : Fin 4), d.closed k = true → d.evening = true, hz : ∀ (k : Fin 4), 0 ∈ d.line k → d.evening = true ⊢ G` |

**R3 · `simp [D, h₁, h₂, …]`** **closes** the goal at the start state: it unfolds the invariant `D` and uses
every fact about that state. `m ∈ []` is false and `false = true` is false, so an implication that starts with
one of them holds. Placeholders: `(d : Office)`.

| Before | After |
|---|---|
| `hl : ∀ (k : Fin 4), d.line k = [], hc : ∀ (k : Fin 4), d.closed k = false, he : d.evening = false ⊢ Sound d` | no goals |

---

## Part 3 · `inv_step`

Statement: `Inv s → Next s s' → Inv s'`. This is the main work. Take `hi` apart (R1), split the steps (R4), and
in each step split the conjuncts (R5) and compute the new state at one channel (R6).

### One step of the protocol

**R4 · `cases hstep with | join k x h => ?_ | …`** changes the **goal list**: one goal per step of the
protocol. The next state is replaced by the state the step builds, and the guards enter the context. A state
built by a definition stays folded (`ring d` here, `record s p` in the exercise). You can write each case's proof
in place of its `?_`. Placeholders: `(d d' : Office) (P : Office → Prop) (hstep : Work d d')`.

| Before | After |
|---|---|
| `hstep : Work d d' ⊢ P d'` | `k : Fin 4, x : ℕ, h : 0 < x ⊢ P { line := Function.update d.line k (d.line k ++ [x]), closed := d.closed, evening := d.evening }` (case `join`) |
| | `h : d.evening = false ⊢ P (ring d)` (case `bell`) |
| | `h : d.line k = x :: rest, hx : 0 < x ⊢ P { line := Function.update d.line k rest, closed := d.closed, evening := d.evening }` (case `serve`) |
| | `h : d.line k = 0 :: rest ⊢ P { line := Function.update d.line k rest, closed := Function.update d.closed k true, evening := d.evening }` (case `close`) |

**R5 · `refine ⟨h, ?_⟩`** changes the **goal list**: it proves a conjunction, or a name for one, part by part.
Put a proof you already have in its place, and `?_` for each part that is left. Four of the five steps do not
touch the ghost flag, so the old fact about it can go in directly. Placeholders: `(d : Office)`.

| Before | After |
|---|---|
| `h : ∀ (k : Fin 4), d.closed k = true → d.evening = true ⊢ Sound d` | `⊢ ∀ (k : Fin 4), 0 ∈ d.line k → d.evening = true` |

**R6 · `simp only [D, Function.update_apply]`** changes the **goal**: a field of the new state becomes its value.
It unfolds the definition `D` that builds the state (`ring` here; `setCh` and `record` in the exercise).
`Function.update_apply` is `Function.update f k v i = if i = k then v else f i`. In the exercise, do `intro a b`
first: the channel must be applied to `a` and `b`. Placeholders: `(d : Office) (k : Fin 4) (P : List ℕ → Prop)`;
in the second row `(f : Fin 4 → Bool) (k i : Fin 4) (v : Bool)`.

| Before | After |
|---|---|
| `⊢ P ((ring d).line k)` | `⊢ P (d.line k ++ [0])` |
| `⊢ P (Function.update f k v i)` | `⊢ P (if i = k then v else f i)` |

**R7 · `by_cases h : i = k`, then `subst h`** changes the **goal list**: one goal where `h : i = k`, one where
`h : ¬i = k`. In the first, `subst h` removes `k` and writes `i` for it everywhere, in the hypotheses too.
Placeholders: `(P : Fin 4 → Fin 4 → Prop) (i k : Fin 4)`.

| Before | After |
|---|---|
| `⊢ P i k` | `h : i = k ⊢ P i k`, `h : ¬i = k ⊢ P i k` |
| `h : i = k ⊢ P i k` | `⊢ P i i` (after `subst h`) |

**R8 · `grind`** **closes** a goal that follows from the hypotheses by case splits and equalities. It splits every
`if`, applies hypotheses that start with `∀`, and computes with lists: `x :: l = y :: l'` gives `x = y` and
`l = l'`, and `z ∈ l ++ [x]` means `z ∈ l` or `z = x`. It also knows that `Msg.marker` is not a `Msg.data …`.
Placeholders: `(l l' : List ℕ) (i k : Fin 4)`.

| Before | After |
|---|---|
| `h : ∀ x ∈ l, 0 < x, h' : ∀ x ∈ l', 0 < x ⊢ ∀ x ∈ if i = k then l ++ [7] else l', 0 < x` | no goals |

The message of a failed `grind` is long. Read only its first block: the hypotheses, down to `⊢ False`. They
describe the case it could not finish. Ignore everything from `[grind] Goal diagnostics` on.

### Lists that are split at one element

**R9 · `refine ⟨l, [], ?_, ?_⟩`** changes the **goal list**: it proves "there is a split" by giving one. `l ++ [m]`
is `l ++ m :: []`, so `l` is in front of `m` and nothing is behind it. With proofs in place of the `?_`, write
`exact ⟨l, [], proof₁, proof₂⟩`. Placeholders: `{α : Type} (l : List α) (m : α) (A : List α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ xs ys, l ++ [m] = xs ++ m :: ys ∧ A xs` | `⊢ l ++ [m] = l ++ [m]`, `⊢ A l` |

**R10 · `cases xs with | nil => ?_ | cons x xs => ?_`** changes the **goal list**: `xs` is empty, or it has a head
`x`. Use it when `he` writes one list in two ways. If `xs` is empty, the head is `m`; otherwise the head is `x`, a
member of `xs`. R8 reads that off `he`. Placeholders: `{α : Type} (a m : α) (l xs ys : List α) (G : Prop)`.

| Before | After |
|---|---|
| `he : a :: l = xs ++ m :: ys ⊢ G` | `he : a :: l = [] ++ m :: ys ⊢ G` (case `nil`) |
| | `he : a :: l = x :: xs ++ m :: ys ⊢ G` (case `cons`) |

**R11 · `have h₁ := h x (by simp [he])`** changes the **context**: it uses a fact about all members of `l` at one
member `x`. The proof `(by simp [he])` shows `x ∈ l`. `grind` often misses this step, because nothing in the
context says that the head of a list is a member. If `x` is the head in `x :: rest` itself, `(by simp)` is
enough. Placeholders: `{α : Type} (A : α → Prop) (l rest : List α) (x : α) (G : Prop)`.

| Before | After |
|---|---|
| `h : ∀ z ∈ l, A z, he : l = x :: rest ⊢ G` | `h₁ : A x ⊢ G` |

**W2** chains R10, R11 and R8. `he` writes one list in two ways, and `xs` holds only 5s. Case `nil` is closed by R8.
In case `cons`, R11 first gives `h₁ : x = 5`.

| Before | After R10 | After R11, in case `cons` |
|---|---|---|
| `he : a :: l = xs ++ 9 :: ys, hx : ∀ x ∈ xs, x = 5 ⊢ a = 5 ∨ a = 9` | `he : a :: l = [] ++ 9 :: ys ⊢ a = 5 ∨ a = 9`, `he : a :: l = x :: xs ++ 9 :: ys ⊢ a = 5 ∨ a = 9` | `h₁ : x = 5 ⊢ a = 5 ∨ a = 9` |

### Flags

**R12 · `cases hb : f i with | true => ?_ | false => ?_`** changes the **goal list**: one goal per value of the
flag `f i`. The value replaces `f i` in the goal, and `hb` records it. Placeholders:
`(f : Fin 4 → Bool) (i : Fin 4) (P : Bool → Prop)`.

| Before | After |
|---|---|
| `⊢ P (f i)` | `hb : f i = true ⊢ P true` (case `true`) |
| | `hb : f i = false ⊢ P false` (case `false`) |

**W3** proves `Sound d → Work d d' → Sound d'` with this pattern: R1, R4, then R5, `intro i`, R6 and R8. In
`close` it first proves `d.evening = true` from the sign in the line (R11), and then simplifies. The exercise's
`recvFirstMarker` needs no such fact first.
Its goals after R4:

```lean-goal
⊢ Sound { line := Function.update d.line k (d.line k ++ [x]), closed := d.closed, evening := d.evening }
⊢ Sound (ring d)
⊢ Sound { line := Function.update d.line k rest, closed := d.closed, evening := d.evening }
⊢ Sound { line := Function.update d.line k rest, closed := Function.update d.closed k true, evening := d.evening }
```

---

## Part 4 · `inv_of_reachable`

Statement: `Reachable s → Inv s`. The proof is an induction on the run. Take `hs` apart first (R1).

**R2 · `induction hr with | refl => ?_ | tail _ hstep ih => ?_`** changes the **goal list**: one goal per
rule of `Relation.ReflTransGen r a b`. `refl` is the run of zero steps, so its goal is about the start `a`.
`tail` is a run to some `b✝` followed by one step `hstep : r b✝ c✝`; its goal is about `c✝`, and `ih` is the
same goal for `b✝`. The `_` skips the run to `b✝`, which you do not need. Placeholders:
`{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` (case `refl`) |
| | `hstep : r b✝ c✝, ih : P b✝ ⊢ P c✝` (case `tail`) |

`refl` is Part 2, and `tail` is Part 3. Write `_` for the two states, which have no names you can type:
`inv_step _ _ ih hstep`. **W4** is the same proof for the post office. Its goals after R2:

```lean-goal
⊢ Sound d₀
⊢ Sound c✝
```

---

## Part 5 · `no_orphan`

Statement: if `s` is reachable, `s.orphan = false`. This is one conjunct of `Inv s`. Take
`inv_of_reachable s hs` apart (R1).

---

## Part 6 · `snapshot_complete`

Statement: if `s` is reachable, no channel holds a marker, and `p` has recorded, then every `q` has recorded.
Split on `q`'s flag (R12). If `q` has not recorded, `Inv s` puts a marker into the channel from `p` to `q`, and
`hd p q` says that there is none. For `hmem : Msg.marker ∈ s.ch p q`, rewrite with the split: `by simp [he]`.

**R13 · `exact absurd h h'`** **closes** any goal from a fact and its negation. `x ∉ l` means `¬(x ∈ l)`.
Placeholders: `(x : ℕ) (l : List ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h : x ∈ l, h' : x ∉ l ⊢ G` | no goals |

## Traps

- "No late message is on its way to a process that has not recorded" is false. After `initiate 0` and `send 0 1`,
  the channel from 0 to 1 is `[Msg.marker, Msg.data true]`, and process 1 has not recorded. The late message
  waits behind the marker. If you try this as a conjunct, `send` fails.
- "Every channel out of a process that has recorded holds a marker" is false too: the receiver takes the marker
  off. It holds only as long as the receiver has not recorded.
- Parentheses in `Inv`: `∀ p q, A → B ∧ C` means `∀ p q, (A → (B ∧ C))`. Without parentheses around each
  conjunct, the first `∀` contains all the others, and `obtain ⟨ho, hf, hm⟩ := hi` fails with "Tactic `rcases`
  failed: … is not an inductive datatype".
- `grind [record]` without R6 fails in `initiate`. It leaves `(record s p).recd a = false` in the context and
  does not see that this flag is an `if`. Do R6 first, with `Function.update_apply`.
- In R11, name the member: `hf p q hp _ (by simp [h])` fails with the goal
  `?m.21 = Msg.data late ∨ ?m.21 ∈ rest` (the number varies). `simp` cannot guess which member you mean.
- `cases s.recd q with`, without `hq :`, forgets what it split on. The goal becomes `false = true`, and nothing in
  the context says that `q` has not recorded.
- `Next` has `s` as a parameter, so a step's pattern names only what follows: `| send p q h`. Writing
  `| send s p q h` fails with "Too many variable names provided at alternative `send`: 4 provided, but 3 expected".
- Prove `hlate` before you split into conjuncts. A `have` belongs to one goal only.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take an `∃`, an `∧`, `Inv s` or `Reachable s` apart | `obtain ⟨x, ha, hb⟩ := h` | R1 |
| induct over the run | `induction hr with \| refl => ?_ \| tail _ hstep ih => ?_` | R2 |
| the invariant at the start | `simp [D, h₁, h₂, …]` | R3 |
| one goal per step of the protocol | `cases hstep with \| send p q h => ?_ \| …` | R4 |
| one goal per conjunct that is left | `refine ⟨h, ?_, ?_⟩` | R5 |
| the same tactic on every goal | `t <;> u` | TACTIC_STATES |
| read the new state at one channel | `simp only [D, Function.update_apply]` | R6 |
| is this the process that moved? | `by_cases h : i = k`, then `subst h` | R7 |
| finish by cases, equalities and lists | `grind` | R8 |
| the new message is the last one | `exact ⟨l, [], proof₁, proof₂⟩` | R9 |
| is there anything in front of `m`? | `cases xs with \| nil => ?_ \| cons x xs => ?_` | R10 |
| a fact about all members, at one member | `have h₁ := h x (by simp [he])` | R11 |
| split on a flag and remember it | `cases hb : f i with \| true => ?_ \| false => ?_` | R12 |
| a fact and its negation | `exact absurd h h'` | R13 |
| see the state | infoview | |
