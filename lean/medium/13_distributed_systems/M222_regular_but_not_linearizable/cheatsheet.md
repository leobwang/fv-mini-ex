# M222 · A regular register history that is not linearizable: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `structure`, `inductive`, `∃` and lists.
**New here:** histories of a register and the two properties of them, reorderings of a list (`List.Perm`), and
refuting "some order works" by checking every order.

**The model.**

- **An operation** `op : Op` is `Op.wr v` (write `v`) or `Op.rd v` (a read that returned `v`). Where Lean knows
  that an `Op` is expected, you can write `.wr v` and `.rd v`.
- **A record** `r : Rec` is one finished operation: `⟨1, .rd 0, 1, 2⟩` is operation number 1, a read that
  returned 0, called at time 1 and answered at time 2. Every operation has its own number.
- **A history** is a `List Rec`. The position in the list means nothing; only the times do.
- **`precedes a b`** is `a.res < b.inv`: `a` was over before `b` began. If neither `precedes a b` nor
  `precedes b a` holds, the two operations overlap, and either may take effect first.
- **`legal x σ`** runs the operations of `σ` one at a time on a register that holds `x`. It is a `Bool`: `true`
  if every read returns the value that the register holds at that moment.
- **`Linearizable h`**: some reordering `σ` of `h` keeps every `precedes` and has `legal 0 σ = true`.
- **`Regular h`** is for a history with one writer. It looks at one read at a time: the read returns the last
  value written before it was called (0 if there is none), or the value of a write that overlaps it. Two reads
  are never compared with each other. In `H` no write is over before the second read is called, so that read
  may return 0, although the first read has already returned 1.
- **Why it matters:** a replicated store whose reads ask one quorum, and do not write the value back, can behave
  like `H`: a client sees the new value and then the old one again.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". `G : Prop` is a goal that the entry leaves alone.
- "no goals" means the tactic closed the goal.
- The guide's toy is a small game. A monster is a number, its strength. `play x ms` is `true` when a player of
  power `x` wins every fight against the monsters of the list `ms`, in that order: beating `m` needs `m ≤ x`,
  and raises the power to `x + m`. `Guards a b` (`b < a`: the stronger one) means that `a` must be fought
  before `b`. So `play` plays the role of the exercise's `legal`, and `Guards` that of `precedes`.
- `Coin.heads n` and `Coin.tails n` match the two constructors `Op.wr v` and `Op.rd v`; `IsHeads` matches
  `IsWrite`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `{ id := 1, op := Op.rd 0, inv := 1, res := 2 }` | the record `⟨1, .rd 0, 1, 2⟩` |
| `σ.Perm h` | `σ` is a reordering (permutation) of `h`: the same elements, each as often |
| `List.Pairwise R σ` | `R a b` holds whenever `a` stands before `b` in `σ` |
| `List.Pairwise (fun a b => ¬precedes b a) σ` | no operation of `σ` stands before one that precedes it |
| `legal 0 σ = true` | starting at 0, every read in `σ` returns the current value |
| `l.permutations'` | the list of all reorderings of `l` |
| `x :: l` | the list with first element `x` and then `l`; `[x, y]` is `x :: y :: []` |
| `case «0»` | the first of the goals that `fin_cases` produced |

---

## Part 1 · `swapped_linearizable`

Statement: `K` is linearizable. This is an `∃`, so you give the order and prove three facts about it.

**R1 · `refine ⟨w, ?_, ?_, ?_⟩`** changes the **goal list**: `∃ x, A x ∧ B x ∧ C x` becomes three goals about
your witness `w`. It works through the name `Linearizable`, so no `unfold` is needed. Placeholders:
`{α : Type} (A B C : α → Prop) (w : α)`; here `α` is `List Rec`, and `w` is a list written out.

| Before | After |
|---|---|
| `⊢ ∃ x, A x ∧ B x ∧ C x` | `⊢ A w`, `⊢ B w`, `⊢ C w` |

**R2 · `exact List.Perm.swap x y l`** **closes** the goal: exchanging the first two elements of a list is a
reordering. The lemma is `(y :: x :: l).Perm (x :: y :: l)`. Lean finds the arguments itself if you write
`List.Perm.swap _ _ _`, and it looks through a name such as `K`. Placeholders: `{α : Type} (x y : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ (y :: x :: l).Perm (x :: y :: l)` | no goals |

**R3 · `rw [List.pairwise_cons]`** changes the **goal**: the first element is compared with every later one, and
the rest of the list is left. `simp` applies it by itself until the list is empty. Then it needs the name of the
relation: `simp [Guards]` in W1. Placeholders: `{α : Type} (R : α → α → Prop) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ List.Pairwise R (a :: l)` | `⊢ (∀ a' ∈ l, R a a') ∧ List.Pairwise R l` |

**R4 · `simp only [play]`** changes the **goal**: one step of a function that is defined by recursion on a list.
On a concrete list, `simp [play]` takes every step and does the arithmetic. Placeholders:
`(x m : ℕ) (ms : List ℕ)`.

| Before | After |
|---|---|
| `⊢ play x (m :: ms) = true` | `⊢ (decide (m ≤ x) && play (x + m) ms) = true` |

**W1: a witness order.** A player of power 5 must beat the monsters 1 and 5, and 5 guards 1. The order
`[5, 1]` works. The goal, and the three goals after R1; R2, R3 and R4 close them:

```lean-goal
⊢ ∃ σ, σ.Perm [1, 5] ∧ List.Pairwise (fun a b => ¬Guards b a) σ ∧ play 5 σ = true
⊢ [5, 1].Perm [1, 5]
⊢ List.Pairwise (fun a b => ¬Guards b a) [5, 1]
⊢ play 5 [5, 1] = true
```

---

## Part 2 · `inversion_regular_not_linearizable`

Statement: `H` is regular, and `H` is not linearizable. `refine ⟨?_, ?_⟩` gives one goal for each.

### `Regular H`: a finite check

**R5 · `simp` on a quantifier over a concrete list** changes the **goal**: `∀ x ∈ [a, b]` becomes an `∧` over the
elements, and `∃ x ∈ [a, b]` an `∨`. Placeholders: `{α : Type} (P : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `⊢ ∀ x ∈ [a, b], P x` | `⊢ P a ∧ P b` |
| `⊢ ∃ x ∈ [a, b], P x` | `⊢ P a ∨ P b` |

**R6 · `simp` on an equation between constructors** changes the **goal**. The same constructor on both sides:
the arguments are equal, and a variable such as `v` is replaced at once. Different constructors: the equation is
`False`. So a clause about reads disappears for a write. Placeholders: `(P : ℕ → Prop) (a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ ∀ (v : ℕ), Coin.heads a = Coin.heads v → P v` | `⊢ P a` |
| `⊢ Coin.heads a ≠ Coin.tails b` | no goals |

**W3: name every definition.** `purse` is the list `[.heads 2, .tails 7]`. `simp [purse]` does R5, R6 and the
arithmetic, but it stops at the name `IsHeads`, which it was not given. `simp [purse, IsHeads]` closes the goal.

```lean-goal
⊢ ∀ c ∈ purse, ∀ (n : ℕ), c = Coin.tails n → 5 < n ∧ ¬IsHeads c
⊢ ¬IsHeads (Coin.tails 7)
```

### `¬ Linearizable H`: no order works

**R7 · `rintro ⟨x, ha, hb, hc⟩`** changes the **goal and the context**. `¬A` means `A → False`, so you may assume
the `∃`; the pattern takes it apart, one name for each part. It works through the name `Linearizable`.
Placeholders: `{α : Type} (A B C : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ¬∃ x, A x ∧ B x ∧ C x` | `x : α, ha : A x, hb : B x, hc : C x ⊢ False` |

**R8 · `rw [← List.mem_permutations'] at h`** changes the **context**. The lemma is
`s ∈ l.permutations' ↔ s.Perm l`, used from right to left. Now `h` says that `s` is in a list of finitely many
lists. Placeholders: `{α : Type} (s l : List α) (G : Prop)`.

| Before | After |
|---|---|
| `h : s.Perm l ⊢ G` | `h : s ∈ l.permutations' ⊢ G` |

**R9 · `fin_cases h`** changes the **goal list and the context**: one goal for each element of the list. `h`
leaves the context, and `x` is replaced by the element everywhere. Lean computes the list first, so
`h : s ∈ l.permutations'` works too when `l` is concrete. Placeholders:
`{α : Type} (P Q : α → Prop) (a b x : α)`.

| Before | After |
|---|---|
| `hq : Q x, h : x ∈ [a, b] ⊢ P x` | `hq : Q a ⊢ P a`, `hq : Q b ⊢ P b` |

**R10 · `simp [D₁, D₂] at h₁ h₂`** changes the **context**: it evaluates each hypothesis with the definitions you
name. If one of them becomes `False`, the goal is closed. Placeholders: `(a b : ℕ) (G : Prop)`; `D₁`, `D₂` are
`Guards` and `play`.

| Before | After |
|---|---|
| `h₁ : Guards a b, h₂ : play 3 [a] = true ⊢ G` | `h₁ : b < a, h₂ : a ≤ 3 ⊢ G` |
| `h : play 0 [1] = true ⊢ G` | no goals |

**W2: no order works.** With power 4 the player would have to start with monster 1, and monster 5 guards it. After
R7, R8 and R9 there is one goal for each of the two orders:

| Case | State | False because |
|---|---|---|
| `«0»` | `hord : List.Pairwise (fun a b => ¬Guards b a) [1, 5], hwin : play 4 [1, 5] = true ⊢ False` | `hord`: 5 guards 1 |
| `«1»` | `hord : List.Pairwise (fun a b => ¬Guards b a) [5, 1], hwin : play 4 [5, 1] = true ⊢ False` | `hwin`: 5 is stronger than 4 |

---

## Traps

- Write the constructors of `Op` with a dot. `⟨1, rd 0, 1, 2⟩` fails with "Unknown identifier `rd`".
- Copy the records exactly. With a wrong time in the witness, `List.Perm.swap _ _ _` fails with "Type mismatch";
  compare the two lists that the message prints.
- `simp [K]` does not prove `σ.Perm K` for a swapped list: it only writes `K` out and stops. Use R2. `decide`
  fails too, with "failed to synthesize Decidable".
- If the third goal becomes `⊢ False` after `simp [legal]`, your order is wrong: some read does not return the
  current value. That happens with `K` itself as the witness.
- If `simp` leaves a goal that still contains `precedes` or `IsWrite`, add that name to the list in brackets (W3).
  Without `IsWrite`, `Regular H` stops at `¬IsWrite` of the first read.
- The lemma of R8 ends in a prime. `fin_cases` works with `List.permutations'`. The lemma without the prime,
  `List.mem_permutations`, speaks about another function, `List.permutations`; `fin_cases` then fails with
  "(kernel) declaration has metavariables".
- After R8, do not call plain `simp at hperm`. `List.mem_permutations'` is a `simp` lemma, so `simp` turns the
  membership back into `σ.Perm H`.
- `fin_cases hperm` before R8 fails with "Application type mismatch": `σ.Perm H` is not a membership.
- After `fin_cases` there are six goals, and a tactic on the next line runs on the first only. Use `all_goals`.
- `legal` alone does not refute all six orders. In `case «4»` the order is legal, and `simp [legal] at hleg`
  leaves `hleg : True`; there `hord` is the false one. This case is the whole difference between regular and
  linearizable.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `∃ x, A ∧ B ∧ C` | `refine ⟨w, ?_, ?_, ?_⟩` | R1 |
| a list with its first two elements exchanged is a reordering | `exact List.Perm.swap _ _ _` | R2 |
| `Pairwise` on a concrete list | `simp [the relation]` | R3 |
| evaluate a recursive function on a concrete list | `simp [the function]` | R4 |
| `∀ x ∈ l`, `∃ x ∈ l` on a concrete list | `simp [the definitions]` | R5, R6 |
| refute `∃ x, A ∧ B ∧ C` | `rintro ⟨x, ha, hb, hc⟩` | R7 |
| "is a reordering of `l`" → "is in this finite list" | `rw [← List.mem_permutations'] at h` | R8 |
| one goal for each element of a finite list | `fin_cases h` | R9 |
| evaluate hypotheses; a false one closes the goal | `simp [D₁, D₂] at h₁ h₂` | R10 |
