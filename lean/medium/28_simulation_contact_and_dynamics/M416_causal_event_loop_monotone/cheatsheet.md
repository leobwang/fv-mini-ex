# M416 · Causal handlers keep the simulation clock monotone: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), including recursive functions on lists. **New here:** the event
queue of a discrete-event simulator, sorted lists as `List.Pairwise`, induction on fuel, and strengthening a
statement until its induction works.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`.
- `G` alone is any goal: the step changes a hypothesis and leaves the goal as it is.
- A name with a dagger, such as `n✝`, was chosen by Lean and cannot be typed. The `with` form of `induction`
  and `cases` lets you choose the names.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

Replace the `sorry` of a theorem by `by` and your tactics. The milestone already has its `by`. Your own lemmas go
above the theorem that uses them.

## Reading the goals

| You see | It means |
|---|---|
| `Ev` | the type of event payloads; the loop never looks at a payload, only the handler does |
| `e : ℕ × Ev` | an event: `e.1` is its absolute time in ticks, `e.2` its payload |
| `Sorted q` | the queue `q` is sorted by time |
| `List.Pairwise (fun x1 x2 => x1 ≤ x2) l` | how Lean prints `l.Pairwise (· ≤ ·)`: every entry of `l` is `≤` every later entry |
| `ins x q` | `q` with `x` inserted in front of the first event later than `x`; if `q` is sorted, that is behind all events with time `≤ x.1` |
| `insAll q (h e)` | `q` with all follow-ups of `e` inserted, one after another |
| `hc : Causal h` | `∀ e, ∀ x ∈ h e, e.1 ≤ x.1`; use it as a function: `hc e x hx : e.1 ≤ x.1` |
| `run h n q` | the event loop on queue `q`, for at most `n` events (`n` is the *fuel*: it makes the recursion end) |
| `(run h n q).1` | the recorded times, in processing order: the simulation clock |
| `(run h n q).2` | the queue that remains |
| `(a :: l, q).1` | the first part of a pair, so `a :: l`. `rw` and `exact` see through it |

The model claims only that the clock is monotone and the queue sorted. It does not claim that events with equal
times are processed in order of arrival, or that no event is lost. An endless simulation is cut off by the fuel.

---

## Part 1 · `clock_monotone`

Statement: if `h` is causal and `q` is sorted, then for every fuel `n` the recorded times never decrease and
the remaining queue is sorted. Induction on `n` does not prove this statement as it stands. You need two lemmas:
the milestone `insAll_facts` (stated in the file, you prove it), and a stronger version of the theorem, which you
state yourself.

### Induction and case splits

**R1 · `induction n generalizing b with | zero => … | succ n ih => …`** changes the **goal list**: one goal for
`0`, one for `n + 1` with the induction hypothesis (IH). `generalizing b` makes the IH hold for every `b`. You
need that when the recursive call changes `b`; the event loop changes its queue at each step. Hypotheses about
`b` move into the IH as premises. Placeholders: `(P : ℕ → ℕ → Prop) (n b : ℕ)`.

| Before | After |
|---|---|
| `n b : ℕ ⊢ P n b` | `⊢ P 0 b`, `a✝ : ∀ (b : ℕ), P n✝ b ⊢ P (n✝ + 1) b` |

**R2 · `induction xs generalizing b with | nil => … | cons x xs ih => …`** changes the **goal list**: the same
for a list. Placeholders: `{α : Type} (P : List α → ℕ → Prop) (xs : List α) (b : ℕ)`.

| Before | After |
|---|---|
| `xs : List α, b : ℕ ⊢ P xs b` | `⊢ P [] b`, `tail_ih✝ : ∀ (b : ℕ), P tail✝ b ⊢ P (head✝ :: tail✝) b` |

**R3 · `cases l with | nil => … | cons x l => …`** changes the **goal list**: one goal per shape of the list,
and no IH. Placeholders: `{α : Type} (P : List α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `l : List α ⊢ P l` | `⊢ P []`, `⊢ P (head✝ :: tail✝)` |

### Unfolding definitions

**R4 · `rw [f]`** changes the **goal**: a call of the recursive function `f` becomes the right side of the
equation that matches. The arguments must already have the shape of that equation, so split the list first (R3).
Placeholders: `(n a : ℕ) (l : List ℕ)`, and `f` with the equations `f 0 _ = []`, `f (n + 1) [] = []`,
`f (n + 1) (a :: l) = (a + n) :: f n l`.

| Before | After |
|---|---|
| `⊢ P (f (n + 1) (a :: l))` | `⊢ P ((a + n) :: f n l)` |

`simp [f]` unfolds and simplifies in one step. It closes a claim about the members of an empty result:

| Before | After |
|---|---|
| `⊢ ∀ s ∈ f 0 l, b ≤ s` | ∅ |

**R5 · `change T`** changes the **goal** to `T`, when both are equal by unfolding definitions. A `foldl` over
`x :: xs` equals the `foldl` over `xs` that starts one step later. Terms given to `exact`, `have` and `obtain` are
compared in the same way, so there you often need no `change`. Placeholders: `(a x : ℕ) (xs : List ℕ)`, and
`addAll a xs := xs.foldl (fun s x => s + x) a`.

| Before | After |
|---|---|
| `⊢ P (addAll a (x :: xs))` | `⊢ P (addAll (a + x) xs)` |

**R6 · `unfold D at h`** changes the **context**: the name `D` in `h` becomes its body. `unfold D` does this in
the goal. `rw` does not look inside a definition, so unfold before R7. Placeholders: `(l : List ℕ)`, and
`Up l := l.Pairwise fun a b => a < b`.

| Before | After |
|---|---|
| `h : Up l ⊢ G` | `h : List.Pairwise (fun a b => a < b) l ⊢ G` |

### Sorted lists

**R7 · `rw [List.pairwise_cons]`** changes the **goal**, or with `at h` the **context**. The lemma is
`(a :: l).Pairwise R ↔ (∀ b ∈ l, R a b) ∧ l.Pairwise R`: the head is related to everything behind it, and the
tail is sorted. Placeholders: `{α : Type} (R : α → α → Prop) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `h : List.Pairwise R (a :: l) ⊢ G` | `h : (∀ a' ∈ l, R a a') ∧ List.Pairwise R l ⊢ G` |
| `⊢ List.Pairwise R (a :: l)` | `⊢ (∀ a' ∈ l, R a a') ∧ List.Pairwise R l` |

**R8 · `List.Pairwise.nil`** **closes** `[].Pairwise R`: `exact List.Pairwise.nil`.

| Before | After |
|---|---|
| `⊢ List.Pairwise R []` | ∅ |

### Membership

**R9 · `rw [List.mem_cons]`** changes the **goal**, or with `at h` the **context**. The lemma is
`s ∈ a :: l ↔ s = a ∨ s ∈ l`. The given lemma `mem_ins` has the same form and is used in the same way.
Placeholders: `{α : Type} (s a : α) (l : List α)`.

| Before | After |
|---|---|
| `h : s ∈ a :: l ⊢ G` | `h : s = a ∨ s ∈ l ⊢ G` |

**R10 · `rcases h with rfl | h`** changes the **goal list**: one goal per side of `∨`. The pattern `rfl` uses the
equation at once, so the variable `s` disappears. With a name instead of `rfl` the fact stays in the context.
Placeholders: `(s a : ℕ) (B : Prop) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : s = a + 1 ∨ B ⊢ P s` | `⊢ P (a + 1)`, `h : B ⊢ P s` |

**R11 · `List.mem_cons_self`** proves `a ∈ a :: l`. Use it to apply a fact about all members to the head, which
changes the **context**. Placeholders: `{α : Type} (Q : α → Prop) (a : α) (l : List α)`.

| Before | After `have ha := h a List.mem_cons_self` |
|---|---|
| `h : ∀ y ∈ a :: l, Q y ⊢ G` | `ha : Q a ⊢ G` |

### Using facts

**R12 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: a conjunction becomes its parts. Three claims take
`⟨h1, h2, h3⟩`. The right side may also be a lemma or the IH applied to arguments. Without names, `h.1` and `h.2`
are the two parts. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `h1 : A, h2 : B ⊢ G` |

**R13 · `have h := ih c hc`** changes the **context**: it adds the IH at a value `c`. A generalized IH holds for
every value, so **you** choose `c`, and `hc` proves its premise. Choosing `c` well is a step of the proof.
Placeholders: `(A B : ℕ → Prop) (c : ℕ) (hc : A c)`.

| Before | After |
|---|---|
| `ih : ∀ (b : ℕ), A b → B b, hc : A c ⊢ G` | `h : B c ⊢ G` |

### Closing goals

**R14 · `tauto`** **closes** a goal that follows from the context by `∧`, `∨`, `¬`, `→` alone. Here it only
reorders an `∨`. Placeholders: `(A B C : Prop)`.

| Before | After |
|---|---|
| `h : (A ∨ B) ∨ C ⊢ B ∨ C ∨ A` | ∅ |

**R15 · `omega`** **closes** linear `=`, `≤`, `<` goals over `ℕ` and `ℤ` from the hypotheses in the context. It
treats `p.1` as an unknown number. It does not use a `∀`, so apply that to a value first.
Placeholders: `(p : ℕ × ℕ) (a s : ℕ)`.

| Before | After |
|---|---|
| `h1 : a ≤ p.1, h2 : p.1 ≤ s ⊢ a ≤ s` | ∅ |

### Worked combinations (W1, W2, on objects that are not the exercise's)

**W1: a fold, for every start value.** `addAll a xs = a + xs.sum`, by R2 with `generalizing a`. After R5 the
`cons` goal is

```lean-goal
⊢ addAll (a + x) xs = a + (x :: xs).sum
```

The start value is now `a + x`. With `generalizing a` the IH holds for it, and `rw [ih]` works. Without it the IH
is only about `addAll a xs`, and `rw [ih]` fails with "Did not find an occurrence of the pattern".

**W2: take a sorted list apart and build another one.** From `a :: b :: l` sorted, prove `a :: l` sorted. R7
twice on the hypotheses and once on the goal; the goal is then

```lean-goal
⊢ (∀ a' ∈ l, a ≤ a') ∧ List.Pairwise (fun x1 x2 => x1 ≤ x2) l
```

The second half is a part of the hypothesis. The first half needs R9 and R14.

---

## Part 2 · `acausal_breaks`

Statement: there are a sorted queue `q` and a handler `h` (payloads are numbers here) such that the times
recorded in two steps are not in order. By `clock_monotone` such an `h` cannot be causal. So the hypothesis
`Causal h` is needed. Give `q` and `h`, and let Lean compute.

**R16 · `refine ⟨a, k, ?_, ?_⟩`** changes the **goal**: it gives the witnesses of an `∃` and leaves the claims
about them. A constant function is written `fun _ => …`.
Placeholders: `{α β : Type} (A : α → Prop) (B : α → (α → β) → Prop) (a : α) (k : α → β)`.

| Before | After |
|---|---|
| `⊢ ∃ x f, A x ∧ B x f` | `⊢ A a`, `⊢ B a k` |

**R17 · `decide`** **closes** a concrete claim by computing whether it is true. No variable may be left in it, and
it does not look inside a definition such as `Up`: use R6 first.

| Before | After |
|---|---|
| `⊢ ¬List.Pairwise (fun x1 x2 => x1 < x2) [2, 1]` | ∅ |

**W3: a list and a function as a counterexample.** `∃ l k, Up l ∧ ¬ (l.map k).Pairwise (· < ·)`: the list
`[3, 5]` and the constant function `7`, then `unfold Up; decide` for the first claim and `decide` for the second.

---

## Traps

- Induction on the theorem as stated gets stuck at `e.1 ≤ a'` for every later time `a'`. The IH you
  have says nothing about this. Strengthen the statement, so that the IH does; or prove the missing bound as a
  separate lemma, with an induction of its own.
- In the induction step you choose the value for which you use the IH (R13). If the step fails with the old value,
  look at the goal that is left: it says which bound you need. `Causal` compares a follow-up only with `e.1`.
- `rw [run]` before the queue is split fails with "Failed to rewrite using equation theorems for `run`".
  Use `cases q` first (R3, R4).
- `rw [List.pairwise_cons] at hq` fails with "Did not find an occurrence of the pattern" while `hq` still says
  `Sorted (e :: q)`. Use `unfold Sorted at hq` first (R6).
- `decide` on `Sorted [(1, 0)]` fails with "failed to synthesize Decidable". Again, unfold first.
- If you leave out `generalizing q`, the IH is about the old queue only, and the loop never runs on it again (W1).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on fuel, for every `b` | `induction n generalizing b with` | R1 |
| induction on a list, for every `b` | `induction xs generalizing b with` | R2 |
| empty or non-empty list | `cases l with` | R3 |
| one step of a recursive function | `rw [f]`; for an empty result `simp [f]` | R4 |
| `foldl` over `x :: xs` → over `xs` | `change …`, or give the term directly | R5 |
| open a definition | `unfold D at h` / `unfold D` | R6 |
| sorted `a :: l` ↔ head bound and sorted tail | `rw [List.pairwise_cons]` (`at h`) | R7 |
| `[]` is sorted | `List.Pairwise.nil` | R8 |
| `s ∈ a :: l` → two cases | `rw [List.mem_cons] at h`, `rcases h with rfl \| h` | R9, R10 |
| the head is a member | `List.mem_cons_self` | R11 |
| parts of a conjunction | `obtain ⟨h1, h2⟩ := h` | R12 |
| the IH at a new value | `have h := ih c hc` | R13 |
| reorder `∧`, `∨` | `tauto` | R14 |
| chain `≤` over `ℕ` | `omega` | R15 |
| witnesses for `∃` | `refine ⟨a, k, ?_, ?_⟩` | R16 |
| a concrete claim | `decide` | R17 |
