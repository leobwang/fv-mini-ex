# H131 · Vector clocks characterize happens-before: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `structure`, `inductive`, `induction` and
`cases`. M216 (Lamport clocks) is the best preparation: it uses the same event model and a clock with a single
number. Nothing is imported from it, and every definition is repeated here. **New here:** vectors as functions
`Fin n → ℕ` with their `⊔`, `+` and `<` (Mathlib's `Pi.…` lemmas), `max_choice`, and strong induction on a
time stamp.

**The model.**

- **An event** is a pair `(p, k) : Ev n`, the `k`-th event of process `p`, counted from 0. `n` is the number
  of processes.
- **An execution** `X : Exec n` says which events are receives: `X.src f = some e` means that `f` receives the
  message sent at `e`, and `X.src f = none` means that `f` receives nothing. Its field `time` is a time stamp
  that grows along each process (`X.time_local p k`) and along each message (`X.time_msg e f h`), so
  happens-before has no cycles. The proof needs it once, in `witness`. Real processes never see it.
- **One step** `Step X e f` has two constructors. `Step.loc p k` goes from `(p, k)` to `(p, k + 1)`.
  `Step.msg e f h` goes from a send `e` to its receive `f`, where `h : X.src f = some e`.
- **Happens-before** `HB X e f` means that one or more steps lead from `e` to `f`. Two events are *concurrent*
  when neither happens before the other.
- **A vector clock** is any function `V : Ev n → Fin n → ℕ` that obeys the rule `IsVC X V`. `V e i` is slot `i`
  of the vector of event `e`. You get the rule as a hypothesis; nothing is computed by recursion.

**Why the theorem is useful.** Attach `V e` to each update `e`. To compare two updates later, compare two
vectors: `V e < V f` means that `f` could have seen `e`, and two incomparable vectors mean that the updates are
concurrent, a real conflict (W2). Lamport's single number cannot tell these two situations apart.

**The plan of the proof.**

| Milestone | It says | Used by |
|---|---|---|
| `rule_at` | the clock rule in one slot `i`, with an `if` for "+ 1" | 2, 3, 4, the theorem |
| `step_lt` | one step raises the vector | the theorem, → |
| `same_process` | on process `p`, later events are reached by a chain and have a larger slot `p` | the theorem, ← |
| `source_step` | a nonzero slot of another process was copied from an event one step earlier | `witness` |
| `witness` | a nonzero slot `p` of `V f` is the own number of some `(p, k)` that is `f` or happens before `f` | the theorem, ← |

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (or of your hypothesis). The step changes only the part inside `P (…)`.
  `G : Prop` is a goal that the entry leaves alone.
- "no goals" means the tactic closed the goal.
- `ι` is any index type; the exercise has `Fin n`. A vector is a function `u : ι → ℕ`. `[DecidableEq ι]` means
  that Lean can decide whether two indices are equal, which an `if i = j` needs. `[Preorder α]` means that `α`
  has a reflexive and transitive `≤` with its `<`. `ℕ` and vectors `Fin n → ℕ` both qualify.
- The guide's road network plays the role of the exercise's execution. `Pos` is a position `(street, block)`,
  `R : Roads` lists ferries (`R.ferry q = some p`: a ferry runs from `p` to `q`), `Move R` is one move, and
  `Reach R` is a chain of moves. `Move.drive s b` matches the exercise's `Step.loc p k`, and
  `Move.sail p q hf` matches `Step.msg e f h`. The function `climb` is defined by the two cases
  `(_, 0) => 0` and `(_, b + 1) => 2 * b`; it matches `prevV V`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `HB X e f` | event `e` happens before event `f`; a name for `Relation.TransGen (Step X) e f` |
| `Relation.TransGen r a b` | a chain of **one or more** `r`-steps leads from `a` to `b` |
| `V e`, `V e i` | the vector of event `e`, its slot for process `i` |
| `u ⊔ v` | on vectors: the larger number in every slot |
| `max a b` | on numbers: the larger of the two |
| `Pi.single j x` | the vector with `x` in slot `j` and 0 elsewhere |
| `(X.src f).elim 0 V i` | slot `i` of `V e` if `f` receives the message sent at `e`, and 0 if `f` receives nothing |
| `none.elim 0 V p` | that expression when nothing arrives: slot `p` of the zero vector, so 0 |
| `prevV V e` | the vector of the event before `e` on its process, zero if `e` is the first |
| `u < v` (vectors) | `u i ≤ v i` in every slot and `u i < v i` in at least one (R8) |
| `e.1`, `e.2` | the process of event `e`, its index on that process |
| `b✝`, `c✝` | names Lean made up for points of a chain (R29): in case `tail`, `c✝` is the last point and `b✝` the one before it |

---

## Part 1 · `rule_at` (milestone 1)

Statement: the clock rule in one slot,
`V e i = max (prevV V e i) ((X.src e).elim 0 V i) + if i = e.1 then 1 else 0`. The hypothesis `hV e` is an
equation between two vectors. Everything later works with numbers, so do this translation once.

**R1 · `have h := congrFun huv i`** changes the **context**: equal functions have equal values, so a vector
equation gives an equation in slot `i`. The lemma is `congrFun : f = g → ∀ a, f a = g a`. You can pass `hV e`
in place of `huv`; Lean looks through the name `IsVC`. Placeholders:
`{ι : Type} (u v : ι → ℕ) (i : ι) (G : Prop)`.

| Before | After |
|---|---|
| `huv : u = v ⊢ G` | `h : u i = v i ⊢ G` |

**R2 · `rw [Pi.add_apply] at h`** changes the **context**: a slot of a sum is the sum of the slots.
Placeholders: `{ι : Type} (u v : ι → ℕ) (i : ι) (P : ℕ → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `h : P ((u + v) i) ⊢ G` | `h : P (u i + v i) ⊢ G` |

**R3 · `rw [Pi.sup_apply] at h`** changes the **context**: a slot of `u ⊔ v` is the larger of the two slots.
Placeholders: as in R2.

| Before | After |
|---|---|
| `h : P ((u ⊔ v) i) ⊢ G` | `h : P (max (u i) (v i)) ⊢ G` |

**R4 · `rw [Pi.single_apply] at h`** changes the **context**: a slot of `Pi.single j x` is `x` if it is slot `j`,
and 0 otherwise. Placeholders: `{ι : Type} [DecidableEq ι] (i j : ι) (x : ℕ) (P : ℕ → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `h : P (Pi.single j x i) ⊢ G` | `h : P (if i = j then x else 0) ⊢ G` |

**W1: a vector equation read in one slot** (R1, R2, R4, then `omega`, R10). `w` is `u` with 3 added in slot `j`,
so no slot of `u` is larger than that of `w`. `omega` treats the `if` as an unknown number, which is at
least 0:

| After R1 | After R2 | After R4 |
|---|---|---|
| `h : w i = (u + Pi.single j 3) i ⊢ u i ≤ w i` | `h : w i = u i + Pi.single j 3 i ⊢ u i ≤ w i` | `h : w i = u i + if i = j then 3 else 0 ⊢ u i ≤ w i` |

---

## Part 2 · `step_lt` (milestone 2)

Statement: if `Step X e f`, then `V e < V f`. The rule for `f` takes a maximum that includes all of `V e`, so no
slot goes down. The "+ 1" makes one slot go up.

**R5 · `cases hm with | drive s b => ?_ | sail _ _ hf => ?_`** changes the **goal list**: one goal per
constructor. In the first case the two ends of the step are replaced by the pairs the constructor builds. In
the second they stay, and the premise enters the context. The two `_` stand for the constructor's arguments
`p` and `q`, which are already in the context. You can also write each case's proof in place of its `?_`.
Placeholders: `(R : Roads) (p q : Pos) (P : Pos → Pos → Prop)`.

| Before | After |
|---|---|
| `hm : Move R p q ⊢ P p q` | `s : Fin 3, b : ℕ ⊢ P (s, b) (s, b + 1)` (case `drive`) |
| | `hf : R.ferry q = some p ⊢ P p q` (case `sail`) |

**R6 · `rw [h, Option.elim_some]`** changes the **goal**. `o.elim d u` reads an optional value `o`: it is `u a`
when `o = some a`, and the default `d` when `o = none`. `rw [h]` puts in the value, and the lemma
`(some a).elim d u = u a` evaluates. Placeholders:
`{α β : Type} (o : Option α) (a : α) (d : β) (u : α → β) (P : β → Prop)`.

| Before | After `rw [h]` | After `rw [Option.elim_some]` |
|---|---|---|
| `h : o = some a ⊢ P (o.elim d u)` | `⊢ P ((some a).elim d u)` | `⊢ P (u a)` |

**R7 · `exact le_max_left _ _`, `exact le_max_right _ _`** **close** a goal that says a number is at most a
maximum in which it is the left or the right part. `exact` also evaluates a function defined by cases, so the
third row needs no extra step. Placeholders: `(a b c : ℕ) (s : Fin 3)`.

| Before | Write | After |
|---|---|---|
| `⊢ a ≤ max a b` | `exact le_max_left _ _` | no goals |
| `⊢ b ≤ max a b` | `exact le_max_right _ _` | no goals |
| `⊢ 2 * b ≤ max (climb (s, b + 1)) c` | `exact le_max_left _ _` | no goals |

**R8 · `rw [Pi.lt_def, Pi.le_def]`** changes the **goal**: `u < v` on vectors is `≤` in every slot and `<` in at
least one. Then `constructor` gives the two parts. Placeholders: `{ι : Type} (u v : ι → ℕ)`.

| Before | After `rw [Pi.lt_def]` | After `rw [Pi.le_def]` |
|---|---|---|
| `⊢ u < v` | `⊢ u ≤ v ∧ ∃ i, u i < v i` | `⊢ (∀ (i : ι), u i ≤ v i) ∧ ∃ i, u i < v i` |

**R9 · `rw [if_pos rfl] at h`, `rw [if_neg hp, add_zero] at h`** change the **context**: an `if` becomes its
first value when the condition is true, and its second when it is false. `if_pos` takes a proof of the
condition; for `a = a` that is `rfl`. `if_neg` takes a proof of its negation. Placeholders:
`{α : Type} [DecidableEq α] (a b : α) (m : ℕ) (P : ℕ → Prop) (G : Prop)`.

| Before | Write | After |
|---|---|---|
| `h : P (m + if a = a then 5 else 0) ⊢ G` | `rw [if_pos rfl] at h` | `h : P (m + 5) ⊢ G` |
| `hp : a ≠ b, h : P (m + if a = b then 5 else 0) ⊢ G` | `rw [if_neg hp] at h` | `h : P (m + 0) ⊢ G` |
| `h : P (m + 0) ⊢ G` | `rw [add_zero] at h` | `h : P m ⊢ G` |

**R10 · `omega`** **closes** a goal that follows from the context by linear arithmetic over `ℕ` or `ℤ`. It reads
`max` and `min`. Anything else, such as `V e i` or an `if` over `ℕ`, is an unknown number. It closes **any** goal when
the hypotheses about numbers contradict each other. Placeholders: `(a b m : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h : m = max a b + 4 ⊢ b + 2 < m` | no goals |
| `h : b < 0 ⊢ G` | no goals |

**W2: vectors compare slot by slot.** `(2, 0)` and `(1, 1)` are incomparable, since each is larger in one slot.
Two events with these clocks are concurrent. `decide` alone fails on `<` between vectors; after R8 it works:

```lean-goal
⊢ ¬![2, 0] < ![1, 1] ∧ ¬![1, 1] < ![2, 0]
```

---

## Part 3 · `same_process` (milestone 3)

Statement: for `k < k'`, a chain leads from `(p, k)` to `(p, k')`, and `V (p, k) p < V (p, k') p`. A process
adds 1 to its own slot at every event, so its own slot numbers its events.

**R11 · `induction c with | zero => ?_ | succ m ih => ?_`** changes the **goal list**: `c = 0`, and `c = m + 1`
with the statement for `m` as `ih`. A hypothesis about `c` is evaluated in each case, and in `ih` it becomes a
premise that you must prove. Placeholders: `(P : ℕ → ℕ → Prop) (b c : ℕ)`.

| Before | After |
|---|---|
| `h : b < c ⊢ P b c` | `h : b < 0 ⊢ P b 0` (case `zero`) |
| | `ih : b < m → P b m, h : b < m + 1 ⊢ P b (m + 1)` (case `succ`) |

**R12 · `simp only [climb] at h`** changes the **context**: a function defined by cases is replaced by its value,
once its argument shows which case applies. Placeholders: `(s : Fin 3) (b m : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h : m = climb (s, b + 1) + 5 ⊢ G` | `h : m = 2 * b + 5 ⊢ G` |

**R13 · `rcases Nat.lt_succ_iff_lt_or_eq.mp h with hm | rfl`** changes the **goal list**. The lemma is
`a < b.succ ↔ a < b ∨ a = b` (`b.succ` is `b + 1`), and `.mp` uses it from left to right. The pattern `rfl` uses
the equation at once: one variable disappears. Placeholders: `(P : ℕ → ℕ → Prop) (b m : ℕ)`.

| Before | After |
|---|---|
| `h : b < m + 1 ⊢ P b m` | `hm : b < m ⊢ P b m` (case `inl`) |
| | `⊢ P b b` (case `inr`) |

**R14 · chains: `Relation.TransGen.single`, `.tail`, `.trans`** **close** a goal `Relation.TransGen r a c`. A
chain is one step, or a chain with one more step at its end, or two chains joined. They work on a goal
`HB X e f` directly, without `unfold`. Placeholders: `{α : Type} (r : α → α → Prop) (a b c : α)`.

| Before | Write | After |
|---|---|---|
| `hab : r a b ⊢ Relation.TransGen r a b` | `exact Relation.TransGen.single hab` | no goals |
| `h : Relation.TransGen r a b, hbc : r b c ⊢ Relation.TransGen r a c` | `exact h.tail hbc` | no goals |
| `h : Relation.TransGen r a b, h' : Relation.TransGen r b c ⊢ Relation.TransGen r a c` | `exact h.trans h'` | no goals |

**R15 · `exact Move.drive s b`, `exact Move.sail p q hf`** **close** a goal that is one step. The arguments of the
first are the **starting** point. Placeholders: `(R : Roads) (s : Fin 3) (b : ℕ) (p q : Pos)`.

| Before | After |
|---|---|
| `⊢ Move R (s, b) (s, b + 1)` | no goals |
| `hf : R.ferry q = some p ⊢ Move R p q` | no goals |

**R16 · `exact lt_trans h₁ h₂`** **closes** `u < w`: it joins two inequalities that share the middle term. It
works on numbers and on vectors. Either argument can itself be a lemma applied to its arguments. Placeholders:
`{α : Type} [Preorder α] (u v w : α)`.

| Before | After |
|---|---|
| `h₁ : u < v, h₂ : v < w ⊢ u < w` | no goals |

**R17 · `obtain ⟨x, hA, hB⟩ := h`** changes the **context**: an `∃` and its `∧` are taken apart, and each part gets
a name. `h` can be a lemma applied to its arguments. For a plain `A ∧ B`, write `obtain ⟨h₁, h₂⟩ := h`.
Placeholders: `{α : Type} (A B : α → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `h : ∃ x, A x ∧ B x ⊢ G` | `x : α, hA : A x, hB : B x ⊢ G` |

**W3: a chain along a street** (R11, then R14 with R15). There is no hypothesis about `b` here, so `ih` has no
premise:

| Before | After R11 |
|---|---|
| `⊢ Reach R (s, 0) (s, b + 1)` | `⊢ Reach R (s, 0) (s, 0 + 1)` (case `zero`) |
| | `ih : Reach R (s, 0) (s, m + 1) ⊢ Reach R (s, 0) (s, m + 1 + 1)` (case `succ`) |

---

## Part 4 · `source_step` (milestone 4)

Statement: if `p ≠ f.1` and `0 < V f p`, then some `g` has `Step X g f` and `V g p = V f p`. An event of another
process does not add to slot `p`; it copies the slot from its previous event or from the message.

**R18 · `rw [h₁] at h₂ ⊢`** changes the **context and the goal**: the left side of `h₁` is replaced by its right
side in `h₂` and in the goal (`⊢`). With `←` it goes the other way: the right side is replaced by the left.
Placeholders: `{α : Type} (x a : α) (P Q : α → Prop)`.

| Before | Write | After |
|---|---|---|
| `h₁ : x = a, h₂ : P x ⊢ Q x` | `rw [h₁]` at `h₂` and the goal | `h₂ : P a ⊢ Q a` |
| `h₁ : x = a, h₂ : P a ⊢ Q a` | `rw [← h₁]` at `h₂` and the goal | `h₂ : P x ⊢ Q x` |

**R19 · `rcases max_choice a b with hm | hm`** changes the **goal list**: the maximum of two numbers is one of
them. The lemma is `max_choice a b : max a b = a ∨ max a b = b`. The goal itself does not change until you
`rw [hm]`. Placeholders: `(a b : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (max a b)` | `hm : max a b = a ⊢ P (max a b)` (case `inl`) |
| | `hm : max a b = b ⊢ P (max a b)` (case `inr`) |

**R20 · `obtain ⟨s, b⟩ := q`** changes the **goal and the context**: a pair is replaced by its two parts
everywhere. Placeholders: `(P : Pos → Prop) (q : Pos)`.

| Before | After |
|---|---|
| `q : Pos ⊢ P q` | `s : Fin 3, b : ℕ ⊢ P (s, b)` |

**R21 · `cases b with | zero => ?_ | succ k => ?_`** changes the **goal list**: a natural number is `0` or
`k + 1`. After it, a function defined by those two cases can be evaluated. Placeholders:
`(P : Pos → Prop) (s : Fin 3) (b : ℕ)`.

| Before | After |
|---|---|
| `b : ℕ ⊢ P (s, b)` | `⊢ P (s, 0)`, `k : ℕ ⊢ P (s, k + 1)` |

**R22 · `simp at h`, `simp [climb] at h`** **closes** the goal when `h` is false by computation. Both
hypotheses below say `0 < 0`. Give `simp` the name of your own function if one must be evaluated. Placeholders:
`{α ι : Type} (u : α → ι → ℕ) (i : ι) (s : Fin 3) (G : Prop)`.

| Before | Write | After |
|---|---|---|
| `h : 0 < none.elim 0 u i ⊢ G` | `simp at h` | no goals |
| `h : 0 < climb (s, 0) ⊢ G` | `simp [climb] at h` | no goals |

**R23 · `exact ⟨a, ha, rfl⟩`** **closes** `∃ x, A x ∧ B x`: the witness first, then a proof of each part. `rfl`
proves an equation whose two sides compute to the same value. A part that is an `∨` needs R27. Placeholders:
`(A : Pos → Prop) (s : Fin 3) (b : ℕ)`; the entry's term is `⟨(s, b), ha, rfl⟩`.

| Before | After |
|---|---|
| `ha : A (s, b) ⊢ ∃ q, A q ∧ 2 * q.2 = climb (s, b + 1)` | no goals |

**R24 · `cases ho : o with | none => ?_ | some a => ?_`** changes the **goal list**: an optional value is `none` or
`some a`. The name `ho :` keeps the answer as an equation. `o` is replaced in the goal but not in the
hypotheses; use `rw [ho] at h` there. Placeholders: `{α : Type} (o : Option α) (P Q : Option α → Prop)`.

| Before | After |
|---|---|
| `h : Q o ⊢ P o` | `h : Q o, ho : o = none ⊢ P none` (case `none`) |
| | `h : Q o, ho : o = some a ⊢ P (some a)` (case `some`) |

---

## Part 5 · `witness` (milestone 5)

Statement: if `0 < V f p`, then some event `(p, k)` has `V (p, k) p = V f p`, and it is `f` or happens before `f`.
Walk back from `f` with `source_step`. The index need not get smaller on such a walk (a message can come from an event
with a larger index), but the time stamp does, so the induction is on `X.time f`.

**R25 · `induction hk : size x using Nat.strong_induction_on generalizing x with | _ k ih => ?_`** keeps the
**goal** and changes the **context**: `ih` gives the statement for every element of smaller size. `hk :`
remembers what `k` is. `generalizing x` makes `ih` speak about all elements, not only about `x`; without it `ih`
is useless here. A hypothesis about `x`, such as `h`, becomes a premise of `ih`. To use it on `y`, write
`ih (size y) hlt y hy rfl` with `hlt : size y < k` and `hy : Q y`. In the exercise, `f` is an implicit
argument, so you leave it out. Placeholders: `{α : Type} (size : α → ℕ) (Q P : α → Prop) (x : α)`.

| Before | After |
|---|---|
| `h : Q x ⊢ P x` | `ih : ∀ m < k, ∀ (x : α), Q x → size x = m → P x, h : Q x, hk : size x = k ⊢ P x` |

**R26 · `by_cases hp : A`, then `subst hp`.** The first changes the **goal list**: one goal where `A` holds and one
where it does not. The second changes the **goal and the context**: for an equation `s = …` with a variable `s`,
it replaces `s` everywhere and removes `hp`. Placeholders: `(P : Fin 3 → Pos → Prop) (s : Fin 3) (q : Pos)`.

| Before | After |
|---|---|
| `⊢ P s q` | `hp : s = q.1 ⊢ P s q`, `hp : ¬s = q.1 ⊢ P s q` (after `by_cases hp : s = q.1`) |
| `hp : s = q.1 ⊢ P s q` | `⊢ P q.1 q` (after `subst hp`) |

**R27 · `Or.inl h`, `Or.inr h`** prove an `∨`: you choose the side that you can prove. `Or.inl` takes a proof of
the left side, `Or.inr` a proof of the right side. The first two rows **close** the goal. Inside `⟨…⟩` they prove
a part that is an `∨`, and with `?_` in place of the proof, that side becomes the **goal** (third row).
Placeholders: `(A B : Prop)`; in the third row `{α : Type} (A B C : α → Prop) (a : α)`.

| Before | Write | After |
|---|---|---|
| `h : A ⊢ A ∨ B` | `exact Or.inl h` | no goals |
| `h : B ⊢ A ∨ B` | `exact Or.inr h` | no goals |
| `ha : A a ⊢ ∃ x, A x ∧ (B x ∨ C x)` | `refine ⟨a, ha, Or.inr ?_⟩` | `⊢ C a` |

**R28 · `rcases h with rfl | h`** changes the **goal list**: one goal per side of an `∨`. The pattern `rfl` uses the
equation at once, so the variable `p` is replaced by `(s, b)` everywhere. Placeholders:
`(R : Roads) (P : Pos → Prop) (p : Pos) (s : Fin 3) (b : ℕ)`.

| Before | After |
|---|---|
| `h : (s, b) = p ∨ Reach R (s, b) p ⊢ P p` | `⊢ P (s, b)` (case `inl`) |
| | `h : Reach R (s, b) p ⊢ P p` (case `inr`) |

**W4: walk back until you cannot.** In a folder tree, `parent x = some y` says that folder `x` lies in folder `y`,
and `hd` says that the parent has the smaller `depth`. Every folder is a top folder or lies below one:

```lean-goal
⊢ ∃ r, parent r = none ∧ (r = x ∨ Relation.TransGen (fun a b => parent b = some a) r x)
```

R25 on `depth x`, then R24 on `parent x`. If there is no parent, `x` itself is the top folder: the left side of the
`∨` (R27). Otherwise `ih` for the parent `y` gives a top folder `r`, and the step from `y` to `x` goes at the end of
the chain: the right side. The first row is the case without a parent, the others are the case with one:

| Step | State |
|---|---|
| before `exact ⟨x, hx, Or.inl rfl⟩`, which closes it | `hx : parent x = none ⊢ ∃ r, parent r = none ∧ (r = x ∨ Relation.TransGen (fun a b => parent b = some a) r x)` |
| `have hlt := hd x y hx` | `hk : depth x = k, hlt : depth y < depth x ⊢ ∃ r, parent r = none ∧ (r = x ∨ Relation.TransGen (fun a b => parent b = some a) r x)` |
| `rw [hk] at hlt` | `hlt : depth y < k ⊢ ∃ r, parent r = none ∧ (r = x ∨ Relation.TransGen (fun a b => parent b = some a) r x)` |
| `obtain ⟨r, hr, hb⟩ := ih (depth y) hlt y rfl` | `hr : parent r = none, hb : r = y ∨ Relation.TransGen (fun a b => parent b = some a) r y ⊢ ∃ r, parent r = none ∧ (r = x ∨ Relation.TransGen (fun a b => parent b = some a) r x)` |
| `refine ⟨r, hr, Or.inr ?_⟩` | `hb : r = y ∨ Relation.TransGen (fun a b => parent b = some a) r y ⊢ Relation.TransGen (fun a b => parent b = some a) r x` |

---

## Part 6 · `hb_iff_clock_lt`

Statement: `HB X e f ↔ V e < V f`. For `→`, induct on the chain with `step_lt`. For `←`, let `e` be `(p, k)`. From
`V e < V f` you only need slot `p`. `witness` turns the number `V f p` into an event `(p, k')` that is `f` or
happens before it, and `same_process` tells you where `k` lies compared with `k'`.

**R29 · `induction h with | single hm => ?_ | tail _ hm ih => ?_`** changes the **goal list**: one goal per rule
of `Relation.TransGen r a b`. `single` is a chain of one step, from `a` to some `b✝`. `tail` is a chain from `a`
to some `b✝`, followed by one step `hm : r b✝ c✝`; `ih` is the goal for `b✝`. The start `a` never changes. The
`_` skips the shorter chain, which you do not need. It works on `h : HB X e f` directly, without `unfold`.
Placeholders: `{α : Type} (r P : α → α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `h : Relation.TransGen r a b ⊢ P a b` | `hm : r a b✝ ⊢ P a b✝` (case `single`) |
| | `hm : r b✝ c✝, ih : P a b✝ ⊢ P a c✝` (case `tail`) |

**R30 · `have hi : u i ≤ v i := h.le i`** changes the **context**. `h.le` turns `u < v` into `u ≤ v`, and `u ≤ v` on
vectors is a function: applied to a slot `i` it gives the inequality there. Write the type `u i ≤ v i` out: after
`have hi := h.le i` the infoview shows the same `hi`, but `omega` does not recognise its `≤`. Placeholders:
`{ι : Type} (u v : ι → ℕ) (i : ι) (G : Prop)`.

| Before | After |
|---|---|
| `h : u < v ⊢ G` | `hi : u i ≤ v i ⊢ G` |

**R31 · `rcases lt_trichotomy b c with hlt | rfl | hgt`** changes the **goal list**: two numbers are ordered one
way, equal, or ordered the other way. In the middle goal `c` is replaced by `b`. Placeholders:
`(P : ℕ → ℕ → Prop) (b c : ℕ)`.

| Before | After |
|---|---|
| `⊢ P b c` | `hlt : b < c ⊢ P b c`, `⊢ P b b`, `hgt : c < b ⊢ P b c` |

**R32 · `exact absurd h (lt_irrefl _)`** **closes** any goal when `h` says that something is less than itself. It
works on vectors, where `omega` does not. Placeholders: `{α : Type} [Preorder α] (u : α) (G : Prop)`.

| Before | After |
|---|---|
| `h : u < u ⊢ G` | no goals |

---

## Traps

- `rw [Pi.add_apply] at h` right after `have h := hV e` fails with "Did not find an occurrence of the pattern
  `(?f + ?g) ?i`": both sides are still whole vectors. Apply `congrFun` first (R1).
- `Pi.sup_apply` before `Pi.add_apply` fails with "Did not find an occurrence of the pattern `(?f ⊔ ?g) ?i`". The
  outermost operation of the rule is `+`, so evaluate that first.
- After `rw [Pi.lt_def]` alone, `constructor` and `intro i` give a goal that looks right, `V e i ≤ V f i`, but
  `omega` fails on it: it does not recognise the `≤` that comes from vectors. Rewrite with `Pi.le_def` too (R8).
- `omega` reports a counterexample that lists `↑(if f.1 = f.1 then 1 else 0)` as an unknown: evaluate the `if`
  first (R9). If it lists `↑(if e.1 = f.1 then 1 else 0)`, you chose the slot of the earlier event. Only the slot
  of the **later** event is sure to grow.
- `simp only [prevV] at hf` also simplifies the condition `p = (p, m + 1).1` to `True`. After that,
  `rw [if_pos rfl] at hf` fails with "Did not find an occurrence of the pattern `if ?m = ?m then …`" (with numbered
  names). Evaluate the `if` first, then `prevV`.
- Write `| msg _ _ h` with both `_`. `| msg h` leaves the premise without a usable name.
- `exact le_max_right _ _` in case `msg` before `rw [h]` fails with "typeclass instance problem is stuck". The
  sender must be visible in the goal first (R6).
- `cases X.src f with` without `hsrc :` loses the equation. The next line then fails with "Unknown identifier
  `hsrc`", and `Step.msg` has no proof of its premise.
- `simp at h` on `0 < prevV V (q, 0) p` fails with "`simp` made no progress". Write `simp [prevV] at h`. In case
  `none` the same message means that `h` still contains `X.src f`: use `rw [hsrc] at h` first.
- Strong induction without `generalizing f` gives an `ih` with the premise `X.time f = m` for the **old** `f`. Using
  it on `g` fails with "Application type mismatch", where `X.time f = X.time g` is expected.
- `ih (X.time g) hlt` with `hlt : X.time g < X.time f` fails with "Application type mismatch": `X.time g < t` is
  expected. Use `rw [ht] at hlt`.
- `exact ⟨f.2, rfl, rfl⟩` in `witness` fails with "Application type mismatch", where
  `(f.1, f.2) = f ∨ HB X (f.1, f.2) f` is expected: `rfl` does not prove an `∨`. Choose a side first (R27).
- A chain lemma such as `Relation.TransGen.single hs` fails with "Type mismatch" as long as the goal is
  `(p, k) = f ∨ HB X (p, k) f`. Choose the right side first (R27).
- `rw [hg] at h ⊢` with `hg : V g p = V f p` fails with "Did not find an occurrence of the pattern `V g p`": the
  goal and `h` contain the right side of `hg`. Write `rw [← hg] at h ⊢` (R18).
- `h p` with `h : V (p, k) < V f` fails with "Function expected". Only `≤` on vectors is a function, so write
  `h.le p` (R30).
- `have hle := h.le p` without the type shows `hle : V (p, k) p ≤ V f p`, but `omega` ignores it: `0 < V f p` and
  the last case `k' < k` fail with "omega could not prove the goal". Write `have hle : V (p, k) p ≤ V f p := h.le p`
  (R30).
- `obtain ⟨k', hk, hb⟩ := witness X V hV (by omega)` is accepted but is about the wrong event. `p` and `f` are
  implicit, so nothing says which `0 < V f p` is meant, and Lean takes it from `hpos`. You get
  `hk : V (p, k') p = V (p, k) p` and `hb : (p, k') = (p, k) ∨ HB X (p, k') (p, k)`. The error comes only later, at
  `rcases hb with rfl | hb`: "Tactic `subst` failed: invalid equality proof". Prove `have hf : 0 < V f p := by omega`
  first and write `witness X V hV hf`.
- `rcases h with hm | rfl` directly on `h : k < m + 1` fails with "Tactic `subst` failed". Turn `h` into an `∨`
  first (R13).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a vector equation in slot `i` | `have h := congrFun huv i` | R1 |
| evaluate `(u + v) i`, `(u ⊔ v) i`, `Pi.single j x i` | `rw` with `Pi.add_apply`, `Pi.sup_apply`, `Pi.single_apply` | R2–R4 |
| one goal per kind of step | `cases` with one pattern per constructor | R5 |
| `o.elim d u → u a` when `h : o = some a` | `rw [h, Option.elim_some]` | R6 |
| `a ≤ max a b` / `b ≤ max a b` | `exact le_max_left _ _` / `exact le_max_right _ _` | R7 |
| prove or read `u < v` on vectors | `rw [Pi.lt_def, Pi.le_def]` / `have hi : u i ≤ v i := h.le i` | R8, R30 |
| evaluate an `if` | `rw [if_pos h']` / `rw [if_neg h']` | R9 |
| linear arithmetic with `max`, or a contradiction | `omega` | R10 |
| evaluate a function defined by cases | `simp only [f] at h` | R12 |
| `b < m + 1` → two cases | `rcases Nat.lt_succ_iff_lt_or_eq.mp h with hm \| rfl` | R13 |
| build a chain | `.single step`, `chain.tail step`, `chain.trans chain'` | R14 |
| `a < b` and `b < c` give `a < c` | `exact lt_trans h₁ h₂` | R16 |
| which part is the maximum? | `rcases max_choice a b with hm \| hm` | R19 |
| is there a value in `o`? | `cases ho : o with …` | R24 |
| a hypothesis that computes to `0 < 0` | `simp [names] at h` | R22 |
| induction on a measure | `induction hk : size x using Nat.strong_induction_on generalizing x with …` | R25 |
| prove `A ∨ B` | `Or.inl h` (left side), `Or.inr h` (right side); `refine ⟨a, ha, Or.inr ?_⟩` | R27 |
| an equation or something else | `rcases h with rfl \| h` | R28 |
| a fact about every chain | `induction h with \| single hm => ?_ \| tail _ hm ih => ?_` | R29 |
| compare two numbers | `rcases lt_trichotomy b c with hlt \| rfl \| hgt` | R31 |
| `h : u < u` | `exact absurd h (lt_irrefl _)` | R32 |
| see the state | infoview | |
