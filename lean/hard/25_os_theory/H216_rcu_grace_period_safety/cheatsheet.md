# H216 · RCU grace periods: no reader touches freed memory: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M366 is the same protocol with two readers and one update; it is a
good warm-up, but nothing here needs it. **New here:** a system written as a *step relation*; Mathlib's
`Relation.ReflTransGen`, which chains steps into a run; an *inductive invariant* that you find yourself, that is, a
property of single states that holds at the start and is kept by every action; *freshness*, a counter whose next number
was never used before; and induction on the size of a finite set (`Finset.card`) to build a run. In RCU
(read-copy-update), the *grace period* of a retired object lasts until every reader that was inside its critical section
at the moment of publishing has left.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` and `Q` are "the rest of your goal". The step changes only the part inside `P (…)`.
- `{α : Type} (r : α → α → Prop)` is any relation; read `r a b` as "one step takes `a` to `b`". In the exercise `α` is
  `St n` and `r` is `Step`.
- `Shop` is the guide's own state, a shop where customers draw numbered tickets: `next : ℕ` (the number on the next
  ticket), `waiting : Finset ℕ` (tickets of the customers in the shop) and `served : Finset ℕ` (tickets that are done).
  `Act p q` is one action: `take` (a customer draws the ticket `next`) or `serve t` (needs `t ∈ waiting`; the ticket `t`
  moves to `served`).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Step s t` | one action takes the state `s` to the state `t` |
| `Relation.ReflTransGen Step (init n) s` | zero or more actions take `init n` to `s`: `s` is reachable |
| `Rd.idle` | the reader is outside its critical section |
| `Rd.cs none` | the reader is inside, but has not read the shared pointer yet |
| `Rd.cs (some o)` | the reader is inside and holds a reference to object `o` |
| `s.waitset o` | the readers that must leave before `o` may be freed. There is one such set for each object |
| `Function.update f a v` | the function `f`, except that its value at `a` is `v` |
| `fun o => (s.waitset o).erase r` | every waitset, each without the reader `r` |
| `{ s with gp := 1 }` | the state `s`, except that `gp` is `1`. Lean prints all six fields |
| `insert o S`, `S.erase o` | the finite set `S` together with `o`, and `S` without `o` |
| `Finset.univ.filter (fun r => p r)`, printed `{r \| p r}` | the finite set of all `r` with `p r` |
| `S.card` | the number of elements of the finite set `S` |
| `r✝`, `h✝` | names Lean made up. You cannot write them, but `grind` uses them |

---

## Part 1 · `freed_while_reading`

Statement: with two readers, some run leads to a state `s` where `freed` is empty and reader 0 holds the current object,
and one more action leads from `s` to a state `t` where `freed` is `{0}` and reader 0 still holds the current object. So
the safety theorem is not empty: an object can be freed while a reader works. The proof is the run itself, so find it on
paper first.

**R1 · `have h1 : … := h0.tail hbc`** changes the **context**: it adds the run `h0` made longer by the step `hbc`. The
lemma is `Relation.ReflTransGen.tail : ReflTransGen r a b → r b c → ReflTransGen r a c`. Start with
`h0 : Relation.ReflTransGen r a a := .refl`, the run of zero steps. Placeholders:
`{α : Type} (r : α → α → Prop) (a b c : α) (G : Prop) (hbc : r b c)`.

| Before | After |
|---|---|
| `h0 : Relation.ReflTransGen r a b ⊢ G` | `h0 : Relation.ReflTransGen r a b, h1 : Relation.ReflTransGen r a c ⊢ G` |

**R2 · `.serve 0 (by simp)`** **closes** a goal that says "one action takes this state to that one". `.serve` names the
action, `0` is its ticket, and `by simp` proves its condition `h`. An action without a condition is just its name, such as
`.take`. Lean computes the state after the action and compares it with yours.

| Before |
|---|
| `⊢ Act { next := 1, waiting := {0}, served := ∅ } { next := 1, waiting := {0}.erase 0, served := insert 0 ∅ }` |

**R3 · `Function.update_self`** changes the **goal**: a function changed at `a` and read at `a` gives the new value. The
lemma is `Function.update f a v a = v`. `simp` applies it by itself, so `(by simp)` proves a condition with `≠` where
`rfl` cannot. Placeholders: `(f : Fin 3 → Bool) (a : Fin 3) (v : Bool) (P : Bool → Prop)`.

| Before | After `rw [Function.update_self]` |
|---|---|
| `⊢ P (Function.update f a v a)` | `⊢ P v` |

`simp` alone closes this one:

```lean-goal
⊢ Function.update f a true a ≠ false
```

**R4 · `exact ⟨_, h, by simp⟩`** **closes** a goal `∃ x, R x ∧ Q x`. Lean reads the witness `_` off `h : R …`, and `by simp`
proves what is claimed about it. Write one `by simp` per remaining claim. Placeholders: `(R : Shop → Prop)`.

| Before |
|---|
| `h : R { next := 2, waiting := {1}, served := {0} } ⊢ ∃ x, R x ∧ 1 ∈ x.waiting` |

**W1: a run in the shop, then one more action.** `take`, `take`, and then `serve 0` while ticket 1 waits. Each `have`
states the new state in full. After the second one, the state is as below. The last line,
`exact ⟨_, _, h2, rfl, .serve 0 (by simp), by simp, by simp⟩`, has one `_` per state: Lean reads `p` off the run `h2` and `q`
off the action, so you do not write `q` at all.

| State |
|---|
| `h2 : Relation.ReflTransGen Act opening { next := 2, waiting := {1, 0}, served := ∅ } ⊢ ∃ p q, Relation.ReflTransGen Act opening p ∧ p.served = ∅ ∧ Act p q ∧ q.served = {0} ∧ 1 ∈ q.waiting` |

---

## Part 2 · `grace_period_safe`, with the milestones `Inv`, `inv_init` and `inv_step`

Statement: if `Relation.ReflTransGen Step (init n) s`, then `s.rd r = .cs (some o) → o ∉ s.freed` for each reader `r` and
object `o`: no reader ever holds a reference to a freed object. The work is to find `Inv`:

1. Start with the claim and try to prove that every action keeps it.
2. An action fails. Read off the state before it. If no run leads there, find out why, and say that in a new clause.
3. Repeat until every action keeps the whole conjunction. A new clause must itself be kept by every action.

**R5 · `cases hs`** changes the **goal list and the context**: one goal per action that `hs : Act p q` may be. Each goal
gains that action's condition, and `q` is replaced by the state that the action produces. To work on one goal with names
of your own, write `case serve t h => …`. Placeholders: `(p q : Shop) (Q : Shop → Prop)`.

| Goal | State |
|---|---|
| before | `hs : Act p q ⊢ Q q` |
| `take` | `⊢ Q { next := p.next + 1, waiting := insert p.next p.waiting, served := p.served }` |
| `serve` | `t✝ : ℕ, h✝ : t✝ ∈ p.waiting ⊢ Q { next := p.next, waiting := p.waiting.erase t✝, served := insert t✝ p.served }` |

R6, R7 and R8 are what `grind` (R9) does for you. Use them by hand to see why a goal is left.

**R6 · `simp only [Function.update_apply]`** changes the **goal**: a read at `b` of a function changed at `a` becomes an
`if`. Placeholders: `(f : ℕ → Finset ℕ) (a b : ℕ) (S : Finset ℕ) (P : Finset ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f a S b)` | `⊢ P (if b = a then S else f b)` |

**R7 · `simp only [Finset.mem_filter, Finset.mem_univ, true_and]`** changes the **goal**: membership in "all `i` with …"
becomes the condition. The lemma is `a ∈ S.filter p ↔ a ∈ S ∧ p a`; the other two remove `i ∈ Finset.univ`, which is
always true. If the set has a name, `unfold` it first. Placeholders: `(f : Fin 3 → Bool) (i : Fin 3)`.

| Before | After |
|---|---|
| `⊢ i ∈ {j \| f j ≠ false}` | `⊢ f i ≠ false` |

**R8 · `rw [Finset.mem_erase]`, `rw [Finset.mem_insert]`** change the **goal**: membership in a changed set becomes a
statement about the old set. Placeholders: `(S : Finset ℕ) (a b : ℕ)`.

| Lemma | Before | After |
|---|---|---|
| `Finset.mem_erase` | `⊢ b ∈ S.erase a` | `⊢ b ≠ a ∧ b ∈ S` |
| `Finset.mem_insert` | `⊢ b ∈ insert a S` | `⊢ b = a ∨ b ∈ S` |

**R9 · `grind [D]`** **closes** a goal that follows from the hypotheses by unfolding `D`, using `∀` facts, splitting cases
and comparing numbers. It knows `Function.update`, `filter`, `erase` and `insert`, but it unfolds your definitions only if
you name them: `grind [D, E]`. It closes the goal or fails; it never leaves a simpler goal. Placeholders:
`(p : Shop) (t : ℕ)`, and `Small p` is `∀ t ∈ p.waiting, t < p.next`. The example closes this goal by `grind [Small]`:

| Before |
|---|
| `hp : Small p ⊢ Small { next := p.next, waiting := p.waiting.erase t, served := insert t p.served }` |

**R10 · `induction h with | refl => … | tail _ hs ih => …`** changes the **goal list and the context**. A run has zero
steps (`refl`), or it is a shorter run followed by one last step `hs` (`tail`); `ih` says that the property held before
that step. Placeholders: `{α : Type} (r : α → α → Prop) (a c : α) (Q : α → Prop)`. In the second goal the guide names the
two states `b` and `d`; in your proof they are `b✝` and `c✝`.

| Before | After, `refl` | After, `tail` |
|---|---|---|
| `h : Relation.ReflTransGen r a c ⊢ Q c` | `⊢ Q a` | `hs : r b d, ih : Q b ⊢ Q d` |

**W2: an invariant for the shop.** Claim: no ticket is waiting and served at the same time. `take` does not keep this
claim: the next number could be one that was served long ago. No such state is reachable, because `next` only grows. So
`Tidy p` says three things: the claim; every waiting ticket is smaller than `next`; every served ticket is smaller than
`next`. The second part is there for the third: `serve` moves a waiting ticket to `served`.
`cases hs <;> grind [Tidy]` closes:

| State |
|---|
| `hI : Tidy p, hs : Act p q ⊢ Tidy q` |

**W3: from the invariant to the claim.** First `have hI : Tidy p` by R10: `simp [Tidy, opening]` computes the start, and
`tidy_act ih hs` does the step. Then the state is as below, and `grind [Tidy]` closes it:

| State |
|---|
| `hI : Tidy p ⊢ t ∈ p.waiting → t ∉ p.served` |

---

## Part 3 · `retired_can_be_freed`, with the milestone `drain`

Statement: from every reachable state, each retired object `o` can still be freed: some run leads to a state `t` with
`o ∈ t.freed`. Also `t.gp = s.gp`, so the run needs no further update. This rules out a protocol that is safe only because
the writer gets stuck.

**R11 · `obtain ⟨h1, h2, h3⟩ := hI`** changes the **context**: a conjunction becomes its parts, with your names. It also
sees through the name of a definition such as `Inv`. For one part only, write `hI.1`, `hI.2.1`, `hI.2.2`. Placeholders:
`(A B C G : Prop)`.

| Before | After |
|---|---|
| `hI : A ∧ B ∧ C ⊢ G` | `h1 : A, h2 : B, h3 : C ⊢ G` |

**R12 · `induction k generalizing p with | zero => … | succ k ih => …`** changes the **goal list and the context**: one
goal for `0` and one for `k + 1`. `generalizing p` puts `∀ p` into `ih`, so that `ih` can be used at the state after an
action. Placeholders: `(Q : Shop → Prop) (m : Shop → ℕ) (k : ℕ) (p : Shop)`, where `m` is any size.

| Before | After, `zero` | After, `succ` |
|---|---|---|
| `hk : m p = k ⊢ Q p` | `hk : m p = 0 ⊢ Q p` | `ih : ∀ (p : Shop), m p = k → Q p, hk : m p = k + 1 ⊢ Q p` |

**R13 · `have he := Finset.card_eq_zero.mp hk`** changes the **context**: a set with 0 elements is empty. The lemma is
`S.card = 0 ↔ S = ∅`, and `.mp` uses it left to right. Placeholders: `{α : Type} (S : Finset α) (G : Prop)`.

| Before | After |
|---|---|
| `hk : S.card = 0 ⊢ G` | `hk : S.card = 0, he : S = ∅ ⊢ G` |

**R14 · `rw [← Finset.card_pos]`** changes the **goal**: "`S` has an element" becomes a statement about its size. The lemma
is `0 < S.card ↔ S.Nonempty`. `omega`, which proves linear facts about `ℕ`, then finishes. Placeholders:
`{α : Type} (S : Finset α) (j : ℕ)`.

| Before | After |
|---|---|
| `hk : S.card = j + 1 ⊢ S.Nonempty` | `hk : S.card = j + 1 ⊢ 0 < S.card` |

**R15 · `obtain ⟨i, hi⟩ := hn`** changes the **context**: it names an element of a nonempty set. To prove the fact and take
it apart in one step, write `obtain ⟨i, hi⟩ : S.Nonempty := by …`. Placeholders: `{α : Type} (S : Finset α) (G : Prop)`.

| Before | After |
|---|---|
| `hn : S.Nonempty ⊢ G` | `i : α, hi : i ∈ S ⊢ G` |

**R16 · `rw [Finset.card_erase_of_mem ha]`** changes the **goal**: the size of `S` without `a` is one less. The lemma is
`a ∈ s → (s.erase a).card = s.card - 1`. Placeholders: `(S : Finset ℕ) (a : ℕ) (P : ℕ → Prop) (ha : a ∈ S)`.

| Before | After |
|---|---|
| `⊢ P (S.erase a).card` | `⊢ P (S.card - 1)` |

**R17 · `exact .head hab hbc`, `exact .single hab`** **close** a goal that asks for a run. `.head` puts one step in front
of a run (R1 puts it at the end), and `.single` turns one step into a run. Placeholders:
`{α : Type} (r : α → α → Prop) (a b c : α)`.

| Before | Close it with |
|---|---|
| `hab : r a b, hbc : Relation.ReflTransGen r b c ⊢ Relation.ReflTransGen r a c` | `exact .head hab hbc` |
| `hab : r a b ⊢ Relation.ReflTransGen r a b` | `exact .single hab` |

**W4: the clerk can always empty the shop.** One `serve` per ticket, so induct on the number of tickets (R12). For `0` the
shop is empty already (R13). For `k + 1`, take a waiting ticket (R14, R15), serve it, and use `ih` at the new state, whose
size R16 computes. The last line, `exact ⟨q, .head hs hq, he⟩`, puts the `serve` in front of the run `hq` that `ih` gave
(R17). The state after a waiting ticket is taken:

| State |
|---|
| `ih : ∀ (p : Shop), p.waiting.card = k → ∃ q, Relation.ReflTransGen Act p q ∧ q.waiting = ∅, hk : p.waiting.card = k + 1, t : ℕ, ht : t ∈ p.waiting ⊢ ∃ q, Relation.ReflTransGen Act p q ∧ q.waiting = ∅` |

---

## Traps

- In a run, state each new state in full. With a bare `have h1 := h0.tail …`, Lean writes the old state into every field of
  the new one, and after a few actions the infoview is unreadable.
- Write changed functions as `Function.update`, one per action, also in `waitset`. `Function.update (fun _ => ∅) 0 ∅` is the
  same function as `fun _ => ∅`, but Lean does not see that by computing. The step fails with "Application type mismatch:
  The argument `Step.publish` has type `Step ?m { gp := St.fresh ?m, …` but is expected to have type …".
- `rfl` does not prove `s.rd 0 ≠ .idle`, because `≠` is not an equation. Use `(by simp)`.
- When `grind` fails, read the first lines: they describe an action and a state before it in which your `Inv` holds. If
  that state cannot be reached, `Inv` needs a clause that excludes it. If the lines still contain the name of a definition
  that matters, such as `inCS s`, you forgot to put that name in the brackets.
- `grind` can also fail when `Inv` is right. `Disjoint A B` is the usual case: `grind` does not unfold it, and the failure
  then shows a line such as `¬Disjoint (insert o s.freed) …`. Write "kept apart" with `∀`, `∉`, `≠` and `<` instead, or
  give the lemma that unfolds it: `grind [Inv, inCS, Finset.disjoint_left]`, where `Finset.disjoint_left` says
  `Disjoint s t ↔ ∀ ⦃a⦄, a ∈ s → a ∉ t`. Use the same list in the theorem.
- `Inv` can pass `inv_step` and still be too weak for `drain`. A clause that you add later must again pass `inv_step`.
- Without `generalizing s`, `ih` speaks about the old state only, and using it at another one fails with "Function
  expected at `ih …` but this term has type …".
- `obtain ⟨q, hq, he⟩ := ih _ hc` can fail with "Application type mismatch", because Lean cannot guess the state `_` from a
  fact about its size. Give the state (as in W4), or first give a fact that contains the whole state.
- The last theorem says that `o` *can* be freed, not that it will be. A reader that never leaves blocks the writer for
  ever. Nor does safety say that a reader sees the newest object: it may use a retired one for a long time.
- A reader that enters after `publish` is not in the waitset of the old object, and need not be: it can only read the new
  one.
- Freshness matters. If `publish` could reuse the number of a freed object, a reader could then read a number that is in
  `freed`, and the safety theorem would be false. If `unlock` did not remove the reader from the waitsets, safety would
  still hold, but `retired_can_be_freed` would be false.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| make a run one step longer | `have h1 : Relation.ReflTransGen r a { … } := h0.tail (…)` | R1 |
| name an action and prove its condition | `.serve 0 (by simp)`, or without a condition `.take` | R2 |
| a condition with `≠` | `(by simp)` | R3 |
| `∃ t, run ∧ facts` | `exact ⟨_, h, by simp, by simp⟩`, with one `_` per state | R4 |
| which action was it? | `cases hs` | R5 |
| read a changed function | `simp only [Function.update_apply]` | R6 |
| membership in a `filter` | `simp only [Finset.mem_filter, Finset.mem_univ, true_and]` | R7 |
| membership after `erase`, `insert` | `rw [Finset.mem_erase]`, `rw [Finset.mem_insert]` | R8 |
| finish every action | `<;> grind [D]` | R9 |
| a fact about every reachable state | `induction h with \| refl => … \| tail _ hs ih => …` | R10 |
| the parts of the invariant | `obtain ⟨h1, h2, h3⟩ := hI`, or `hI.2.1` | R11 |
| induct on a size, for every state | `induction k generalizing s with \| zero => … \| succ k ih => …` | R12 |
| size 0 → empty | `Finset.card_eq_zero.mp hk` | R13 |
| size `k + 1` → an element | `obtain ⟨i, hi⟩ : S.Nonempty := by rw [← Finset.card_pos]; omega` | R14, R15 |
| size after `erase` | `rw [Finset.card_erase_of_mem ha]` | R16 |
| a step in front of a run, or a run of one step | `.head hs hrun`, `.single hs` | R17 |
