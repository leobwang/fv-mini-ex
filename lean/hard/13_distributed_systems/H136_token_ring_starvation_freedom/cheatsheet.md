# H136 · Token-ring mutual exclusion is starvation-free: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `structure`, `inductive` and `induction`. M223 (a
fair token ring of three nodes) is a good warm-up: it has traces and "at some later time" too, but only the
token as its state. The entries it shares with this problem are repeated here. **New here:** weak fairness of an
action, the *leads-to* rule that turns fairness into progress, and a ring of any size `n`.

**The protocol.** A node may be in its critical section only while it has the token. One step of `Next` is one
atomic action. The *guard* is what must be true before it.

| Action | Guard | What changes | Fair? |
|---|---|---|---|
| `Request p` | none | the request of `p` is set | no: nobody has to ask |
| `Enter` | the holder has asked, nobody is in the CS | the holder is in the CS | yes |
| `ExitPass` | the holder is in the CS | the holder leaves, its request is cleared, and the next node gets the token | yes |
| `Skip` | the holder has not asked, nobody is in the CS | the next node gets the token | yes |

**The model.** Passing the token is one atomic step, so there is no channel in the state and no lost token.
There is no crash action, and fairness excludes the crash of a holder: a holder that stops forever would leave its
action enabled forever. A run may start in any state.

## How to read an entry

Each entry is one tactic, or one lemma used with `have`, `obtain`, `rw` or `exact`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P : ℕ → Prop` is a property of a time or a number. In R8, R10, R15 and R17, `P (…)` is "the rest of your
  goal". `G : Prop` is a goal that the entry leaves alone.
- Entries that need actions use the guide's toy, a kitchen. `Kitchen` has `hot : Bool` (is the water hot?) and
  `cup : Fin 4 → Bool` (which cups are full?). An `Act` is `heat` (guard: the water is cold), `pour q` (guard: it
  is hot; fills cup `q`) or `drink q` (no guard; empties cup `q`). `Can A k` says that action `A` is possible in
  the kitchen `k`, and `Keen A x` that on the day `x : ℕ → Kitchen` the action is not put off forever.
- From toy to exercise: `Heat`, `Pour`, `Drink` are actions like `Enter`, `ExitPass`, `Skip`, `Request`. `Act` is
  like `Next`, `Can` like `Enabled`, `Keen` like `WeakFair`. `cup` is one flag per index, like `req`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `σ t`, `σ (t + 1)` | the state at time `t`, and one time step later |
| `(σ t).holder` | the node that has the token at time `t` |
| `(σ t).req p` | has `p` asked for the CS, and not left it since? Still true while `p` is in its CS |
| `(σ t).holder + 1` | the next node on the ring; `+` in `Fin n` wraps around |
| `∃ t' ≥ t, A` | `A` is true at some time from `t` on |
| `∀ k ≥ t, A` | `A` is true at every time from `t` on |
| `¬∃ t' ≥ t, A` | there is no time from `t` on at which `A` is true |
| `Next s s'` | one action leads from the state `s` to the state `s'` |
| `Enabled A s` | some `s'` with `A s s'`: action `A` can happen in `s` |
| `{ holder := s.holder, inCS := true, req := s.req }` | the state `s` with `inCS` set to true. Lean prints every field |
| `Function.update f k v` | the function `f` with its value at `k` replaced by `v` |
| `↑k` | the number `k : ℕ` as an element of `Fin n`: `k` counted around the ring |
| `↑↑(p - a)` | a `Fin n` element turned into a number in `ℕ` (`.val`) and back into `Fin n` |
| `k✝` | a leftover variable of an induction; ignore it |

---

## Part 1 · `holds_until`

Statement (milestone 1): `hstay` says that a step from a `P` state leads to a `P` state or a `Q` state. If `P` is
true at time `t`, and `Q` is false at every time from `t` on, then `P` is true at every time from `t` on.

### A fact about every time from `s` on

**R1 · `induction k, hk using Nat.le_induction with | base => ?_ | succ k hk ih => ?_`** changes the **goal list
and the context**: to prove `P k` for all `k ≥ s`, prove `P s` (`base`), and `P (k + 1)` from `P k` (`succ`).
Introduce `k` and `hk : k ≥ s` first. `?_` leaves a case as a goal for later; you can also write its tactics on
indented lines below `| base =>` and `| succ k hk ih =>`. Placeholders: `(P : ℕ → Prop) (s k : ℕ)`.

| Before | After |
|---|---|
| `hk : k ≥ s ⊢ P k` | `⊢ P s` (case `base`) |
| | `hk : s ≤ k, ih : P k ⊢ P (k + 1)` (case `succ`) |

**R2 · `rcases hr _ hp with h | h`** changes the **goal list and the context**: one goal for each side of the `∨`
that the rule `hr` gives. Write `_` for an argument that Lean can find from a later one: here `m`, from
`hp : P m`. Placeholders: `(P Q R : ℕ → Prop) (m : ℕ)`.

| Before | After |
|---|---|
| `hr : ∀ (m : ℕ), P m → Q m ∨ R m, hp : P m ⊢ G` | `h : Q m ⊢ G`, `h : R m ⊢ G` |

**R3 · `exact absurd h hn`** **closes** any goal: `h` and `hn` contradict each other. The positive fact comes
first. Placeholders: `(A G : Prop)`.

| Before | After |
|---|---|
| `h : A, hn : ¬A ⊢ G` | no goals |

**R4 · `omega`** **closes** a linear equation or inequality over `ℕ`. Write `(by omega)` where a fact about all
`m ≥ t` wants the proof of an inequality: `exact hn (k + 1) (by omega)` in the second row. Placeholders:
`(a b c t k : ℕ)`.

| Before | After |
|---|---|
| `h₁ : b ≥ a, h₂ : c ≥ b ⊢ c + 1 ≥ a` | no goals |
| `hk : k ≥ t, hn : ∀ m ≥ t, ¬P m ⊢ ¬P (k + 1)` | no goals |

**W1: a lamp that is never switched off stays on.** In each time step the lamp keeps its state, or somebody
presses `off`. After R1:

```lean-goal
⊢ lamp s = true
⊢ lamp (k + 1) = true
```

In the second goal, split on what happened at time `k` (R2). If the lamp kept its state, rewrite and use `ih`. If
somebody pressed `off`, contradict `hn` (R3).

---

## Part 2 · `leads_to`

Statement (milestone 2): let `A` be a weakly fair action that is enabled in every `P` state and leads from `P` to
`Q`, and let every step from a `P` state lead to `P` or `Q`. Then from a `P` state, the run reaches a `Q` state.
Lamport's logic TLA (the temporal logic of actions) calls this rule WF1.

**R5 · `by_contra hc`** changes the **goal and the context**: assume the goal is false, and derive `False`.
Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hc : ¬G ⊢ False` |

**R6 · `have hn : ∀ k ≥ t, ¬P k := fun k hk h => hc ⟨k, hk, h⟩`** changes the **context**: "there is no time"
becomes "at every time, not". The proof is a function: from a time `k` with `P k` it builds the time that `hc`
excludes. Placeholders: `(P : ℕ → Prop) (t : ℕ)`.

| Before | After |
|---|---|
| `hc : ¬∃ t' ≥ t, P t' ⊢ G` | `hn : ∀ k ≥ t, ¬P k ⊢ G` |

**R7 · `obtain ⟨u, hu, h⟩ := hf t (fun k hk => hcan k hk)`** changes the **context**: it adds a time `u` at which the
fair action happens. The function is the proof of the premise "possible at every time from `t` on". Lean looks
through a defined name such as `Keen` by itself. Placeholders:
`(A : Kitchen → Kitchen → Prop) (x : ℕ → Kitchen) (t : ℕ)`.

| Before | After |
|---|---|
| `hf : Keen A x, hcan : ∀ k ≥ t, Can A (x k) ⊢ G` | `u : ℕ, hu : u ≥ t, h : A (x u) (x (u + 1)) ⊢ G` |

**W2: if heating is not put off forever, the water is hot at some time.** Suppose not (R5, R6). Then heating is
possible at every time (R12), so it happens at some time `u` (R7), and at time `u + 1` the water is hot:

| Before | After |
|---|---|
| `⊢ ∃ u ≥ t, (x u).hot = true` | `hn : ∀ k ≥ t, ¬(x k).hot = true, hcan : ∀ k ≥ t, Can Heat (x k) ⊢ False` |
| `h : Heat (x u) (x (u + 1)) ⊢ False` | `h2 : (x (u + 1)).hot = true ⊢ False` |

`exact hn (u + 1) (by omega) h2` finishes. In W2 "cold" is just "not hot". In the exercise, `P` is more than "not
`Q`", and that is why you need milestone 1.

---

## Part 3 · `token_moves`

Statement (milestone 3): from any time `t` on, there is a time at which the node after the present holder has the
token. Cut the run into phases, use milestone 2 once for each, and chain the results.

**R8 · `generalize hi : e = i`** changes the **goal and the context**: every copy of the term `e` in the goal
becomes a new name `i`, and `hi` remembers what it was. Placeholders: `(f : ℕ → ℕ) (t : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (f t + 1)` | `hi : f t = i ⊢ P (i + 1)` |

**R9 · `apply rule (fun s => …) (fun s => …)`** changes the **goal list**: one goal for each premise of the rule
that is still open. You choose the rule's two properties and write them as functions; Lean puts them into the
premises. Placeholders: `(x : ℕ → ℕ)`, and a rule that starts `∀ (P Q : ℕ → Prop), …`. Here the call is
`apply rule (fun s => s = 3) (fun s => s = 4)`.

| Before | After |
|---|---|
| `⊢ ∀ (a : ℕ), x a = 3 → ∃ b ≥ a, x b = 4` | `⊢ ∀ (s : ℕ), s = 3 → s + 1 = 3 ∨ s + 1 = 4`, `⊢ ∀ (s : ℕ), s = 3 → s < 9` |

If your goal is about one time (`∃ b ≥ a, …` with a fixed `a`), one more goal is left: that the first property is
true at time `a`.

**R10 · `rcases h with ⟨_, h1, rfl⟩ | ⟨q, _, h1, rfl⟩ | ⟨q, _, rfl⟩`** changes the **goal list and the context**:
one goal for each action. There is one pattern per constructor of `Act`, in the order of its definition. A pattern
lists the constructor's arguments (for `pour`: the cup `q`, then the new state `_`), then the parts of the action:
the guard `h1`, and the equation for the new state. `rfl` uses that equation at once: `k'` disappears, and the new
state stands in its place. Placeholders: `(k k' : Kitchen) (P : Kitchen → Prop)`.

| Before | After |
|---|---|
| `h : Act k k' ⊢ P k'` | `h1 : k.hot = false ⊢ P { hot := true, cup := k.cup }` |
| | `h1 : k.hot = true ⊢ P { hot := k.hot, cup := Function.update k.cup q true }` |
| | `⊢ P { hot := k.hot, cup := Function.update k.cup q false }` |

**R11 · `grind`** **closes** a goal about the fields of a new state. It computes the fields, `Function.update`
included, splits the cases, and uses the hypotheses. It does not look into your own definitions: name them, as in
`grind [Heat]` in the second row. Placeholders: `(k k' : Kitchen) (q r : Fin 4)`.

| Before | After |
|---|---|
| `h : k.cup r = true ⊢ { hot := k.hot, cup := Function.update k.cup q true }.cup r = true` | no goals |
| `h : Heat k k' ⊢ k'.hot = true` | no goals |

**R12 · `exact ⟨_, h, rfl⟩`** **closes** "this action is possible". The proof is a new state `_`, the guard `h`, and
the equation for the new state, which `rfl` proves. Lean reads the new state off that equation. For an action
with two guards, write `⟨_, h1, h2, rfl⟩`. If a guard follows only after some rewriting, write `by grind` for it.
Placeholders: `(k : Kitchen) (q : Fin 4)`.

| Before | After |
|---|---|
| `h : k.hot = true ⊢ Can (Pour q) k` | no goals |

**W3: what one step can do to "the water is cold and cup `q` is full".** Heating ends this phase, and so does
drinking from cup `q`. So the result must name both. R10 gives three goals, and R11 closes each of them:

| Before | After |
|---|---|
| `hP : k.hot = false ∧ k.cup q = true, h : Act k k' ⊢ k'.hot = false ∧ k'.cup q = true ∨ k'.hot = true ∨ k'.cup q = false` | no goals |

`grind [Act, Heat, Pour, Drink]` does R10 and R11 in one go.

**Which action breaks a phase?** If `rcases … <;> grind` fails, the error is headed `case grind.1` or similar, which
does not name the action. Write `rcases … <;> try grind` instead: the goals that `grind` closes disappear, and Lean
reports the others as "unsolved goals", each headed by its action. In W3 without `k'.cup q = false` in the result,
one goal is left, `case drink`.

**R13 · `cases hb : b with | true => ?_ | false => ?_`** changes the **goal list and the context**: one goal for each
value of a `Bool`, with the value recorded in `hb`. As in R1, tactics can stand in place of `?_`. Placeholders:
`(b : Bool)`.

| Before | After |
|---|---|
| `⊢ G` | `hb : b = true ⊢ G`, `hb : b = false ⊢ G` |

**R14 · `obtain ⟨a, ha, h | h⟩ := hx t`** changes the **goal list and the context**: it adds the time `a` that a
statement `∃ t' ≥ t, …` promises. The `|` in the pattern splits an `∨` at once; without an `∨`, write
`⟨a, ha, h⟩`. The other way round, `exact ⟨b, by omega, h⟩` **closes** a goal `∃ t' ≥ t, P t'` (second row).
Placeholders: `(P Q : ℕ → Prop) (t a b : ℕ)`.

| Before | After |
|---|---|
| `hx : ∀ (t : ℕ), ∃ t' ≥ t, P t' ∨ Q t' ⊢ G` | `ha : a ≥ t, h : P a ⊢ G`, `ha : a ≥ t, h : Q a ⊢ G` |
| `ha : a ≥ t, hb : b ≥ a, h : P b ⊢ ∃ t' ≥ t, P t'` | no goals |

---

## Part 4 · `token_reaches`

Statement (milestone 4): from any time `t` on, every node `p` gets the token. The file opens `Fin.NatCast`, so that
`(k : Fin n)` makes sense for a number `k : ℕ`.

**R15 · `push_cast`** changes the **goal**: the cast of a sum becomes a sum of casts. Placeholders:
`{n : ℕ} [NeZero n] (i : Fin n) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (i + ↑(k + 1))` | `⊢ P (i + (↑k + 1))` |

**R16 · `abel`** **closes** an equation that only rearranges `+` and `-`. `Fin n` with `n ≠ 0` is a commutative
group, so it works there. It treats a cast such as `↑(k + 1)` as one unknown: do R15 first. Placeholders:
`{n : ℕ} [NeZero n] (a b : Fin n)`.

| Before | After |
|---|---|
| `⊢ a + b + 1 = a + (b + 1)` | no goals |
| `⊢ a + (b - a) = b` | no goals |

**R17 · `rw [Fin.cast_val_eq_self]`** changes the **goal**: an element of `Fin n` that goes to `ℕ` and back is the
same element. Placeholders: `{n : ℕ} [NeZero n] (a : Fin n)`.

| Before | After |
|---|---|
| `⊢ P ↑↑a` | `⊢ P a` |

**W4: a dial that always goes one back later goes `k` back later.** Plain induction on `k`. In case `succ`, use `ih`,
then the rule at the time that `ih` gave (R14 twice). Then give the second time, rewrite with both facts, and
finish with R15 and R16.

| Before | After |
|---|---|
| `⊢ ∃ t' ≥ t, x t' = x t - ↑k` | `⊢ ∃ t' ≥ t, x t' = x t - ↑0` (case `zero`) |
| | `ih : ∃ t' ≥ t, x t' = x t - ↑k ⊢ ∃ t' ≥ t, x t' = x t - ↑(k + 1)` (case `succ`) |

---

## Part 5 · `starvation_free`

Statement: if node `p` has asked at time `t`, then at some time `t' ≥ t` it has the token and is in its critical
section. No new entries: R5 and R6 start it, R9–R12 do the work with milestones 1 and 2, R14 takes the time from
milestone 4, and R4 adds up the times.

---

## Traps

- `hstay ih h` without the two `_` fails with "Application type mismatch: The argument `ih` has type `P (σ k)` of
  sort `Prop` but is expected to have type `St n`". The two states come first: `hstay _ _ ih h` (R2).
- Plain `induction k with | zero | succ` in milestone 1 starts at time 0, not at `t`: `h0` "has type `P (σ t)` but
  is expected to have type `P (σ 0)`". Use R1.
- `obtain ⟨u, hu, h⟩ := hA t` forgets the premise of the fairness rule. Lean says that
  `(∀ t' ≥ t, Enabled A (σ t')) → ∃ t' ≥ t, A (σ t') (σ (t' + 1))` "is not an inductive datatype" (R7).
- `apply leads_to hσ hX` without the two properties fails with "could not unify the conclusion". Lean does not
  guess them (R9).
- `rcases` patterns without the new state, such as `⟨q, rfl⟩` for `request`, fail with "Tactic `subst` failed:
  invalid equality proof, it is not of the form (x = t) or (t = x)", followed by `St n`. Write `⟨q, _, rfl⟩` (R10).
- The same message, followed by `Request q (σ k) (σ (k + 1))`, means that you split a step of the run itself.
  `rfl` can only replace a variable, and `σ (k + 1)` is not one. State the fact for any two states `s`, `s'`
  first; the milestones do.
- The idle phase with only "`i + 1` has the token" as its result is not provable. With `<;> try grind`
  after R10, the goal `case request` is left. Plain `grind` shows `q = i` in some form there, for
  example `h_1 : i = q`: the holder has just asked for itself. Add that possibility to the result.
- "`p` has asked" alone as the `P` of milestone 1 is not provable either. `<;> try grind` leaves
  `case exitPass`, and plain `grind` shows `h : Function.update s.req s.holder false p = false` and
  `h_1 : p = s.holder`: the request of a served `p` is cleared. In that case `p` was in its CS already in the old state `s`, and `Q` speaks only about the new one. So
  put it into `P`.
- `⟨_, hP.2.2, hP.2.1, rfl⟩` for Enter fails: `hP.right.right` "has type `s.req i = true` but is expected to have type
  `s.req s.holder = true`". `by grind` uses `s.holder = i` for you (R12).
- When you chain two facts, the second time is after the first, not after `t`. `⟨b, hb, h1⟩` fails: `hb` "has type
  `b ≥ a` but is expected to have type `b ≥ t`". Write `by omega` (R14).
- In milestone 4, `omega` does not solve the ring equations: with an unknown `n` it cannot compute `% n`. `abel`
  before `push_cast` stops at `(σ t).holder + (↑k + 1) = (σ t).holder + ↑(k + 1)`. Use R15, then R16.
- `rfl` does not prove `(σ t).holder = (σ t).holder + ↑0`. Use `by simp`.
- When `grind` fails, it prints a long report. Read only the hypotheses above `⊢ False`; they describe one case that
  it could not exclude. The name on top (`case grind.1`) is `grind`'s own, not an action's: use `try grind` for that
  (Part 3).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about all `k ≥ s` | `induction k, hk using Nat.le_induction with …` | R1 |
| split what a rule gives | `rcases hr _ hp with h \| h` | R2 |
| two contradicting facts | `exact absurd h hn` | R3 |
| inequalities between times | `omega`, `(by omega)` | R4 |
| assume the opposite | `by_contra hc` | R5 |
| "there is no time" → "at every time, not" | `fun k hk h => hc ⟨k, hk, h⟩` | R6 |
| the time at which a fair action happens | `obtain ⟨u, hu, h⟩ := hf t (fun k hk => …)` | R7 |
| a short name for a term | `generalize hi : e = i` | R8 |
| use a rule about properties | `apply rule (fun s => …) (fun s => …)` | R9 |
| one goal per action | `rcases h with ⟨_, h1, rfl⟩ \| …` | R10 |
| a goal about a new state | `grind`, `grind [Heat]` | R11 |
| which action breaks a phase | `rcases h with … <;> try grind` | R10, R11 |
| an action is possible | `exact ⟨_, h, rfl⟩` | R12 |
| split on a `Bool` | `cases hb : b with …` | R13 |
| use / prove `∃ t' ≥ t, …` | `obtain ⟨a, ha, h⟩ := hx t` / `exact ⟨b, by omega, h⟩` | R14 |
| `↑(k + 1)` → `↑k + 1` | `push_cast` | R15 |
| rearrange `+`, `-` in `Fin n` | `abel` | R16 |
| `↑↑a` → `a` | `rw [Fin.cast_val_eq_self]` | R17 |
| see the state | infoview | |
