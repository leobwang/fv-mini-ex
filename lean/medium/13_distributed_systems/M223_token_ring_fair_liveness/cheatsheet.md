# M223 · Fair token ring: every node gets the token infinitely often: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E089 (induction from a base) is a warm-up for R5, but the
principle is repeated here. **New here:** a whole infinite run as a function of time (a *trace*), fairness as a
hypothesis about a trace, "infinitely often" as `∀ t, ∃ t' ≥ t, …`, and the first time something happens
(`Nat.find`).

## How to read an entry

Each entry is one tactic, or one lemma used with `have`, `obtain`, `induction` or `exact`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P : ℕ → Prop` is a property of a time, such as "the door is open at time `n`". `G : Prop` is any goal.
- Placeholders are written as Lean binders. The bracket `[DecidablePred P]` says that Lean can compute whether
  `P n` is true. Comparisons of numbers or of `Fin 3` values, joined by `∧` and `¬`, meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `σ : ℕ → Fin 3` | the trace: `σ t` is the node that holds the token at time `t` |
| `σ t + 1` | the next node on the ring; `+` in `Fin 3` wraps around, so `2 + 1 = 0` |
| `σ (t + 1)` | the holder one time step later. Not the same as `σ t + 1` |
| `∃ t' ≥ t, A` | some time `t'` with `t' ≥ t` and `A`. A proof of it is `⟨t', proof of t' ≥ t, proof of A⟩` |
| `∀ t, ∃ t' ≥ t, A` | `A` is true infinitely often: however late you look, it happens again |
| `a ≠ b`, `¬a = b` | both mean `a = b → False` |
| `u ≥ t` | `t ≤ u`; Lean may print either one |
| `Nat.find h` | the least number with the property that `h : ∃ n, P n` talks about |
| `k✝` | a leftover variable of an induction; ignore it |

---

## Part 1 · `next_node_gets_token`

Statement (a milestone, which you may change): from any time `t` on, there is a time at which the node after the
present holder has the token. Protocol proofs call this a *leads-to* step: "`i` holds the token" leads to
"`i + 1` holds the token".

### The first time something happens

**R1 · `have h := hd t`** changes the **context**: it adds the rule `hd : ∀ t, …` at one time `t`. Lean looks
through a defined name such as `Often` by itself. Placeholders: `(d : ℕ → Bool) (t : ℕ)`, with
`def Often (d : ℕ → Bool) : Prop := ∀ t, ∃ t' ≥ t, d t' = true`.

| Before | After |
|---|---|
| `hd : Often d ⊢ G` | `hd : Often d, h : ∃ t' ≥ t, d t' = true ⊢ G` |

**R2 · `have hs := Nat.find_spec h`** changes the **context**. For `h : ∃ n, P n`, the number `Nat.find h` is the
least `n` with `P n`, and this lemma says that `P` holds there. Placeholders: `(P : ℕ → Prop) [DecidablePred P]`.

| Before | After |
|---|---|
| `h : ∃ n, P n ⊢ G` | `h : ∃ n, P n, hs : P (Nat.find h) ⊢ G` |

**R3 · `have hn := Nat.find_min h hm`** changes the **context**. The lemma is `m < Nat.find h → ¬P m`: at every
smaller number `P` fails. Placeholders: as in R2, and `(m : ℕ)`.

| Before | After |
|---|---|
| `hm : m < Nat.find h ⊢ G` | `hm : m < Nat.find h, hn : ¬P m ⊢ G` |

**R4 · `obtain ⟨u, hu, hmin⟩ : ∃ u, P u ∧ ∀ m < u, ¬P m := …`** changes the **context**: it adds the first time
under the short name `u`, with R2 and R3 as its two facts. The term after `:=` is always the same:

    ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min h hm⟩

| Before | After |
|---|---|
| `h : ∃ n, P n ⊢ G` | `h : ∃ n, P n, u : ℕ, hu : P u, hmin : ∀ m < u, ¬P m ⊢ G` |

In place of `P u` and `P m`, write the property out. For `h : ∃ t' ≥ t, A t'` it is a conjunction. Keep it in
parentheses: `∃ u, (u ≥ t ∧ A u) ∧ ∀ m < u, ¬(m ≥ t ∧ A m)`. The pattern `⟨u, ⟨hu, hA⟩, hmin⟩` splits it (W1).

### A fact about every time from `s` on

**R5 · `induction k, hk using Nat.le_induction with | base => ?_ | succ k hk ih => ?_`** changes the **goal list and the context**: to prove
`P k` for all `k ≥ s`, prove `P s` (`base`), and `P (k + 1)` from `P k` (`succ`). Introduce `k` and `hk : k ≥ s`
first. `?_` leaves a case as a goal for later; you can also write its tactics on indented lines below
`| base =>` and `| succ k hk ih =>`. Placeholders: `(P : ℕ → Prop) (s k : ℕ)`.

| Before | After |
|---|---|
| `hk : k ≥ s ⊢ P k` | `⊢ P s` (case `base`) |
| | `hk : s ≤ k, ih : P k ⊢ P (k + 1)` (case `succ`) |

**R6 · `by_contra hc`** changes the **goal and the context**: assume the goal is false, and derive `False`.
Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hc : ¬G ⊢ False` |

**R7 · `exact hn ⟨ha, hb⟩`** **closes** the goal `False`. `¬(A ∧ B)` is a function from proofs of `A ∧ B` to
`False`, and `⟨ha, hb⟩` is such a proof. For a fact like `hmin` in R4, give the number and the proof that it is
smaller first: `exact hmin m hm ⟨ha, hb⟩`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `hn : ¬(A ∧ B), ha : A, hb : B ⊢ False` | no goals |

**R8 · `omega`** **closes** a linear equation or inequality over `ℕ`, and also an equation in a `Fin n` with a
concrete `n`: it knows that `+` wraps around there. Anything else, such as `x t`, is an unknown. Write
`(by omega)` where a lemma wants a proof of an inequality. Placeholders: `(a b c : ℕ)`; in the second row
`(a b : Fin 2)`.

| Before | After |
|---|---|
| `h₁ : b ≥ a, h₂ : c ≥ b ⊢ c + 1 ≥ a` | no goals |
| `⊢ b = a ∨ b = a + 1` | no goals |

### Times that exist, and cases

**R9 · `refine ⟨a, ?_, ?_⟩`** changes the **goal list**: you give the time `a`, and two goals are left.
`⟨a, by omega, ?_⟩` proves the first one on the spot. Placeholders: `(P : ℕ → Prop) (t a : ℕ)`.

| Before | After |
|---|---|
| `⊢ ∃ t' ≥ t, P t'` | `⊢ a ≥ t`, `⊢ P a` |

**R10 · `rcases h with h | h`** changes the **goal list and the context**: one goal for each side of `A ∨ B`. For
`A ∨ B ∨ C` write `rcases h with h | h | h`. `h` may also be a term, such as a rule at one time:
`rcases hr t with h | h`. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B ⊢ G` | `h : A ⊢ G`, `h : B ⊢ G` |

**R11 · `exact absurd h hn`** **closes** any goal: `h` and `hn` contradict each other. The positive fact comes
first. Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `h : a = b, hn : a ≠ b ⊢ G` | no goals |

### Worked combinations (W1–W2)

**W1: the first time a door is open.** `hd : Often d` says that the door opens again and again. R1 at time 0 and
R4 give the first time `u`. To show that the door was closed at an earlier time `m`, assume it was not (R6) and
contradict `hmin` (R7):

| Before | After |
|---|---|
| `h : ∃ t' ≥ 0, d t' = true ⊢ ∃ u, d u = true ∧ ∀ m < u, d m = false` | `hmin : ∀ m < u, ¬(m ≥ 0 ∧ d m = true), hu : u ≥ 0, hopen : d u = true ⊢ ∃ u, d u = true ∧ ∀ m < u, d m = false` |
| `hm : m < u ⊢ d m = false` | `hc : ¬d m = false ⊢ False` |

**W2: a battery that only drains until time `u`.** `x k` is the charge at time `k`. The rule holds only before
`u`, so the statement carries the bound `k ≤ u`, and `ih` asks for it too. The goal before R5, and the two
goals after it:

```lean-goal
⊢ k ≤ u → x k ≤ x s
⊢ s ≤ u → x s ≤ x s
⊢ k + 1 ≤ u → x (k + 1) ≤ x s
```

In the last goal, start with `intro hle`. Then `hle : k + 1 ≤ u` is in the context, and `ih (by omega)` gives
`x k ≤ x s`.

---

## Part 2 · `every_node_infinitely_often`

Statement: for every node `p` and every time `t`, there is a time `t' ≥ t` at which `p` holds the token. Use Part
1 twice, then R8, R9 and R10.

**R12 · `obtain ⟨a, ha, h1⟩ := h t`** changes the **context**: it adds the time that a statement
`∃ t' ≥ t, P t'` promises, and the two facts about it. Any theorem that ends in `∃ t' ≥ t, …` can stand after
`:=`, with its arguments. Placeholders: `(P : ℕ → Prop) (t : ℕ) (h : ∀ t, ∃ t' ≥ t, P t')`.

| Before | After |
|---|---|
| `h : ∀ (t : ℕ), ∃ t' ≥ t, P t' ⊢ G` | `a : ℕ, ha : a ≥ t, h1 : P a ⊢ G` |

**W3: chaining.** A counter `x` that always goes up by one later also goes up by two later. Use `h` at `t`, then at
the time `a` that it returned (R12 twice), and give the second time (R9):

| Before | After |
|---|---|
| `ha : a ≥ t, h1 : x a = x t + 1, hb : b ≥ a, h2 : x b = x a + 1 ⊢ ∃ t' ≥ t, x t' = x t + 2` | `⊢ b ≥ t`, `⊢ x b = x t + 2` |

`omega` closes the first goal, `rw [h2, h1]` the second.

**W4: which of the known times?** On a ring of two nodes, `q` is the node at time `t` or the one after it (R8), and
each case has its own time (R10, R9):

| Before | After |
|---|---|
| `hq : q = x t ∨ q = x t + 1 ⊢ ∃ t' ≥ t, x t' = q` | `h : q = x t ⊢ ∃ t' ≥ t, x t' = q`, `h : q = x t + 1 ⊢ ∃ t' ≥ t, x t' = q` |

---

## Traps

- Taking *some* move instead of the first one, `obtain ⟨u, hu, hne⟩ := hf t`, is not enough: the token may have
  moved several times before `u`, so nothing links `σ u` to `σ t`. You need `hmin` (R4).
- Without the parentheses in R4, `u ≥ t ∧ B ∧ C` means `u ≥ t ∧ (B ∧ C)`, and the fixed term fails with
  "Application type mismatch: The argument `Nat.find_spec hex` has type `Nat.find hex ≥ t ∧ …` but is expected to
  have type `Nat.find hex ≥ t`".
- Plain `induction k with | zero | succ` works, but it starts at time 0, not at `t`, so it takes more steps. In case
  `zero`, after `intro _`, the goal is `σ 0 = σ t`, and `rfl` fails with "The left-hand side `σ 0` is not
  definitionally equal to the right-hand side `σ t`": you first need `t = 0`, from `hk : 0 ≥ t`. Case `succ` needs an
  extra case `k + 1 = t`, where `ih` does not help. R5 avoids both.
- `hmin k ⟨hk, hc⟩` forgets the proof of `k < u`. The error does not say so: "Invalid `⟨...⟩` notation: The
  expected type `k.succ.le u` has more than one constructor". Write `hmin k (by omega) ⟨hk, hc⟩`.
- In case `succ`, `exact ih` fails with "Type mismatch: `ih` has type `k ≤ u → σ k = σ t`". Give it the bound:
  `ih (by omega)`.
- Rewrite in the order in which the terms appear. With the goal `σ (u + 1) = σ t + 1`, `rw [hconst u …]` first
  fails with "Did not find an occurrence of the pattern `σ u`": `σ (u + 1)` contains no `σ u`. Rewrite with
  `h : σ (u + 1) = σ u + 1` before it.
- `absurd hne h` has the arguments the wrong way round, and fails with "Application type mismatch: The argument
  `h` has type `σ (u + 1) = σ u` but is expected to have type `¬σ (u + 1) ≠ σ u`". The positive fact comes first
  (R11).
- `h : p = σ t` does not prove the goal `σ t = p`: "Application type mismatch". Use `h.symm`, or `rw [h]`.
- The second use of the milestone must start at `a`, not at `t`. Started at `t`, it only gives
  `σ b = σ t + 1` again, and the third node is never reached.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a rule `∀ t, …` at one time | `have h := hd t` | R1 |
| the least `n` with `P n`, from `h : ∃ n, P n` | `Nat.find h`, `Nat.find_spec h`, `Nat.find_min h hm` | R2, R3 |
| the same with a short name | `obtain ⟨u, hu, hmin⟩ : ∃ u, P u ∧ ∀ m < u, ¬P m := …` | R4 |
| a fact about all `k ≥ s` | `induction k, hk using Nat.le_induction with …` | R5 |
| assume the opposite | `by_contra hc` | R6 |
| `False` from `¬(A ∧ B)` | `exact hn ⟨ha, hb⟩` | R7 |
| inequalities between times; the nodes of a small ring | `omega` | R8 |
| prove `∃ t' ≥ t, P t'` | `refine ⟨a, ?_, ?_⟩` | R9 |
| split `A ∨ B` / `A ∨ B ∨ C` | `rcases h with h \| h` / `rcases h with h \| h \| h` | R10 |
| two contradicting facts | `exact absurd h hn` | R11 |
| use a fact `∃ t' ≥ t, …` | `obtain ⟨a, ha, h1⟩ := h t` | R12 |
| "A leads to B", twice | R12 at `t`, then R12 at the time it returned | W3 |
| see the state | infoview | |
