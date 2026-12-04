# M352 · No look-ahead: non-anticipating strategies and backtest PnL: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: functions, `∀`/`∃`, `intro`, `exact`, `rw`), `omega`,
and sums `∑ t ∈ Finset.range n, f t` over `0, …, n - 1`. The sign convention and the mark are those of
M348. **New here:** paths and strategies as functions; the dependent type `Fin (t + 1) → E` of
prefixes; a dependent `if` with a `default` value; comparing two function applications (`congr`,
`funext`); comparing two sums term by term (`Finset.sum_congr`); a counterexample built with
`Function.update`. The trading notions (prices in integer ticks, positions in integer lots):

- **path** `ω : ℕ → E`: the market data, one event `ω t` (tick, quote, bar) per step `t`. A backtest
  replays a strategy on a recorded path.
- **strategy** `σ : (ℕ → E) → ℕ → A`: the action `σ ω t` at step `t`. It gets the whole path, so
  nothing in the type stops it from reading the future.
- **look-ahead** (*non-anticipation* when absent): `σ ω t` reads some `ω s` with `s > t`. The audit
  property `NonAnticipating σ` says two paths that agree up to step `t` give the same action at `t`.
- **prefix** `fun i : Fin (t + 1) => ω i`: the path up to step `t`, as a function on the indices
  `0, …, t`. A strategy written as `f t (prefix)` cannot look ahead *by its type*.
- **position** `σ ω t : ℤ` lots (`> 0` long). Held from `t` to `t + 1`, it earns
  `σ ω t * (price (ω (t + 1)) - price (ω t))`: position times the next price move.
- **backtest PnL** `pnl price σ ω T`: those earnings added up over `t < T`. Trading is at the mark:
  no spread, fees or impact.
- **peek** `ω (t + 1) - ω t`: the position equal to the next move. Its PnL is a sum of squares, never
  negative: the classic too-good backtest. Part 3 shows it fails the audit.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α β : Type}` are any types: `α` plays the event type
  (`E`), `β` the action type (`A`). Paths are `u v : ℕ → α`, and `g : (ℕ → α) → ℕ → β` plays a
  strategy. `[Inhabited α]` asks that `α` has a chosen element `default` (R4).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ω : ℕ → E` | a path: the event at each step |
| `σ ω t` | the strategy's action at step `t` on the path `ω` |
| `Fin (t + 1)` | the indices `0, …, t`: a number `↑i` with a proof of `↑i < t + 1` |
| `(t : ℕ) → (Fin (t + 1) → E) → A` | a function whose second argument's type depends on the first: at step `t` it takes a prefix of length `t + 1` |
| `↑i` | the number behind `i : Fin (t + 1)` |
| `⟨s, ⋯⟩` | the index `s : Fin (t + 1)`; `⋯` hides the proof of `s < t + 1` |
| `fun i => ω ↑i` | the prefix of `ω`: the path read at the indices `0, …, t` |
| `(fun t p => …) t (…)` | a function applied to arguments, not yet computed (R2) |
| `if hs : s ≤ t then … else default` | a dependent `if`: the `then` branch may use `hs` (R4) |
| `∑ x ∈ Finset.range T, …` | the sum over `x = 0, …, T - 1` |
| `Function.update f a v` | `f` with the value at `a` replaced by `v` (R18, R19) |
| `¬P` | `P → False` (R16) |
| `case mp`, `case mpr` | the `→` and `←` directions of an `↔` (R1) |

---

## Part 1 · `nonAnticipating_iff`

Statement: for any event type `E` with a chosen element and any strategy `σ`, `NonAnticipating σ`
holds iff there is `f : (t : ℕ) → (Fin (t + 1) → E) → A` with `σ ω t = f t (fun i => ω i)` for every
path and step. In words: the audit property equals "the strategy only ever receives the prefix".

### An `↔` with an `∃` on one side

**R1 · `constructor` on `A ↔ B`** changes the **goal list**: one goal per direction, `A → B` (case
`mp`) and `B → A` (case `mpr`). Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R2 · `refine ⟨fun t x => …, ?_⟩`** changes the **goal**: it supplies the witness of an `∃` and leaves
its property to prove. The witness appears applied to arguments, `(fun t x => …) t x`, not yet computed.
`apply`, `rw` and `exact` compute it when they need to (*beta reduction*). Placeholders:
`{α β : Type} (g : ℕ → α → β) (P : β → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ f, ∀ (t : ℕ) (x : α), P (f t x)` | `⊢ ∀ (t : ℕ) (x : α), P ((fun t x => g (t + 1) x) t x)` |

### Extending a prefix to a whole path

**R3 · `⟨s, proof⟩ : Fin (t + 1)`** builds an index: a number and a proof that it is below `t + 1`.
`refine ⟨s, ?_⟩` shows the bound as a **goal**; inside a term you write `⟨s, by omega⟩`, and `omega`
uses `hs : s ≤ t` from the context. Placeholders: `(t s : ℕ) (hs : s ≤ t)`.

| Before | After |
|---|---|
| `hs : s ≤ t ⊢ Fin (t + 1)` | `hs : s ≤ t ⊢ s < t + 1` |

**R4 · `if hs : c then a hs else b` and `default`** build a value by cases. The `then` branch can use
the proof `hs : c` (here, to build `⟨s, by omega⟩`). `default : α` is the chosen element that
`[Inhabited α]` provides (`ℕ`, `ℤ`, `Bool` have one). The path below follows `p` up to step `t` and is
`default` after. Placeholders: `{α : Type} [Inhabited α] (t : ℕ) (p : Fin (t + 1) → α)`.

| Before | After `intro s` | After `exact if hs : s ≤ t then p ⟨s, by omega⟩ else default` |
|---|---|---|
| `p : Fin (t + 1) → α ⊢ ℕ → α` | `s : ℕ ⊢ α` | no goal |

**R5 · `apply h`** changes the **goal**: Lean matches the goal with the conclusion of `h` and leaves
`h`'s hypothesis to prove. It computes `(fun k w => g w k) t v` to `g v t` while matching. It also looks
inside a definition whose body is a `∀ … → …`, so `apply h` works with `h : NonAnticipating σ`.
Placeholders: `{α β : Type} (g : (ℕ → α) → ℕ → β) (u v : ℕ → α) (t : ℕ)`.

| Before | After |
|---|---|
| `h : ∀ (u v : ℕ → α) (t : ℕ), (∀ s ≤ t, u s = v s) → g u t = g v t ⊢ g u t = (fun k w => g w k) t v` | `⊢ ∀ s ≤ t, u s = v s` |

**R6 · `rw [dif_pos hs]`** changes the **goal**: the dependent `if` takes its `then` branch. The lemma is
`dif_pos : c → (if hc : c then a hc else b) = a _`; `dif_neg` gives the `else` branch. When the two sides
are then equal by computation (`(fun i => ω ↑i) ⟨s, ⋯⟩` is `ω s`), `rw` closes the goal itself.
Placeholders: `{α : Type} [Inhabited α] (t s : ℕ) (p : Fin (t + 1) → α) (hs : s ≤ t)`.

| Before | After |
|---|---|
| `⊢ P (if hs : s ≤ t then p ⟨s, ⋯⟩ else default)` | `⊢ P (p ⟨s, ⋯⟩)` |

### Comparing two applications of the same function

**R7 · `rintro ⟨f, hf⟩ x y hxy`** changes the **context**: it unpacks an `∃` in front of the goal into its
witness `f` and property `hf`, then introduces the remaining variables and hypotheses. It looks inside
definitions, so in the exercise it also introduces the binders of `NonAnticipating σ`. Placeholders:
`(g : ℕ → ℤ)`.

| Before | After |
|---|---|
| `⊢ (∃ f, ∀ (x : ℕ), g x = f x) → ∀ (x y : ℕ), x = y → g x = g y` | `hf : ∀ (x : ℕ), g x = f x, hxy : x = y ⊢ g x = g y` |

**R8 · `congr 1`** changes the **goal**: `f t a = f t b` becomes `a = b`, the arguments that differ.
Equal arguments (`t = t`) close by themselves. It works for the dependent `f` here. Placeholders:
`{α β : Type} (f : (t : ℕ) → (Fin (t + 1) → α) → β) (a b : Fin (t + 1) → α)`.

| Before | After |
|---|---|
| `⊢ f t a = f t b` | `⊢ a = b` |

If a hypothesis is exactly the remaining goal, `congr` uses it and closes the goal at once.

**R9 · `funext i`** changes the **goal and the context**: two functions are equal if their values are
equal at an arbitrary `i`. Placeholders: `{α : Type} (a b : Fin (t + 1) → α)`.

| Before | After |
|---|---|
| `⊢ a = b` | `i : Fin (t + 1) ⊢ a i = b i` |

**R10 · `exact h i (by omega)`** **closes** `u ↑i = v ↑i` with `h : ∀ s ≤ t, u s = v s` at `s := ↑i`.
The side condition `↑i ≤ t` follows from the bound inside `i : Fin (t + 1)`, which `omega` finds by
itself (it is also `i.isLt : ↑i < t + 1`). Placeholders: `{α : Type} (u v : ℕ → α) (i : Fin (t + 1))`.

| Before | After |
|---|---|
| `h : ∀ s ≤ t, u s = v s, i : Fin (t + 1) ⊢ u ↑i = v ↑i` | no goal |

**W1: the whole `↔` on a simpler property.** A strategy that reads only the current event, as a
property and as `f t (u t)`. After R1 the two directions are

```lean-goal
⊢ (∀ (u v : ℕ → α) (t : ℕ), u t = v t → g u t = g v t) → ∃ f, ∀ (u : ℕ → α) (t : ℕ), g u t = f t (u t)
⊢ (∃ f, ∀ (u : ℕ → α) (t : ℕ), g u t = f t (u t)) → ∀ (u v : ℕ → α) (t : ℕ), u t = v t → g u t = g v t
```

(→): `intro h`, the witness `fun t a => g (fun _ => a) t` (R2: extend the current event to a constant
path), `intro u t`, `apply h` (R5), and `rfl` closes `u t = (fun _ => u t) t`. (←): `rintro ⟨f, hf⟩ u v
t hag` (R7) and `rw [hf u t, hf v t, hag]`. The exercise needs the prefix instead of one event, so the
extension is the dependent `if` of R4 and the last step is R8, R9, R10 instead of `rw [hag]`.

**W2: a path built from a prefix, read back on the prefix.** `pad p s := if hs : s ≤ 2 then p ⟨s, by
omega⟩ else 0` for `p : Fin 3 → ℤ`. `funext i` (R9) and `unfold pad` (R11) give

| Before | After |
|---|---|
| `p : Fin 3 → ℤ ⊢ (fun i => pad p ↑i) = p` | `i : Fin 3 ⊢ (if hs : ↑i ≤ 2 then p ⟨↑i, ⋯⟩ else 0) = p i` |

and `rw [dif_pos (by omega)]` (R6; omega proves `↑i ≤ 2` from `i : Fin 3`) closes it.

---

## Part 2 · `pnl_eq_of_agree`

Statement: if `σ` is non-anticipating and two paths agree up to step `T` (`∀ s ≤ T, ω s = ω' s`), then
`pnl price σ ω T = pnl price σ ω' T`. In words: a backtest that stops at `T` cannot be changed by data
after `T`. Each term `t < T` uses `σ ω t`, `ω t` and `ω (t + 1)`, all at steps `≤ T`.

### Two sums with the same index set

**R11 · `unfold d`** changes the **goal**: the defined name `d` is replaced by its body. Placeholders:
`(x : ℤ)` with `dbl x := 2 * x`.

| Before | After |
|---|---|
| `⊢ P (dbl x)` | `⊢ P (2 * x)` |

**R12 · `refine Finset.sum_congr rfl ?_`** changes the **goal**: two sums over the same index set are equal
if their terms are. The lemma is `Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f =
s₂.sum g`; `rfl` proves `s₁ = s₂`. Placeholders: `(f g : ℕ → ℤ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ ∑ x ∈ Finset.range n, f x = ∑ x ∈ Finset.range n, g x` | `⊢ ∀ x ∈ Finset.range n, f x = g x` |

**R13 · `rw [Finset.mem_range] at ht`** changes the **context**. The lemma is
`Finset.mem_range : m ∈ Finset.range n ↔ m < n`. Placeholders: `(t n : ℕ)`.

| Before | After |
|---|---|
| `ht : t ∈ Finset.range n ⊢ G` | `ht : t < n ⊢ G` |

**R14 · `fun s hs => h s (by omega)`** proves `∀ s ≤ t, u s = v s` from `h : ∀ s ≤ n, u s = v s` and
`ht : t < n`. A proof of `∀ s ≤ t, Q s` is a function of `s` and `hs : s ≤ t`; this one calls `h`, with
`s ≤ n` by omega. Pass it straight to the hypothesis that wants it (`hσ ω ω' t (fun s hs => …)`), or
`have` it. Placeholders: `{α : Type} (u v : ℕ → α) (t n : ℕ)`.

| Before | After `have h' : ∀ s ≤ t, u s = v s := fun s hs => h s (by omega)` |
|---|---|
| `ht : t < n, h : ∀ s ≤ n, u s = v s ⊢ G` | `h' : ∀ s ≤ t, u s = v s ⊢ G` |

**R15 · `rw [h t (by omega)]`** changes the **goal**: `h t (by omega) : u t = v t`, so every `u t`
becomes `v t`. `rw` rewrites that exact term only: `u (t + 1)` is a different term and needs its own
rewrite. An instance of `hσ`, `σ ω t = σ ω' t`, rewrites the same way. Placeholders:
`{α : Type} (u v : ℕ → α) (t n : ℕ) (P : α → α → Prop)`.

| Before | After |
|---|---|
| `ht : t < n, h : ∀ s ≤ n, u s = v s ⊢ P (u t) (u (t + 1))` | `⊢ P (v t) (u (t + 1))` |

**W3: two paths with the same history have the same tally.** `tally a n := ∑ t ∈ Finset.range n,
(a (t + 1) - a t) ^ 2`, with `h : ∀ s ≤ n, a s = b s`. After `unfold tally` (R11) and R12 the goal is

```lean-goal
⊢ ∀ x ∈ Finset.range n, (a (x + 1) - a x) ^ 2 = (b (x + 1) - b x) ^ 2
```

`intro t ht` and R13 give `ht : t < n`, and `rw [h t (by omega), h (t + 1) (by omega)]` (R15) makes the
two sides identical, which closes the goal.

---

## Part 3 · `peek_not_nonAnticipating`

Statement: `peek ω t = ω (t + 1) - ω t` (with `E = ℤ`, the price itself) is not non-anticipating. A
counterexample: two paths equal at step 0 whose next moves differ.

### A counterexample

**R16 · `intro h` on `¬ P`** changes the **context and the goal**: `¬ P` means `P → False`, so `intro h`
adds `h : P` and leaves `False`. Placeholders: `(P : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬P` | `h : P ⊢ False` |

**R17 · `have h0 := h a b (proof)`** changes the **context**: `h0` is `h`'s conclusion at the arguments
you chose. An argument may be a function written on the spot (`fun _ => 7`), and a hypothesis of `h`
may be proved inline with `(by …)`. Placeholders: `(h : ∀ u : ℕ → ℤ, u 0 = u 1 → u 2 = u 3)`.

| Before | After |
|---|---|
| `h : ∀ (u : ℕ → ℤ), u 0 = u 1 → u 2 = u 3 ⊢ True` | `h0 : 7 = 7 ⊢ True` |

**R18 · `Function.update_of_ne`** changes the **goal**: away from the updated point, the update is the
old function. The lemma is `Function.update_of_ne : a ≠ a' → Function.update f a' v a = f a`. Write
`rw [Function.update_of_ne (by omega)]`; omega proves `a ≠ a'` (here `s ≠ 2` from `hs : s ≤ 0`).
Placeholders: `(s : ℕ) (hs : s ≤ 0)`.

| Before | After |
|---|---|
| `hs : s ≤ 0 ⊢ P (Function.update (fun x => 0) 2 5 s)` | `⊢ P 0` |

**R19 · `Function.update_self`** changes the **goal**: at the updated point the value is the new one.
The lemma is `Function.update_self : Function.update f a v a = v`; `simp` uses it by itself.

| Before | After |
|---|---|
| `⊢ P (Function.update (fun x => 0) 2 5 2)` | `⊢ P 5` |

**R20 · `simp at h0`** **closes** the goal when it turns `h0` into `False`: here it evaluates the update
(R19) and `0 = 5` is false in `ℤ`. In the exercise, `simp [peek] at h0` also unfolds `peek` and
evaluates `0 + 1` and both updates.

| Before | After |
|---|---|
| `h0 : 0 = Function.update (fun x => 0) 2 5 2 ⊢ False` | no goal |

**W4: step 0 does not determine step 2.** The goal `¬∀ (u v : ℕ → ℤ), u 0 = v 0 → u 2 = v 2`. After
`intro h` (R16) and `have h0 := h (fun _ => 0) (Function.update (fun _ => 0) 2 5) (by rw
[Function.update_of_ne (by omega)])` (R17, R18) the state is

| Before | After |
|---|---|
| `⊢ ¬∀ (u v : ℕ → ℤ), u 0 = v 0 → u 2 = v 2` | `h0 : 0 = Function.update (fun x => 0) 2 5 2 ⊢ False` |

and `simp at h0` (R20) closes it.

---

## Traps

- **The proof starts with `by`.** Each theorem ends in `:=` and the hole `sorry` is on the next line.
  Replace `sorry` with `by` followed by the tactics. Without `by`, Lean reads the first tactic as a
  term: "Unknown identifier `constructor`" (Part 1), `unfold` (Part 2), `intro` (Part 3).
- **A FAIL with no Lean error in sight.** On a failure `./check lean M352` prints only the last 25
  lines, which are the checker's own probes (`#print axioms`, elaborated definitions); Lean's errors
  come before them. Run `./check -v lean M352` to see them.
- **No element to pad with.** Past step `t` the extended path needs some value of `E`. That is why the
  statement has `[Inhabited E]`; write `default` (R4). Without it there is nothing to write.
- **`p s` does not typecheck.** `p : Fin (t + 1) → E` takes an index, not a number. Write
  `p ⟨s, by omega⟩` inside `if hs : s ≤ t then … else …`, so that `omega` has `hs` (R3, R4). A plain
  `if s ≤ t then` gives `omega` nothing to use.
- **`rw [hf ω t]` and then nothing matches.** After both `hf` rewrites the goal is
  `(f t fun i => ω ↑i) = f t fun i => ω' ↑i`. Do not try to rewrite inside `f`: compare the arguments
  with `congr 1` and `funext i` (R8, R9).
- **`hσ ω ω' t h` does not typecheck.** `h` gives agreement up to `T`, but `hσ` asks for agreement up
  to `t`. Build the restricted fact `fun s hs => h s (by omega)` (R14), using `ht : t < T` (R13).
- **One rewrite per point.** `rw [h t _]` changes `ω t` but not `ω (t + 1)` (R15): rewrite both, and
  and `σ ω t` with `hσ`, in any order.
- **Witnesses that do not differ.** For Part 3 the two paths must agree at step 0 (the only step
  `≤ 0`) and have different next moves, so they must differ at step 1. `Function.update (fun _ => 0) 1
  1` is the zero path with a 1 at step 1.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| split an `↔` | `constructor` | R1 |
| give the witness of an `∃` | `refine ⟨fun t p => …, ?_⟩` | R2 |
| an index from a number | `⟨s, by omega⟩ : Fin (t + 1)` | R3 |
| extend a prefix to a path | `fun s => if hs : s ≤ t then p ⟨s, by omega⟩ else default` | R4 |
| the goal is an instance of `h` | `apply h` | R5 |
| take the `then` branch | `rw [dif_pos hs]` | R6 |
| unpack an `∃` and introduce | `rintro ⟨f, hf⟩ ω ω' t hagree` | R7 |
| same function, compare arguments | `congr 1` | R8 |
| equal functions, pointwise | `funext i` | R9 |
| use `∀ s ≤ t` at `↑i` | `exact hagree i (by omega)` | R10 |
| unfold a definition | `unfold pnl` | R11 |
| compare two sums term by term | `refine Finset.sum_congr rfl ?_` | R12 |
| `t ∈ Finset.range T` → `t < T` | `rw [Finset.mem_range] at ht` | R13 |
| agreement up to `t` from up to `T` | `fun s hs => h s (by omega)` | R14 |
| rewrite one point of a path | `rw [h t (by omega), h (t + 1) (by omega)]` | R15 |
| prove `¬ P` | `intro h`, then reach `False` | R16 |
| use `h` at chosen paths | `have h0 := h (fun _ => 0) (Function.update (fun _ => 0) 1 1) 0 (by …)` | R17 |
| update away from its point | `rw [Function.update_of_ne (by omega)]` | R18 |
| update at its point | `Function.update_self` (a `simp` lemma) | R19 |
| a false hypothesis closes the goal | `simp [peek] at h0` | R20 |
| start a tactic proof | replace `sorry` with `by` and the tactics | |
| see the errors behind a FAIL | `./check -v lean M352` | |
