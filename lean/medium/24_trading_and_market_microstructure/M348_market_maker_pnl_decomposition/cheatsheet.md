# M348 · Market-maker PnL = spread capture + inventory mark-to-market: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: structures, `List`, `induction`), plus `ring` (E034) and
`linarith` (E035). **New here:** a state machine written as `List.foldl` over a structure; induction that
lets the start state vary; stating a hypothesis's type yourself; `linarith` on facts whose atoms are
function applications. The trading notions (all in integer ticks and lots):

- **mid** `mid`: the price halfway between the best bid and the best ask; the account is marked at it.
  The model takes it on the integer tick grid. A one-tick spread (bid 100, ask 101) has mid 100.5; to
  model that, count prices in half-ticks (bid 200, ask 202, mid 201).
- **fill** (`qty` lots at `px`): `qty > 0` means the market maker (MM) buys, so cash changes by
  `-qty * px` and inventory by `+qty`; `qty < 0` is a sell.
- **wealth** `cash + inv * mid`: cash plus inventory valued at the mid (*mark-to-market*).
- **spread capture** `qty * (mid - px)`: what a fill earns against the mid. A buy below the mid
  (`px < mid`, `qty > 0`) or a sell above it (`px > mid`, `qty < 0`) earns a positive amount.
- **inventory PnL** `inv * (mid' - mid)`: inventory held while the mid moves from `mid` to `mid'`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α σ : Type}` are any types: `α` plays the event type
  (`Step`), `σ` the state type (`St`).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Step`, `St` | the event record (`mid`, `qty`, `px`) and the account record (`cash`, `inv`, `mid`) |
| `s.inv`, `(exec s e).inv` | the field `inv` of the record `s`, of the record `exec s e` |
| `⟨a, b, c⟩` | the anonymous constructor: the record whose fields are `a, b, c` in declaration order |
| `{ cash := a, inv := b, mid := c }` | how Lean prints that same record |
| `e :: es` | the list with first event `e` and the rest `es` |
| `List.foldl exec s es` | start at `s`, apply `exec` to each event of `es` in order (what `run s es` unfolds to) |
| `∀ e ∈ es, e.px = e.mid` | every event of `es` fills at the mid |
| `ih : ∀ (s : St), …` | the induction hypothesis, for EVERY start state (R1) |
| `case nil`, `case cons` | the goals for the empty list and for `e :: es` |

---

## Part 1 · `pnl_decomposition`

Statement: for every start state `s` and event list `es`,
`wealth (run s es) - wealth s = spreadCapture es + inventoryPnl s.inv s.mid es`. In words: the change in
mark-to-market wealth is the spread captured on every fill plus the inventory held during every mid move.

### Induction over a list, with a varying start state

**R1 · `induction l generalizing s with | nil => ?_ | cons x xs ih => ?_`** changes the **goal list and
the context**. `run s (e :: es)` continues as a run of `es` from the NEW state `exec s e`, so the
induction hypothesis must hold for every start state. `generalizing s` gives exactly that.
Placeholders: `{α σ : Type} (P : σ → List α → Prop) (l : List α) (s : σ)`.

| Before | After |
|---|---|
| `l : List α, s : σ ⊢ P s l` | `s : σ ⊢ P s []`, `ih : ∀ (s : σ), P s xs, s : σ ⊢ P s (x :: xs)` |

**R2 · `simp`** **closes** the `nil` case. It uses `List.foldl_nil : [].foldl f s = s` and then
`sub_self : a - a = 0`. In the exercise, also name `run` and the two sums so that `simp` unfolds them
at `[]`: `simp [run, …]`. Placeholders: `{α σ : Type} (f : σ → α → σ) (w : σ → ℤ) (s : σ)`.

| Before | After |
|---|---|
| `⊢ w (List.foldl f s []) - w s = 0` | no goal |

### The one-step identity

**R3 · `simp only [g]`** changes the **goal**: it unfolds `g`, whose body builds a record with `⟨…⟩`, and
reads each field off that record at once (`{ a := x, b := y }.a` is `x`). Use it with `[wealth, exec]` to
turn `wealth (exec s e) - wealth s` into plain integer arithmetic, then `ring`. Placeholders:
`(p : Pair) (d : ℤ)` with `bump p d := ⟨p.a + d, p.b * d⟩`.

| Before | After |
|---|---|
| `⊢ P (bump p d).a (bump p d).b` | `⊢ P (p.a + d) (p.b * d)` |

### Using the induction hypothesis at the new state

**R4 · `have h : T := e`** changes the **context**. Without a type, `have h' := e` stores `e`'s own type,
with field reads like `(bump p d).a` still in it. With a type, Lean checks that `T` equals `e`'s type
after unfolding definitions, and stores `T` as written. Use it on `ih (exec s e)` to get
`s.inv + e.qty` and `e.mid` instead of `(exec s e).inv` and `(exec s e).mid`. (The other route is
to unfold `exec` in `h2` and in the goal together, R6; Traps shows why unfolding in one place fails.)
Placeholders:
`(p : Pair) (d : ℤ) (Q : ℤ → Prop) (hq : ∀ q : Pair, Q q.a)`.

| Before | After `have h' := hq (bump p d)` | After `have h : Q (p.a + d) := hq (bump p d)` |
|---|---|---|
| `hq : ∀ (q : Pair), Q q.a ⊢ Q (p.a + d)` | `h' : Q (bump p d).a ⊢ Q (p.a + d)` | `h : Q (p.a + d) ⊢ Q (p.a + d)` |

**R5 · `List.foldl_cons`** changes the **goal**: one step of the fold. The lemma is
`(x :: xs).foldl f s = xs.foldl f (f s x)`. With `run` unfolded, `run s (e :: es)` becomes
`List.foldl exec (exec s e) es`. Placeholders: `{α σ : Type} (f : σ → α → σ) (s : σ) (x : α) (xs : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f s (x :: xs))` | `⊢ P (List.foldl f (f s x) xs)` |

**R6 · `simp only [names] at h ⊢`** changes **a hypothesis and the goal**: the same unfolding in both, so
they keep speaking the same terms. In the exercise, `run` must be unfolded in `h2` as well as in the goal,
or `linarith` sees `run (exec s e) es` and `List.foldl exec (exec s e) es` as two different things.
Placeholders: `(p : Pair) (d : ℤ) (P Q : ℤ → Prop)`.

| Before | After |
|---|---|
| `h : P (bump p d).a ⊢ Q (bump p d).b` | `h : P (p.a + d) ⊢ Q (p.b * d)` |

**R7 · `linarith`** **closes** a goal that follows from the hypotheses by adding them up with constant
factors (over `ℤ`, `ℚ`, `ℝ`). Anything else, such as `f y`, `wealth (…)` or `x * y`, is one unknown (an
*atom*), and two atoms are the same only if they are written the same. Placeholders:
`(f : ℤ → ℤ) (x y a b : ℤ)`.

| Before | After |
|---|---|
| `h1 : y - x = a, h2 : f y - y = b ⊢ f y - x = a + b` | no goal |

**W1: the whole pattern on a fuel tank.** `fill t a := ⟨t.vol + a, t.cost + a * t.vol⟩`, `fillAll t as :=
as.foldl fill t`, and `tariff v (a :: as) = a * v + tariff (v + a) as`. After R1 the `cons` goal is

```lean-goal
⊢ (fillAll t (a :: as)).cost - t.cost = tariff t.vol (a :: as)
```

The one-step `have h1` (R3, then `ring`) and `have h2 … := ih (fill t a)` with its type written out (R4)
come next. Then `simp only [fillAll, List.foldl_cons, tariff] at h2 ⊢` (R5, R6) leaves the goal

```lean-goal
⊢ (List.foldl fill (fill t a) as).cost - t.cost = a * t.vol + tariff (t.vol + a) as
```

which is `h1 + h2` term by term, so `linarith` (R7) closes it.

---

## Part 2 · `pnl_fills_at_mid`

Statement: if every fill is at the mid (`∀ e ∈ es, e.px = e.mid`), then
`wealth (run s es) - wealth s = inventoryPnl s.inv s.mid es`. Prove `spreadCapture es = 0` first, by
induction, then rewrite with Part 1.

**R8 · `induction l with …` when a hypothesis `h` mentions `l`** changes the **goal list and the context**.
Lean reverts `h` first and re-introduces it in each case: `h` is then about `x :: xs`, and `ih` needs
the hypothesis for `xs` as an argument. Use it as `ih hxs`. Placeholders:
`{α : Type} (p : α → Prop) (G : List α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `h : ∀ y ∈ l, p y ⊢ G l` | `h : ∀ y ∈ [], p y ⊢ G []`, `ih : (∀ y ∈ xs, p y) → G xs, h : ∀ y ∈ x :: xs, p y ⊢ G (x :: xs)` |

**R9 · `rw [List.forall_mem_cons] at h`** changes the **context**. The lemma is
`(∀ y ∈ x :: xs, p y) ↔ p x ∧ ∀ y ∈ xs, p y`: a fact about every element of `x :: xs` is a fact about `x`
and one about the rest. Placeholders: `{α : Type} (p : α → Prop) (x : α) (xs : List α)`.

| Before | After |
|---|---|
| `h : ∀ y ∈ x :: xs, p y ⊢ G` | `h : p x ∧ ∀ x ∈ xs, p x ⊢ G` |

**R10 · `obtain ⟨ha, hb⟩ := h`** changes the **context**: `h : A ∧ B` is replaced by its two halves.
Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `ha : A, hb : B ⊢ G` |

**R11 · `sub_self`, `mul_zero`, `add_zero`, `zero_add`** change the **goal**: they clean up zeros.
`sub_self : a - a = 0`, `mul_zero : a * 0 = 0`, `add_zero : a + 0 = a`, `zero_add : 0 + a = a`. In
`simp only [...]` they apply wherever they fit; in `rw` each rewrites the first match. Placeholders:
`(a b c : ℤ)`.

| Before | After |
|---|---|
| `⊢ P (0 + c * (a - a) + b + 0)` | `⊢ P b` |

**R12 · `rw [L]` with your own theorem** changes the **goal**: a theorem proved earlier in the file (here
`pnl_decomposition`) rewrites like a library lemma, and `rw` fills in its `∀` arguments from the goal.
Placeholders: `{α σ : Type} (F A B : σ → List α → ℤ) (L : ∀ s l, F s l = A s l + B s l)`.

| Before | After |
|---|---|
| `⊢ P (F s l)` | `⊢ P (A s l + B s l)` |

**W2: a sum that vanishes term by term.** `slack (p :: ps) = 3 * (p.1 - p.2) + slack ps`, with
`h : ∀ p ∈ ps, p.1 = p.2`. After R8, R9 and R10 the `cons` case reads

| Before | After |
|---|---|
| `hp : p.1 = p.2, hps : ∀ x ∈ ps, x.1 = x.2 ⊢ slack (p :: ps) = 0` | no goal, after `simp only [slack, hp, sub_self, mul_zero, ih hps, add_zero]` |

`simp only [hp]` turns `p.1` into `p.2`, R11 removes the zeros, and `ih hps : slack ps = 0` (R8)
removes the tail.

---

## Traps

- **The proof starts with `by`.** Each theorem ends in `:=` and the hole `sorry` is on the next line.
  Replace `sorry` with `by` followed by the tactics. Without `by`, Lean reads `induction` as a term:
  "Unknown identifier `induction`".
- **A FAIL with no Lean error in sight.** On a failure `./check lean M348` prints only the last 25
  lines, and Lean's errors come first. Run `./check -v lean M348` to see them.
- **The induction hypothesis is for the wrong start state.** Without `generalizing s`, `ih` is about
  `run s es`, but the `cons` goal continues from `exec s e`. Generalize (R1).
- **`linarith` compares atoms as written.** `ih (exec s e)` mentions `inventoryPnl (exec s e).inv
  (exec s e).mid es`, and the goal `inventoryPnl (s.inv + e.qty) e.mid es`. They are equal by unfolding,
  but `linarith` sees two different numbers and fails. State the type yourself (R4).
- **Unfolding `exec` in one place only.** `simp only [exec] at h2` fixes the `inventoryPnl` arguments but
  also unfolds `wealth (exec s e)` in `h2` into a record literal, which no longer matches `h1` or the
  goal. Unfold the same names in all the facts you combine (R6), or write the type out (R4).
- **`run` in one fact, `List.foldl` in another.** `run` is a definition, not notation: unfold it in `h2`
  and in the goal together (R6).
- `rw [List.forall_mem_cons] at h` renames the bound variable in what it prints (`∀ x ∈ xs, p x`). The
  name of a bound variable does not matter.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction over the events, any start state | `induction es generalizing s with \| nil => … \| cons e es ih => …` | R1 |
| close the `nil` case | `simp [run, defs]` | R2 |
| one-step identity | `have h1 : … := by simp only [wealth, exec]; ring` | R3 |
| `ih` at the new state, fields computed | `have h2 : <type written out> := ih (exec s e)` | R4 |
| one fold step | `List.foldl_cons` | R5 |
| unfold in a hypothesis and the goal | simp only [run, List.foldl_cons, defs] at h2 ⊢ | R6 |
| add up linear facts | `linarith` | R7 |
| induction with a hypothesis about the list | `induction es with …`; then `ih hes` | R8 |
| fact about `e :: es` → fact about `e` and `es` | `rw [List.forall_mem_cons] at h` | R9 |
| split `A ∧ B` | `obtain ⟨he, hes⟩ := h` | R10 |
| clean up zeros | `simp only [sub_self, mul_zero, add_zero, zero_add]` | R11 |
| use your earlier theorem | `rw [pnl_decomposition]` | R12 |
| start a tactic proof | replace `sorry` with `by` and the tactics | |
| see the state | infoview | |
