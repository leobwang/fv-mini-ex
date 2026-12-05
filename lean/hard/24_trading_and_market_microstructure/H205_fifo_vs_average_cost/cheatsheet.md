# H205 · FIFO vs average-cost lots: same total PnL, different realized PnL: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md). The `[R60]` at the end
of the problem's header line is the shared-problem tag (the same problem exists in other languages), not
an entry here: the entries are R1–R31.

**Assumed:** Lean basics (easy tier E001–E033: structures, `List`, `induction`), `ring` (E034),
`linarith` (E035), and M348's fold pattern (`List.foldl` over a state, `induction … generalizing`).
**New here:** an `inductive` type of trades and `cases` on it; recursion that consumes a queue and
changes its counter (`k - l.1`); `if` inside a definition (`by_cases`, `if_pos`, `if_neg`); natural
subtraction under a cast (`Nat.cast_sub`); casts `ℕ → ℤ → ℚ` (`push_cast`, `exact_mod_cast`); a division
that may be by zero (`mul_div_cancel₀`); computing a concrete example (`decide`, `norm_num`). The trading
notions (prices in integer ticks, quantities in integer lots):

- **lot** `(q, p)`: `q` units bought together at price `p`. FIFO keeps a list of lots, oldest first.
- **position**: the number of units held, `qtyOf lots` for FIFO and `pos` for average cost. Long only:
  a sell is clipped to the position (`min n pos`), so the position never goes below 0.
- **FIFO** (first in, first out): a sell takes units from the oldest lots first, splitting a lot when it
  needs only part of it (`consume`).
- **average cost**: one number `avg` for the whole position. A buy of `n` at `px` re-averages,
  `avg' = (pos * avg + n * px) / (pos + n)`; a sell leaves `avg` unchanged.
- **cost basis**: what the open position cost, `costOf lots = ∑ q * p` for FIFO and `pos * avg` for
  average cost.
- **realized PnL**: profit booked by sells, `∑ q * (px - p)` over the FIFO pieces sold, or `k * (px - avg)`
  for average cost. It depends on the method: `demo` books 20 under FIFO and 15 under average cost.
- **mark** `m`: the price at which the open position is valued. **Unrealized PnL** is the open position's
  value at the mark minus its cost basis: `∑ q * (m - p)`, or `pos * (m - avg)`.
- **total PnL**: realized + unrealized. It equals `cash + position * m` in both methods, so it does not
  depend on the method.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α σ : Type}` are any types: `α` plays the event type
  (`Trade`), `σ` the state type (`Fifo`, `Avg`).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `List (ℕ × ℤ)` | a list of lots; each lot is a pair (qty, px) |
| `l.1`, `l.2` | the first and second component of the pair `l`: its qty and its price |
| `(consume px k lots).1`, `.2` | the lots left after selling `k`, and the PnL that sale realized |
| `Trade.buy n px` | the trade "buy `n` lots at `px`", as Lean prints it after `cases` |
| `{ lots := [], realized := 0, cash := 0 }` | the record `⟨[], 0, 0⟩`, the empty FIFO book |
| `List.foldl fifoStep s ts` | start at `s` and apply `fifoStep` to each trade of `ts` in order (`runFifo ts` unfolds to this from the empty book) |
| `↑x` | a cast: `ℕ → ℤ`, `ℕ → ℚ` or `ℤ → ℚ` (the infoview does not say which; hover to see) |
| `↑(a - b)` with `a b : ℕ` | the cast of a natural subtraction, which truncates at 0 (`2 - 5 = 0` in `ℕ`) |
| `min n a.pos` | the clipped sell size |
| `∀ k ≤ b, P k` | `∀ k, k ≤ b → P k` |
| `ih : ∀ (s : Fifo), …` | the induction hypothesis, for EVERY start state (R4) |
| `case pos`, `case neg` | the goals with `h : c` and with `h : ¬c` after `by_cases` (R7) |
| `case buy`, `case sell` | the goals for the two kinds of trade after `cases` (R16) |

---

## Part 1 · `sums_append` (milestone 1)

Statement: `qtyOf (ls ++ ls') = qtyOf ls + qtyOf ls' ∧ costOf (ls ++ ls') = costOf ls + costOf ls'`.
A buy appends a lot at the tail of the queue, so both sums must split over `++`.

**R1 · `List.cons_append`** changes the **goal**: the lemma is `(x :: xs) ++ ys = x :: (xs ++ ys)`, which
brings the head out so that a recursive sum can unfold one step. Placeholders:
`{α : Type} (x : α) (xs ys : List α)`.

| Before | After |
|---|---|
| `⊢ P (x :: xs ++ ys)` | `⊢ P (x :: (xs ++ ys))` |

**R2 · `simp only [g]`** with a recursive `g` changes the **goal**: `g (x :: xs)` becomes its cons clause.
The exercise's sums read a lot `l` through `l.1` and `l.2`, so this works when `l` is a variable.
Placeholders: `(p : ℤ × ℤ) (ps : List (ℤ × ℤ))` with `gaps (p :: ps) = p.2 - p.1 + gaps ps`.

| Before | After |
|---|---|
| `⊢ P (gaps (p :: ps))` | `⊢ P (p.2 - p.1 + gaps ps)` |

**R3 · `obtain ⟨ha, hb⟩ := h`** changes the **context**: `h : A ∧ B` is replaced by its two halves. Use it
on an induction hypothesis that is a conjunction. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `ha : A, hb : B ⊢ G` |

---

## Part 2 · `consume_spec` (milestone 2)

Statement: if `k ≤ qtyOf lots`, then `qtyOf (consume px k lots).1 + k = qtyOf lots` (exactly `k` units
leave) and `(consume px k lots).2 + costOf lots = k * px + costOf (consume px k lots).1` (realized PnL is
the sale's proceeds minus the cost that left the queue).

**R4 · `induction l generalizing k with | nil => ?_ | cons x xs ih => ?_`** changes the **goal list and
the context**. `consume px k (l :: ls)` calls `consume px (k - l.1) ls`: a different `k`. So `ih` must hold
for every `k`, and the hypothesis `h : k ≤ …` comes along: Lean puts `h` back into the goal before the
induction and reintroduces it under the same name `h` in each case, so in the cons case `h` is about
`x :: xs` and you can unfold or split it (`obtain ⟨hq, hc⟩ := h`) before using `ih`. The same holds for
`generalizing s` or `generalizing f a` (Parts 3–5). Without `generalizing`, `R4` is plain
`induction l with …` (used in Part 1). Placeholders: `{α : Type} (H P : ℕ → List α → Prop) (l : List α) (k : ℕ)`.

| Before | After |
|---|---|
| `h : H k l ⊢ P k l` | `h : H k [] ⊢ P k []`, `ih : ∀ (k : ℕ), H k xs → P k xs, k : ℕ, h : H k (x :: xs) ⊢ P k (x :: xs)` |

**R5 · `simp only [g] at h`** changes the **context**: it unfolds `g` in the hypothesis `h` only. Use it on
`h : k ≤ qtyOf (l :: ls)`. Placeholders: `(p : ℤ × ℤ) (ps : List (ℤ × ℤ)) (k : ℤ)`.

| Before | After |
|---|---|
| `h : k ≤ gaps (p :: ps) ⊢ G` | `h : k ≤ p.2 - p.1 + gaps ps ⊢ G` |

**R6 · `omega`** **closes** a linear goal over `ℕ` or `ℤ`, using the hypotheses. It knows that `ℕ`'s `-`
truncates at 0, and handles `<`, `≤`, `∧`, `∨`, `¬`. It cannot multiply two variables. Placeholders:
`(a b c : ℕ)`.

| Before | After |
|---|---|
| `h : a ≤ b + c, hb : ¬a < b ⊢ a - b ≤ c ∧ a - b + b = a` | no goal |

**R7 · `by_cases h : c`** changes the **goal list**: two copies of the goal, one with `h : c` and one with
`h : ¬c`. Use it on the `if` condition of `consume` (`k < l.1`) and on the denominator of `avgStep`.
Placeholders: `(c G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : c ⊢ G`, `h : ¬c ⊢ G` |

**R8 · `if_pos h`** changes the **goal**: with `h : c`, `if c then t else e` becomes `t`. Use it inside
`simp only [consume, if_pos hk, …]`. Placeholders: `(k b : ℕ) (t e : ℤ)`.

| Before | After |
|---|---|
| `hk : k < b ⊢ P (if k < b then t else e)` | `⊢ P t` |

**R9 · `if_neg h`** changes the **goal**: with `h : ¬c`, the `if` becomes `e`. Placeholders: as R8.

| Before | After |
|---|---|
| `hk : ¬k < b ⊢ P (if k < b then t else e)` | `⊢ P e` |

**R10 · `push_cast [Nat.cast_sub h]`** changes the **goal**. The lemma is `Nat.cast_sub : b ≤ a → ↑(a - b) = ↑a - ↑b`:
a cast of a natural subtraction splits only when the subtraction does not truncate. `push_cast` alone
leaves `↑(a - b)` as it is, even with `b ≤ a` in the context. The same works on a hypothesis:
`push_cast [Nat.cast_sub h] at hc`. Write the fact inline when it is not in the context:
`Nat.cast_sub (by omega : l.1 ≤ k)`. From `hk : k < l.1`, the term `hk.le : k ≤ l.1` is the fact
for `↑(l.1 - k)`: `push_cast [Nat.cast_sub hk.le]`. Placeholders: `(a b : ℕ) (hb : b ≤ a)`.

| Before | After |
|---|---|
| `hb : b ≤ a ⊢ P ↑(a - b)` | `⊢ P (↑a - ↑b)` |

**R11 · `obtain ⟨h1, h2⟩ := ih a ha`** changes the **context**: `ih` is a function of `k` and of a proof
of its hypothesis. Give it the new argument (`k - l.1`) and that proof (`by omega`), and split the result
at once. Placeholders: `(H A B : ℕ → Prop) (ih : ∀ k, H k → A k ∧ B k) (a : ℕ)`.

| Before | After |
|---|---|
| `ih : ∀ (k : ℕ), H k → A k ∧ B k, ha : H a ⊢ G` | `h1 : A a, h2 : B a ⊢ G` |

**R12 · `linarith`** **closes** a goal that is a sum of hypotheses times constants (over `ℤ`, `ℚ`, `ℝ`).
It first multiplies products out, so `(x - 1) * a` is `x * a - a`; then each product of unknowns
(`x * a`, `↑s.pos * s.avg`) and each application (`f y`, `costOf L`) is one unknown, an *atom*. Atoms
match only if written the same. Placeholders: `(f : ℤ → ℤ) (x y a : ℤ)`.

| Before | After |
|---|---|
| `h1 : f y + x * a = 3 ⊢ (x - 1) * a + f y + a = 3` | no goal |

**W1: scooping units off a list of bins.** `scoop k (b :: bs) = if k < b then (b - k) :: bs else scoop (k - b) bs`
and `size` adds the bins up. The claim `size (scoop k bs) + k = size bs` (for `k ≤ size bs`) is proved by
R4, then in the cons case R5 on `h`, leaving

```lean-goal
⊢ size (scoop k (b :: bs)) + k = size (b :: bs)
```

with `h : k ≤ b + size bs`. Then R7 on `k < b`; each branch unfolds with R8 or R9 (and `size`), and R6
closes it, using `ih` at `k - b` (R11) in the second branch.

---

## Part 3 · `fifo_inv` (milestone 3)

Statement: if `s.cash + costOf s.lots = s.realized`, the same holds after any trade list. A buy pays
`n * px` in cash and adds `n * px` of cost; a sell receives `k * px`, and milestone 2 says the realized PnL
grows by exactly `k * px` minus the cost that left.

**R13 · `simpa [names] using h`** **closes** the goal: it simplifies `h` and the goal with the same lemmas,
then checks that they match. Without names it still uses the default simp lemmas, such as
`List.foldl_nil : [].foldl f s = s`. With names (`simpa [hp, hn] using h`) it also rewrites with them.
Placeholders: `{α σ : Type} (f : σ → α → σ) (Q : σ → Prop) (s : σ)`.

| Before | After |
|---|---|
| `h : Q s ⊢ Q (List.foldl f s [])` | no goal |

**R14 · `List.foldl_cons`** changes the **goal**: one step of the fold. The lemma is
`(x :: xs).foldl f s = xs.foldl f (f s x)`. Placeholders:
`{α σ : Type} (f : σ → α → σ) (s : σ) (x : α) (xs : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f s (x :: xs))` | `⊢ P (List.foldl f (f s x) xs)` |

**R15 · `apply ih`** changes the **goal**: `ih`'s conclusion is matched against the goal, which fixes its
`∀ s`, and `ih`'s hypothesis at that `s` is the new goal. After R14 the goal is the invariant for the run
from `fifoStep s t`; `apply ih` leaves the invariant for the state `fifoStep s t` itself. Placeholders:
`{σ : Type} (I : σ → Prop) (F : σ → σ) (ih : ∀ s, I s → I (F s)) (t : σ)`.

| Before | After |
|---|---|
| `ih : ∀ (s : σ), I s → I (F s) ⊢ I (F t)` | `⊢ I t` |

**R16 · `cases o with | put n => ?_ | grab n => ?_`** changes the **goal list**: one goal per
constructor of the inductive type, with the constructor's arguments named. In the exercise:
`cases t with | buy n px => … | sell n px => …`. Placeholders: `(P : Op → Prop) (o : Op)` with
`inductive Op | put (n : ℕ) | grab (n : ℕ)`.

| Before | After |
|---|---|
| `o : Op ⊢ P o` | `n : ℕ ⊢ P (Op.put n)`, `n : ℕ ⊢ P (Op.grab n)` |

**R17 · `simp only [step]`** on a constructor changes the **goal**: `step j (Op.put n)` becomes the clause
for `put`, a record `⟨…⟩`, and the field reads `.cnt`, `.out` of that record reduce at once. Placeholders:
`(j : Jar) (n : ℕ)` with `step j (.put n) = ⟨j.cnt + n, j.out - n⟩`.

| Before | After |
|---|---|
| `⊢ P (step j (Op.put n)).cnt (step j (Op.put n)).out` | `⊢ P (j.cnt + n) (j.out - ↑n)` |

**R18 · `simp only [(L _ _).2]`** changes the **goal**: it rewrites with the second half of a lemma `L`
whose statement is an `∧` (`.1` is the first half). The `_` are filled in by matching. In the exercise,
`(sums_append _ _).2` rewrites `costOf (s.lots ++ [(n, px)])`. Placeholders:
`(f g : ℕ → ℤ) (L : ∀ a b, f (a + b) = f a + f b ∧ g (a + b) = g a + g b)`.

| Before | After |
|---|---|
| `⊢ P (g (x + y))` | `⊢ P (g x + g y)` |

**R19 · `obtain ⟨-, hb⟩ := e`** changes the **context**: it keeps only the second half of `e : A ∧ B`; the
`-` drops the first. `e` can be a lemma applied to its arguments, such as milestone 2. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `e : A ∧ B ⊢ G` | `hb : B ⊢ G` |

**R20 · `min_le_right a b : min a b ≤ b`** is a term that proves the clip is at most the position. Pass
it as the hypothesis of milestone 2 (`min_le_right _ _`), or inside `Nat.cast_sub`. Placeholders:
`(n p : ℕ) (Q : ℕ → Prop) (L : ∀ k, k ≤ p → Q k)`.

| Before | After |
|---|---|
| `L : ∀ k ≤ p, Q k ⊢ Q (min n p)` | no goal, after `exact L (min n p) (min_le_right n p)` |

**W2: an invariant through a fold of commands.** A jar with `cnt` marbles inside and `out` handed out;
`step j (.put n) = ⟨j.cnt + n, j.out - n⟩`, and `grab n` takes `min n j.cnt`. The claim
`↑cnt + out = c` survives every command list. After R4 (generalizing `j`), R13 for `nil`, and R14, R15 in
the cons case, the goal is

```lean-goal
⊢ ↑(step j o).cnt + (step j o).out = c
```

Then R16, and in each case R17, `push_cast` (R23; for `grab` with R10 and R20) and R12 with `h`.

---

## Part 4 · `avg_inv` (milestone 4)

Statement: if `↑s.cash + ↑s.pos * s.avg = s.realized` (in `ℚ`), the same holds after any trade list.

**R21 · `obtain ⟨ha, hb⟩ : A ∧ B := by omega`** changes the **context**: state a fact, prove it on the
spot, and split it. Use it in the case `s.pos + n = 0` to get `s.pos = 0` and `n = 0`. Placeholders:
`(a b : ℕ)`.

| Before | After |
|---|---|
| `h0 : a + b = 0 ⊢ G` | `ha : a = 0, hb : b = 0 ⊢ G` |

**R22 · `exact_mod_cast h`** **closes** a goal about casts using the same fact without casts. Here it
turns `¬(s.pos + n = 0)` in `ℕ` into `(↑s.pos + ↑n : ℚ) ≠ 0`. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `h : ¬a + b = 0 ⊢ ↑a + ↑b ≠ 0` | no goal |

**R23 · `push_cast`** changes the **goal**: it moves casts inward, `↑(x - ↑y * z)` → `↑x - ↑y * ↑z` and
`↑(min a b)` → `min ↑a ↑b`, and turns a cast of a cast `ℕ → ℤ → ℚ` into one cast `ℕ → ℚ`. It does not
split `↑(a - b)` for `a b : ℕ` (R10). Placeholders: `(x z : ℤ) (y a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (↑(x - ↑y * z) + ↑(min a b))` | `⊢ P (↑x - ↑y * ↑z + min ↑a ↑b)` |

**R24 · `rw [mul_div_cancel₀ _ hb]`** changes the **goal**. The lemma is
`mul_div_cancel₀ (a : α) (h : b ≠ 0) : b * (a / b) = a`, for fields such as `ℚ`. The `≠ 0` fact is why
the buy case splits on `s.pos + n = 0`. Placeholders: `(a b : ℚ) (hb : b ≠ 0)`.

| Before | After |
|---|---|
| `hb : b ≠ 0 ⊢ P (b * (a / b))` | `⊢ P a` |

**W3: a running mean.** `mix a k x := ⟨a.n + k, (a.n * a.m + k * x) / (a.n + k)⟩` merges `k` readings of
value `x`. To show `↑(mix a k x).n * (mix a k x).m = ↑a.n * a.m + ↑k * ↑x`, unfold `mix` (R17); the goal is

```lean-goal
⊢ ↑(a.n + k) * ((↑a.n * a.m + ↑k * ↑x) / (↑a.n + ↑k)) = ↑a.n * a.m + ↑k * ↑x
```

R7 on `a.n + k = 0`. Zero case: R21, then `simp` with the two equations. Other case: R22 for the `≠ 0`
fact, R23 so that the cast `↑(a.n + k)` matches the denominator `↑a.n + ↑k`, then R24 closes it.

---

## Part 5 · `agree_inv` (milestone 5)

Statement: if `qtyOf f.lots = a.pos` and `f.cash = a.cash`, both stay true after any trade list. A buy
adds `n` to both positions and takes `n * px` from both cash fields; a sell is clipped to the same
`min n a.pos` in both books once the two positions are known to be equal.

**R25 · `rw [h] at h' ⊢`** changes **a hypothesis and the goal**: the same rewrite in both. Use it with
`hq : qtyOf f.lots = a.pos` on milestone 2's qty half and on the goal, so that both clip sizes read
`min n a.pos`. Placeholders: `(a b : ℕ) (P Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `h' : P a ⊢ Q a` | `h' : P b ⊢ Q b` |

---

## Part 6 · `fifo_avg_agree`

Statement: `qtyOf (runFifo ts).lots = (runAvg ts).pos ∧ (runFifo ts).cash = (runAvg ts).cash`: theorem (1).

**R26 · `exact L _ _ ⟨rfl, rfl⟩`** **closes** the goal: the `_` are found from the goal, and
`⟨rfl, rfl⟩` proves an `∧` whose two sides hold by unfolding definitions. Here `runFifo ts` IS
`List.foldl fifoStep ⟨[], 0, 0⟩ ts` by definition, and `qtyOf [] = 0` and `0 = 0` hold by `rfl`.
Placeholders: `(Q : ℤ → ℕ → Prop) (L : ∀ x n, x = 0 ∧ n = 0 → Q x n)`, with `twice 0` and
`[].length` both `0` by definition.

| Before | After |
|---|---|
| `⊢ Q (twice 0) [].length` | no goal |

---

## Part 7 · `fifo_mtm`

Statement: `fifoPnl m (runFifo ts) = (runFifo ts).cash + qtyOf (runFifo ts).lots * m`: theorem (2), FIFO's
realized plus unrealized PnL is cash plus the position at the mark.

**R27 · `simp only [hu]`** with a local equation `hu : ∀ l, f l = …` changes the **goal**: every `f l`
is rewritten. A `have hu : ∀ l, … := by intro l; induction l with …` is a lemma that lives inside one
proof. Placeholders: `(f g : List ℕ → ℤ) (hu : ∀ l, f l = g l - 1)`.

| Before | After |
|---|---|
| `hu : ∀ (l : List ℕ), f l = g l - 1 ⊢ P (f l)` | `⊢ P (g l - 1)` |

**R28 · `rw [d]`** with a one-line definition `d` changes the **goal**: `d x` is replaced by its body.
`rw [runFifo]` turns `runFifo ts` into `List.foldl fifoStep { lots := [], realized := 0, cash := 0 } ts`,
the term milestone 3 speaks about. Placeholders: `(n : ℤ)` with `twice n := n + n`.

| Before | After |
|---|---|
| `⊢ P (twice n)` | `⊢ P (n + n)` |

---

## Part 8 · `avg_mtm`

Statement: `avgPnl m (runAvg ts) = ↑(runAvg ts).cash + ↑(runAvg ts).pos * ↑m`: theorem (3), the same for
average cost, in `ℚ`. No new entries: milestone 4 from `⟨0, 0, 0, 0⟩`, R28 on `avgPnl` and `runAvg`, then
R12 (it multiplies `↑pos * (↑m - avg)` out, so the atom `↑pos * avg` matches milestone 4's).

---

## Part 9 · `same_total_different_realized`

Statement: total PnL agrees for every trade list and mark (theorem (4)), and on `demo` FIFO realizes 20
while average cost realizes 15. The FIFO sale takes the lot bought at 10 (`1 * (30 - 10) = 20`); the
average-cost sale uses `avg = 15` (`1 * (30 - 15) = 15`). The difference, 5, is still unrealized: FIFO's
open lot cost 20, average cost's open unit 15.

**R29 · `refine ⟨fun x => ?_, p1, p2⟩`** changes the **goal list**: the parts given as proofs are closed,
and the `∀` part stays open as a goal with `x` in the context. In the exercise, `p1`, `p2` are
`by decide` and `by norm_num [...]`. Placeholders: `(A : ℤ → Prop) (B C : Prop)`.

| Before | After |
|---|---|
| `⊢ (∀ (x : ℤ), A x) ∧ B ∧ C` | `x : ℤ ⊢ A x` |

**R30 · `decide`** **closes** a statement about concrete lists, `ℕ` and `ℤ` by computing both sides.
`(runFifo demo).realized = 20` is such a statement. Placeholders: none.

| Before | After |
|---|---|
| `⊢ List.foldl (fun s x => s + x * 3) 1 [2, -4, 5] = 10` | no goal |

**R31 · `norm_num [d]`** **closes** a concrete computation in `ℚ`; the names `[d]` are unfolded on the way.
`decide` fails on `(runAvg demo).realized = 15`, because division in `ℚ` does not compute inside `decide`.
Write `norm_num [runAvg, avgStep, demo]`. Placeholders: none.

| Before | After |
|---|---|
| `⊢ (1 * 10 + 1 * 20) / (1 + 1) - ↑(twice 3) = 9` | no goal |

---

## Traps

- **The proof starts with `by`.** Each theorem ends in `:=` and the hole `sorry` is on the next line.
  Replace `sorry` with `by` followed by the tactics. Without `by`, Lean reads `induction` as a term:
  "Unknown identifier `induction`".
- **A FAIL with no Lean error in sight: run `./check -v lean H205`.** On a failure `./check lean H205`
  prints only the last 25 lines (the checker's probe output: `#print axioms`, elaborated definitions),
  and Lean's errors come before them. `-v` prints everything. The verdict (`PASS`, `TODO` or `FAIL`) is
  always the FIRST line of the output, so with `-v` look at the top, not the bottom: on a passing file
  the rest is a long dump of the elaborated definitions. Use `-v` only after a FAIL.
- **`push_cast` does not split `↑(a - b)` for natural numbers**, even with `b ≤ a` in the context: the
  goal keeps `↑(l.1 - k)` and `ring` fails. Pass the fact: `push_cast [Nat.cast_sub hk.le]` (R10).
- **Two folds, two steps.** In `agree_inv` the goal has `List.foldl fifoStep f (t :: ts)` and
  `List.foldl avgStep a (t :: ts)`. One `rw [List.foldl_cons]` steps only the first (a `rw` fixes the
  lemma's `f` at the first match), and the second still reads `(t :: ts)`. Write
  `rw [List.foldl_cons, List.foldl_cons]` (R14 twice) so that both read the new states `fifoStep f t`
  and `avgStep a t`. (`apply ih` would still succeed, since `List.foldl` on `t :: ts` unfolds by
  definition; the two `rw`s make the infoview show the states `ih` is applied to.)
- **Induction without `generalizing k`.** `ih` is then about the original `k`, but `consume` recurses
  on `k - l.1`. Generalize (R4).
- **The clip is the hypothesis.** Milestone 2 needs `k ≤ qtyOf lots`. The step sells
  `min n (qtyOf s.lots)`, and `min_le_right _ _` (R20) is exactly that fact.
- **`runFifo ts` in the goal, `List.foldl …` in a fact.** `linarith` sees two different atoms. Unfold
  with `rw [runFifo]` (R28) before `linarith`.
- **Dividing by `s.pos + n`.** `mul_div_cancel₀` needs `(↑s.pos + ↑n : ℚ) ≠ 0`. Split on
  `s.pos + n = 0` first (R7); in the zero case both are `0` and `simpa [hp, hn] using h` closes it. Before
  `rw [mul_div_cancel₀ _ hne]`, run `push_cast` so that the factor `↑(s.pos + n)` reads `↑s.pos + ↑n`
  like the denominator.
- **`decide` on a `ℚ` computation fails** (R31): use `norm_num [runAvg, avgStep, demo]`.
- In `agree_inv`'s buy case, `simp only [fifoStep, avgStep, …]` leaves `a.pos + (n + 0) = a.pos + n ∧ True`,
  where `ring` makes no progress. Plain `simp [fifoStep, avgStep, (sums_append _ _).1, qtyOf, hq, hc]`
  closes it.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| bring the head out of `++` | `List.cons_append` | R1 |
| unfold a sum one step | `simp only [qtyOf, costOf]` | R2 |
| split `A ∧ B` | `obtain ⟨hq, hc⟩ := h` | R3 |
| induction with a changing counter | `induction lots generalizing k with \| nil => … \| cons l ls ih => …` | R4 |
| unfold in a hypothesis | `simp only [qtyOf] at h` | R5 |
| `ℕ` arithmetic with `-` | `omega` | R6 |
| split on the `if` condition | `by_cases hk : k < l.1` | R7 |
| take a branch of the `if` | `simp only [consume, if_pos hk]` / `if_neg hk` | R8, R9 |
| cast of `a - b` in `ℕ` | `push_cast [Nat.cast_sub h]` (also `at hc`; `hk.le : k ≤ l.1` from `hk : k < l.1`) | R10 |
| ih at a new argument | `obtain ⟨hq, hc⟩ := ih (k - l.1) (by omega)` | R11 |
| add up linear facts | `linarith` | R12 |
| `nil` case of a fold invariant | `simpa using h` | R13 |
| one fold step | `rw [List.foldl_cons]` (two folds: `rw [List.foldl_cons, List.foldl_cons]`) | R14 |
| reduce to the invariant at the new state | `apply ih` | R15 |
| split on the trade | `cases t with \| buy n px => … \| sell n px => …` | R16 |
| unfold one step | `simp only [fifoStep]` / `[avgStep]` | R17 |
| one half of an `∧` lemma | `(sums_append _ _).2` | R18 |
| keep one half | `obtain ⟨-, hc⟩ := consume_spec …` | R19 |
| the clip is ≤ the position | `min_le_right _ _` | R20 |
| state and split a fact | `obtain ⟨hp, hn⟩ : s.pos = 0 ∧ n = 0 := by omega` | R21 |
| `ℕ` fact → `ℚ` fact | `exact_mod_cast h0` | R22 |
| move casts inward | `push_cast` | R23 |
| cancel `b * (a / b)` | `rw [mul_div_cancel₀ _ hne]` | R24 |
| rewrite a fact and the goal | rw [hq] at hq' ⊢ | R25 |
| a lemma whose hypothesis holds by definition | `exact L _ _ ⟨rfl, rfl⟩` | R26 |
| rewrite with a local `∀` equation | `simp only [fifoPnl, hu]` | R27 |
| unfold a one-line definition | `rw [runFifo]` | R28 |
| split, closing some parts on the spot | `refine ⟨fun ts m => ?_, by decide, by norm_num [...]⟩` | R29 |
| a concrete `ℤ` computation | `decide` | R30 |
| a concrete `ℚ` computation | `norm_num [runAvg, avgStep, demo]` | R31 |
| start a tactic proof | replace `sorry` with `by` and the tactics | |
| see the state | infoview | |
