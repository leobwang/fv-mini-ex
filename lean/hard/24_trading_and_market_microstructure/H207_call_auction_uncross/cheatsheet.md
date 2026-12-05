# H207 · Call-auction uncross: maximal volume and a feasible allocation: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: structures, `List`, `induction`, `cases`), plus `omega`.
M349 shows list induction with a varying amount and `split_ifs`; M350 (if you did it) has the same
demand and supply curves, defined there with `List.sum` instead of `total` (so its `List.sum`
lemmas do not carry over). **New here:** an invariant proved by induction on a number for a frozen
argmax scan; `omega` with casts `↑k : ℤ` and `Int.toNat`; `List.filter` with a `decide` test
(`List.filter_eq_nil_iff`, `List.mem_filter`, `decide_eq_true_eq`); a greedy allocation with `min`;
optional milestones that the main theorems use. The trading notions (prices in integer ticks, sizes
in whole lots):

- **limit order** `Order`: a limit price `limit` and a size `qty`. A **bid** (buy order) with limit
  `L` buys at any price `≤ L`; an **ask** (sell order) with limit `L` sells at any price `≥ L`.
- **call auction**: orders are collected, then ALL trades happen at one price (the opening or
  closing cross of an exchange). Choosing that price is **uncrossing** the book.
- **demand** `demand bids p`: lots of bids willing to buy at `p` (those with `p ≤ limit`). It falls
  as `p` rises. **supply** `supply asks p`: lots of asks willing to sell at `p` (`limit ≤ p`). It
  rises with `p`.
- **executable volume** `exec bids asks p = min (demand bids p) (supply asks p)`: at the single
  price `p`, the short side trades in full and the long side only partly.
- **uncrossing price** `p* = uncross bids asks lo hi`: the tick in `[lo, hi]` with the largest
  `exec`; on a tie, the lowest such tick (a frozen tie-break; real exchanges then minimise the
  imbalance, which is not modelled).
- **eligible** orders at `p*`: bids with `p* ≤ limit`, asks with `limit ≤ p*`.
- **allocation**: which eligible orders trade, and how much. `allocate V os` is greedy in list order
  (time priority): each order gets `min qty (what is left of V)`. A fill is a pair `(order, lots)`.
- **feasible**: each side's fills add up to `V = exec p*`, no fill exceeds its order's size, and
  every filled order is eligible, i.e. willing to trade at `p*`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type: in the exercise `α` is `Order`
  or `Order × ℕ`. `f : ℤ → ℕ` plays `exec bids asks`, and `k : ℕ` the scan length.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `lo + ↑(k + 1)` | the tick `lo + (k + 1)`: `↑` casts the natural number `k + 1` into `ℤ` |
| `(hi - lo).toNat` | `Int.toNat`: `hi - lo` as a natural number, `0` if it is negative |
| `List.filter (fun o => decide (p ≤ o.limit)) bids` | the bids with `p ≤ limit`, in their original order |
| `decide (a ≤ b) = true` | the `Bool` test of the filter, passed: it means `a ≤ b` (R15) |
| `if exec bids asks (scan bids asks lo k) < exec bids asks (lo + ↑(k + 1)) then … else …` | one step of the scan (R3) |
| `scan bids asks lo (hi - lo).toNat` | `p*`, after `unfold uncross` (R11) |
| `min o.qty V` | the fill of order `o` when `V` lots are left |
| `V - min o.qty V` | ℕ subtraction: what is left for the rest of the list (never negative here) |
| `(o, n).1`, `x.2` | the first and second part of a pair: the order and its fill |
| `∀ x ∈ l, P x`, `∀ V ≤ total os, P V` | every element of `l`; every `V` with `V ≤ total os` |
| `case zero`, `case succ` | the goals for `k = 0` and for `k + 1` (R1) |
| `case pos`, `case neg` | the goals for the `if` condition true, false (R4, R12) |
| `case inl`, `case inr` | the left and right case of an `∨` (R6) |
| `ih : ∀ (V : ℕ), …` | the induction hypothesis, for EVERY amount (R18) |

---

## Part 1 · `scan_inv` (milestone 1)

Statement: for every `k`, the tick `t = scan bids asks lo k` satisfies `lo ≤ t ≤ lo + k`, has
`exec p ≤ exec t` for every tick `p ∈ [lo, lo + k]`, and has `exec p < exec t` for every tick
`p ∈ [lo, t)`. In words: after looking at `k + 1` ticks, the scan holds the lowest best tick so far.
Every claim about `p*` comes from this invariant at `k = (hi - lo).toNat`.

### Induction and splitting

**R1 · `induction k with | zero => ?_ | succ k ih => ?_`** changes the **goal list and the context**:
a goal for `0`, and a goal for `k + 1` with the induction hypothesis `ih` for `k`. `scan … (k + 1)`
is defined from `scan … k`, so the invariant at `k` is exactly what the step needs; `k` is the only
thing that changes, so no `generalizing`. Placeholders: `(P : ℕ → Prop) (k : ℕ)`.

| Before | After |
|---|---|
| `k : ℕ ⊢ P k` | `⊢ P 0`, `ih : P k ⊢ P (k + 1)` |

**R2 · `obtain ⟨h1, h2, h3, h4⟩ := ih`** changes the **context**: a four-part `∧` becomes four
hypotheses. `∧` nests to the right, so one pattern splits all of it. Placeholders: `(A B C D : Prop)`.

| Before | After |
|---|---|
| `ih : A ∧ B ∧ C ∧ D ⊢ G` | `h1 : A, h2 : B, h3 : C, h4 : D ⊢ G` |

**R3 · `simp only [f]`** changes the **goal**: it unfolds the equation of the recursive `f` that
matches, here the `k + 1` one. The inner call on `k` stays folded. In the exercise `simp only [scan]`
turns `scan bids asks lo (k + 1)` into the `if`. `simp only [allocate, filled]` unfolds those one step
on `o :: os`. When the argument the recursion is on is a constructor (`[]`, `0`), `simp [f]`
computes that call completely, even if the other arguments are variables (`V`), and usually closes
the goal (the `nil` case of milestone 4). Placeholders: `(f : ℕ → ℕ) (k : ℕ)` with the guide's `dip`.

| Before | After |
|---|---|
| `⊢ P (dip f (k + 1))` | `⊢ P (if f (k + 1) ≤ dip f k then f (k + 1) else dip f k)` |

**R4 · `split_ifs with h`** changes the **goal list and the context**: one goal per branch, with `h`
the condition or its negation. In the exercise the first goal is "the new tick is strictly better",
the second "it is not". Placeholders: `{α : Type} (c : Prop) [Decidable c] (a b : α)`.

| Before | After |
|---|---|
| `⊢ P (if c then a else b)` | `h : c ⊢ P a`, `h : ¬c ⊢ P b` |

**R5 · `refine ⟨by omega, ?_, hc, ?_⟩`** changes the **goal list**: it closes some conjuncts on the
spot (with `by omega` or a hypothesis) and leaves one goal per `?_`. In the exercise the two range
conjuncts usually go `by omega`, and in the "not better" branch the first and last conjuncts are
`h1` and `h4` unchanged. Placeholders: `(a b : ℤ) (B D : Prop)`.

| Before | After |
|---|---|
| `hab : a < b, hc : a ≤ b + 1 ⊢ a ≤ b ∧ B ∧ a ≤ b + 1 ∧ D` | `⊢ B`, `⊢ D` |

**R6 · `rcases (show A ∨ B by omega) with hp | hp`** changes the **goal list and the context**: it
proves a disjunction with `omega` and makes one goal per case. A tick `p ≤ lo + ↑(k + 1)` is an
old tick (`p ≤ lo + ↑k`) or the new one (`p = lo + ↑(k + 1)`): `omega` can prove that, but it cannot
split the goal `exec … p ≤ …` for you, because `exec` is opaque to it. On a hypothesis
`hp : A ∨ B` (milestone 2), write `rcases hp with hp | hp`. Placeholders: `(p n : ℤ) (P : ℤ → Prop)`.

| Before | After |
|---|---|
| `h1 : p ≤ n + 1 ⊢ P p` | `hp : p ≤ n ⊢ P p`, `hp : p = n + 1 ⊢ P p` |

### Arithmetic and using the hypotheses

**R7 · `omega`** **closes** linear arithmetic over `ℕ` and `ℤ` from the context. It knows `min`,
truncated ℕ subtraction, casts `↑k` from `ℕ` to `ℤ`, and `Int.toNat`. Every other term (`exec bids
asks p`, `scan bids asks lo k`) is an unknown, matched as written: so `h : ¬exec … t < exec … q`
gives it `exec … q ≤ exec … t`, and two facts chain only if they mention literally the same terms.
Placeholders: `(f : ℤ → ℕ) (lo hi p : ℤ) (a V k : ℕ)`.

| Before | After |
|---|---|
| `h : ¬f lo < f p, h1 : lo ≤ hi, h2 : p ≤ lo + ↑k ⊢ f p ≤ f lo ∧ p < lo + ↑(k + 1) ∧ lo + ↑(hi - lo).toNat = hi ∧ min a V + (V - min a V) = V` | no goal |

**R8 · `have h5 := h3 p hp1 hp`** changes the **context**: the `∀`-hypothesis `h3` at the point `p`,
with a proof of each premise in order. A premise can be proved in place: `h3 p hp1 (by omega)`.
Placeholders: `(f : ℤ → ℕ) (lo n p : ℤ)`.

| Before | After |
|---|---|
| `h3 : ∀ (q : ℤ), lo ≤ q → q ≤ n → f q ≤ f n, hp1 : lo ≤ p, hp : p ≤ n ⊢ f p ≤ f n` | `h5 : f p ≤ f n ⊢ f p ≤ f n` |

**R9 · `rw [hp]`** **closes** `f p ≤ f q` when `hp : p = q`. After rewriting, `rw` tries `rfl`, and
`rfl` proves `x ≤ x` too. So when the new tick is the best, `rw [hp]` alone finishes; a tactic after
it reports "no goals". When the goal after rewriting is not reflexive (the "not better" branch:
`exec (new tick) ≤ exec (old best)`), it stays open and `omega` with `h` closes it.
Placeholders: `(f : ℤ → ℕ) (p q : ℤ)`.

| Before | After |
|---|---|
| `hp : p = q ⊢ f p ≤ f q` | no goal |

**W1: a running minimum is a minimum.** The guide's `dip f k` is replaced whenever the new value is
not larger (so on a tie it takes the LATER index; the exercise's scan keeps the earlier one).
`∀ i ≤ k, dip f k ≤ f i`: after R1, the `succ` case with `intro i hi` and R3 is

```lean-goal
⊢ (if f (k + 1) ≤ dip f k then f (k + 1) else dip f k) ≤ f i
```

R4 splits it on the condition. In the first branch R6 splits `i` into an old index (R8 with `ih`,
then R7 chaining through `h`) and the new one (R9). In the second branch, the new `i` after
`rw [hi']` leaves

```lean-goal
⊢ dip f k ≤ f (k + 1)
```

which R7 closes with `h : ¬f (k + 1) ≤ dip f k`. W1 shows the split-old-or-new pattern on one
conjunct with the inequalities reversed; the exercise's scan is a maximum, needs the range
conjuncts as well, and needs a fourth "strictly better than every earlier tick" conjunct, which
carries its tie-break and has no counterpart here.

---

## Part 2 · `exec_outside` (milestone 2)

Statement: if every bid limit is `≤ hi`, every ask limit is `≥ lo`, and `p < lo ∨ hi < p`, then
`exec bids asks p = 0`. In words: below `lo` no ask is willing to sell, above `hi` no bid is willing
to buy, and a `min` with `0` is `0`.

**R14 · `List.filter_eq_nil_iff`** changes the **goal**: `l.filter q = [] ↔ ∀ a ∈ l, ¬q a = true`.
A filter is empty when no element passes the test. Placeholders: `{α : Type} (q : α → Bool) (l : List α)`.

| Before | After |
|---|---|
| `h : ∀ a ∈ l, ¬q a = true ⊢ List.filter q l = []` | `h : ∀ a ∈ l, ¬q a = true ⊢ ∀ a ∈ l, ¬q a = true` |

**R15 · `decide_eq_true_eq`** changes the **goal** (or a hypothesis): `(decide p = true) = p`.
`List.filter` takes a `Bool` test, so the spec writes the `Prop` test as `decide (…)`, and the goals
show `decide (…) = true`. `simp only [decide_eq_true_eq]` gives back the plain inequality, which
`omega` can use. Placeholders: `(a b : ℤ)`.

| Before | After |
|---|---|
| `h : ¬a ≤ b ⊢ ¬decide (a ≤ b) = true` | `h : ¬a ≤ b ⊢ ¬a ≤ b` |

**R16 · `simp only [g, h0, f]`** changes the **goal**: it unfolds `g`, rewrites with the hypothesis
`h0 : lhs = rhs` (a hypothesis in the list is used like a lemma), and computes `f` on `[]`. In the
exercise `simp only [exec, supply, h0, total]` leaves `min (demand bids p) 0 = 0`. Placeholders:
`(a n : ℕ) (bs : List Bin)` with the guide's `room` and `big`.

| Before | After |
|---|---|
| `h0 : List.filter (fun b => decide (n < b.cap)) bs = [] ⊢ P (min a (room (big n bs)))` | `⊢ P (min a 0)` |

**W2: a filter that no element passes.** Bins of capacity `≤ m ≤ n` are never bigger than `n`, so
`room (big n bs) = 0`. Prove the filter empty first, in a `have` (R14; `intro b hb'`; R8 gives
`h1 : b.cap ≤ m`; R15; R7), then

| Before | After |
|---|---|
| `hmn : m ≤ n, h0 : List.filter (fun b => decide (n < b.cap)) bs = [] ⊢ room (big n bs) = 0` | no goal |

with `simp only [big, h0, room]` (R16): the goal becomes `0 = 0`, which `simp only` closes.

---

## Part 3 · `uncross_mem`

Statement: `lo ≤ hi → lo ≤ uncross bids asks lo hi ∧ uncross bids asks lo hi ≤ hi`. In words: the
uncrossing price is one of the ticks that were scanned.

**R10 · `obtain ⟨h1, -, h3, -⟩ := L n`** changes the **context**: it applies a lemma (your milestone)
and keeps only the parts you name; `-` drops a part. In the exercise:
`obtain ⟨h1, h2, -, -⟩ := scan_inv bids asks lo (hi - lo).toNat`. Placeholders:
`(A B C D : ℕ → Prop) (L : ∀ n, A n ∧ B n ∧ C n ∧ D n) (n : ℕ)`.

| Before | After |
|---|---|
| `L : ∀ (n : ℕ), A n ∧ B n ∧ C n ∧ D n ⊢ G` | `h1 : A n, h3 : C n ⊢ G` |

**R11 · `unfold g`** changes the **goal**: the non-recursive definition `g` is replaced by its body.
`unfold uncross` turns `uncross bids asks lo hi` into `scan bids asks lo (hi - lo).toNat`, the term
your milestone talks about; `omega` (R7) needs the two to be written the same. Placeholders:
`(lo hi : ℤ)` with the guide's `width`.

| Before | After |
|---|---|
| `⊢ P (width lo hi)` | `⊢ P (hi - lo).toNat` |

Then R7: `omega` knows `lo + ↑(hi - lo).toNat = hi` from `hlh : lo ≤ hi`.

---

## Part 4 · `uncross_max`

Statement: with bid limits `≤ hi` and ask limits `≥ lo`, `∀ p, exec bids asks p ≤ exec bids asks p*`.
In words: no price at all, inside or outside the scanned range, executes more than `p*`.

**R12 · `by_cases hin : A ∧ B`** changes the **goal list and the context**: one goal with `hin : A ∧ B`,
one with `hin : ¬(A ∧ B)`. In the exercise `A ∧ B` is `lo ≤ p ∧ p ≤ hi`. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hin : A ∧ B ⊢ G`, `hin : ¬(A ∧ B) ⊢ G` |

**R13 · `rw [L p (by omega)]`** changes the **goal**: it rewrites with a lemma whose premise `omega`
proves from the context. In the exercise `L` is milestone 2, whose premise `p < lo ∨ hi < p` follows
from `hin : ¬(lo ≤ p ∧ p ≤ hi)`. Placeholders: `(f : ℤ → ℕ) (lo p : ℤ)`.

| Before | After |
|---|---|
| `hp : ¬(lo ≤ p ∧ p ≤ lo + 10) ⊢ P (f p)` | `⊢ P 0` |

**R17 · `Nat.zero_le`** **closes** `0 ≤ n` for any `n : ℕ` (`exact Nat.zero_le _`). Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ 0 ≤ n` | no goal |

In the range case, `h3 p hin.1 (by omega)` (R8) is the whole proof: `omega` turns `p ≤ hi` into
`p ≤ lo + ↑(hi - lo).toNat`.

---

## Part 5 · `uncross_lowest`

Statement: `∀ p, lo ≤ p → p < p* → exec bids asks p < exec bids asks p*`. In words: every scanned
tick below `p*` executes strictly less, so `p*` is the LOWEST tick of maximal volume. No new entries:
R10 keeps the fourth conjunct `h4` of milestone 1, and after R11 the goal is `h4` itself.

---

## Part 6 · `allocate_filled` (milestone 3)

Statement: `V ≤ total os → filled (allocate V os) = V`. In words: if the orders have at least `V`
lots, the greedy allocation fills exactly `V`.

**R18 · `induction l generalizing V with | nil => ?_ | cons x xs ih => ?_`** changes the **goal list
and the context**. `allocate V (o :: os)` continues with `allocate (V - min o.qty V) os`: a different
amount. `generalizing V` makes `ih` hold for every amount (and, here, every hypothesis about it:
`ih : ∀ V ≤ total os, …`). Placeholders: `{α : Type} (P : ℕ → List α → Prop) (l : List α) (V : ℕ)`.

| Before | After |
|---|---|
| `l : List α, V : ℕ ⊢ P V l` | `V : ℕ ⊢ P V []`, `ih : ∀ (V : ℕ), P V xs, V : ℕ ⊢ P V (x :: xs)` |

**R19 · `simp only [f] at h`** changes the **context**: one equation of `f` unfolded inside `h`. In the
exercise `simp only [total] at h` turns `h : V ≤ total (o :: os)` into `h : V ≤ o.qty + total os`,
which `omega` needs to prove `ih`'s premise. Placeholders: `(b : Bin) (bs : List Bin) (V : ℕ)`.

| Before | After |
|---|---|
| `h : V ≤ room (b :: bs) ⊢ G` | `h : V ≤ b.cap + room bs ⊢ G` |

**W3: what is left after draining.** The guide's `drain V bs` lets each bin in turn take its whole
capacity out of `V` and returns what is left; `drain V bs = V - room bs`. The recursive call is on
`V - b.cap`, so the induction must generalize `V` (R18). After R18, `have h2 := ih (V - b.cap)` (R8)
and `simp only [drain, room]` (R3) give

| Before | After |
|---|---|
| `h2 : drain (V - b.cap) bs = V - b.cap - room bs ⊢ drain V (b :: bs) = V - room (b :: bs)` | `h2 : drain (V - b.cap) bs = V - b.cap - room bs ⊢ drain (V - b.cap) bs = V - (b.cap + room bs)` |

and R7 closes it (truncated ℕ subtraction: `V - a - b = V - (a + b)`). The `nil` case is
`simp [drain, room]` (R3: the list is `[]`, `V` stays a variable). In the exercise the induction
hypothesis has a premise as well; R8 says how to supply one.

---

## Part 7 · `allocate_mem` (milestone 4)

Statement: `∀ f ∈ allocate V os, f.1 ∈ os ∧ f.2 ≤ f.1.qty`. In words: every fill is against one of
the given orders and never exceeds that order's size.

**R20 · `List.forall_mem_cons`** changes the **goal**: `(∀ x ∈ a :: l, p x) ↔ p a ∧ ∀ x ∈ l, p x`.
With `simp only` it also reads the parts of a pair literal (`(a, n).2` becomes `n`).
Placeholders: `{α : Type} (a : α) (n : ℕ) (l : List (α × ℕ))`.

| Before | After |
|---|---|
| `⊢ ∀ x ∈ (a, n) :: l, x.2 ≤ n + 1` | `⊢ n ≤ n + 1 ∧ ∀ x ∈ l, x.2 ≤ n + 1` |

**R21 · `List.mem_cons_self`, `List.mem_cons_of_mem`**: `a ∈ a :: l`, and `x ∈ l → x ∈ a :: l`
(`List.mem_cons_of_mem a hx`). They prove the membership goals; nothing to rewrite. Placeholders:
`{α : Type} (a x : α) (l : List α)`.

| Before | After |
|---|---|
| `hx : x ∈ l ⊢ a ∈ a :: l ∧ x ∈ a :: l` | no goal |

**R22 · `min_le_left`, `min_le_right`**: `min a b ≤ a` and `min a b ≤ b`. A fill `min o.qty V` is
at most `o.qty`; the volume `exec = min demand supply` is at most each side. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ min a b ≤ a ∧ min a b ≤ b` | no goal |

**R23 · `exact ⟨e₁, e₂, e₃⟩`** **closes** a conjunction from its parts; `h.1` and `h.2` are the halves
of `h : A ∧ C`. Placeholders: `(A B C : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ C, hb : B ⊢ A ∧ B ∧ C` | no goal |

In the `cons` case: R3 with R20 (`simp only [allocate, List.forall_mem_cons]`), then
`refine ⟨⟨…, …⟩, ?_⟩` (R5) with R21 and R22 for the head fill, then `intro f hf`, R10 on
`ih (V - min o.qty V) f hf`, and R23 with `List.mem_cons_of_mem` (R21).

---

## Part 8 · `allocation_feasible`

Statement: both sides' fills add up to `V = exec bids asks p*`, and every bid fill `f` has
`f.1 ∈ bids`, `f.2 ≤ f.1.qty`, `p* ≤ f.1.limit` (every ask fill: `f.1 ∈ asks`, `f.2 ≤ f.1.qty`,
`f.1.limit ≤ p*`). In words: the auction can actually deliver its volume on both sides, to orders that
accept the price.

**R24 · `apply L`** changes the **goal**: the conclusion of `L` is matched with the goal, and the
premise of `L` becomes the new goal. `apply allocate_filled` leaves `exec … p* ≤ total (eligible
bids)`, and that right side is `demand bids p*` by definition, so `min_le_left` (R22) closes it.
Placeholders: `(Q R : ℕ → Prop) (L : ∀ n, Q n → R n) (m : ℕ)`.

| Before | After |
|---|---|
| `hq : Q m ⊢ R m` | `hq : Q m ⊢ Q m` |

**R25 · `List.mem_filter`** changes **a hypothesis** (with `rw … at h`): `x ∈ l.filter q ↔ x ∈ l ∧
q x = true`. Then R15 at `h` turns the `decide` test into the inequality. Placeholders:
`{α : Type} (p : α → Prop) [DecidablePred p] (x : α) (l : List α)`; `DecidablePred p` says `p x`
can be computed to a `Bool`, as `≤` on `ℤ` can.

| Before | After `rw [List.mem_filter] at h` | After `rw [decide_eq_true_eq] at h` |
|---|---|---|
| `h : x ∈ List.filter (fun a => decide (p a)) l ⊢ G` | `h : x ∈ l ∧ decide (p x) = true ⊢ G` | `h : x ∈ l ∧ p x ⊢ G` |

Bid fills: `intro f hf`, R10 on `allocate_mem _ _ f hf`, R25 and R15 on `hf1`, then
`exact ⟨hf1.1, hf2, hf1.2⟩` (R23). Ask fills: the same.

---

## Traps

- **The proof starts with `by`.** Each theorem ends in `:=` and the hole `sorry` is on the next line.
  Replace `sorry` with `by` followed by the tactics. Without `by`, Lean reads `induction` as a term:
  "Unknown identifier `induction`".
- **A FAIL with no Lean error in sight: run `./check -v lean H207`.** On a failure `./check lean H207`
  prints only the last 25 lines, which is the checker's own probe output (`#print axioms`, the
  elaborated definitions); Lean's errors come before it. `-v` shows everything.
- **The scan invariant must be strong enough.** "In range and a maximum" alone does not give (3):
  you also need "strictly better than every earlier tick in range" in the induction, because the
  tie-break is decided step by step. Milestone 1 has all four conjuncts.
- **`omega` does not split goals about `exec`.** `exec bids asks p` is an unknown to it. To prove
  `exec p ≤ …` for every `p ≤ lo + ↑(k + 1)`, split the tick yourself (R6), then use `h3` at `p`
  (R8). And `omega` cannot use a `∀`-hypothesis like `h3`; instantiate it first.
- **`rw [hp]` may finish the goal.** When the rewritten goal is `x ≤ x`, `rw` closes it (R9); a
  following tactic then errors with "no goals".
- **Unfold `uncross` before `omega`.** Your milestone talks about `scan bids asks lo (hi - lo).toNat`;
  the goal talks about `uncross bids asks lo hi`. `omega` treats them as two unknowns until R11.
- **`hi < lo` is allowed in (2) and (3).** Then `(hi - lo).toNat = 0` and only `lo` is scanned. The
  proofs above work without `lo ≤ hi`; only (1) needs it.
- **The induction hypothesis is for the wrong amount.** Without `generalizing V` in milestones 3 and
  4, `ih` is about `allocate V os`, but the tail gets `V - min o.qty V`. Generalize (R18) and
  instantiate it at that amount.
- **`decide (…) = true` is not `≤`.** Filter goals and `List.mem_filter` produce `decide (a ≤ b) = true`;
  `omega` cannot read it. Rewrite with `decide_eq_true_eq` (R15) first.
- `grind` and `try?` are banned: `induction k <;> grind [scan]` closes milestone 1 and `try?` finds
  `fun_induction allocate <;> grind` for milestone 3. The case analysis inside the scan is the exercise.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on the scan length | `induction k with \| zero => … \| succ k ih => …` | R1 |
| split a four-part `∧` hypothesis | `obtain ⟨h1, h2, h3, h4⟩ := ih` | R2 |
| one step of `scan`, `allocate`, `filled`, `total` | `simp only [scan]`, `simp only [allocate, filled]` | R3 |
| new tick better or not | `split_ifs with h` | R4 |
| prove a four-part `∧`, some parts now | `refine ⟨by omega, by omega, ?_, ?_⟩` | R5 |
| old tick or new tick | `rcases (show p ≤ lo + k ∨ p = lo + (k + 1 : ℕ) by omega) with hp \| hp` | R6 |
| arithmetic with casts, `toNat`, `min`, ℕ subtraction | `omega` | R7 |
| a `∀`-hypothesis at a point | `have h5 := h3 p hp1 hp`, `h3 p hp1 (by omega)` | R8 |
| `exec p ≤ exec q` from `p = q` | `rw [hp]` | R9 |
| the parts of a milestone you need | `obtain ⟨h1, h2, -, -⟩ := scan_inv bids asks lo (hi - lo).toNat` | R10 |
| `uncross` → `scan` | `unfold uncross` | R11 |
| inside the range or not | `by_cases hin : lo ≤ p ∧ p ≤ hi` | R12 |
| `exec p = 0` outside the range | `rw [exec_outside bids asks lo hi p hb ha (by omega)]` | R13 |
| a filter is empty | `rw [List.filter_eq_nil_iff]` | R14 |
| `decide (a ≤ b) = true` → `a ≤ b` | `simp only [decide_eq_true_eq]`, `rw [decide_eq_true_eq] at h` | R15 |
| unfold and use the empty filter | `simp only [exec, supply, h0, total]` | R16 |
| `0 ≤ n` on `ℕ` | `exact Nat.zero_le _` | R17 |
| induction over orders, any amount | `induction os generalizing V with \| nil => … \| cons o os ih => …` | R18 |
| unfold inside a hypothesis | `simp only [total] at h` | R19 |
| "every fill of `x :: xs`" | `simp only [allocate, List.forall_mem_cons]` | R20 |
| membership in `a :: l` | `List.mem_cons_self`, `List.mem_cons_of_mem a hx` | R21 |
| `min a b ≤ a`, `min a b ≤ b` | `min_le_left _ _`, `min_le_right _ _` | R22 |
| prove `A ∧ B ∧ C` from parts | `exact ⟨hf1.1, hf2, hf1.2⟩` | R23 |
| use a milestone backwards | `apply allocate_filled` | R24 |
| what membership in a filter means | `rw [List.mem_filter, decide_eq_true_eq] at hf1` | R25 |
| start a tactic proof | replace `sorry` with `by` and the tactics | |
| see Lean's errors on a FAIL | `./check -v lean H207` | |
