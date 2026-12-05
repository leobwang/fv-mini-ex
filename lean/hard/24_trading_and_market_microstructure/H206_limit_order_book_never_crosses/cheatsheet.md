# H206 · A limit order book never crosses: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: structures, `List`, `induction`, `cases`), `omega`, and
the fold pattern of M348 (`List.foldl` over a state, `induction … generalizing`). The market-order
medium M349 (matching from the head of an ask book) helps but is not needed.
**New here:** invariants about sorted lists (`List.Pairwise`) carried through recursive list
functions; recursion with two arguments, where the size shrinks on the tail (`induction … generalizing
n` with `cases n`); splitting nested `if`s (`split_ifs`); a price bound carried along so that the
induction goes through; a mirror symmetry (`List.pairwise_map`, `List.forall_mem_map`) that gives the
sell side for free; an invariant over a fold of operations. The trading notions (prices in integer
ticks, quantities in whole lots):

- **bid / ask**: a resting order to buy (bid) or to sell (ask) at a stated price. The **best bid** is the
  highest bid price, the **best ask** the lowest ask price.
- **level** `⟨px, qty⟩`: all the lots resting at one price, added up (an *aggregated* book). The book
  keeps `bids` best first (descending prices) and `asks` best first (ascending prices), so the head of
  each list is the best price and matching takes levels from the head.
- **limit order** `limitBuy px n`: buy up to `n` lots at prices no worse than `px` (for a buy, `≤ px`).
  Whatever cannot be bought now **rests** in the book as a bid at `px`, merged into the level at `px` if
  there is one.
- **fill** `(price, lots)`: one piece of the order that traded, always at the resting level's price.
  A **partial fill** takes only part of a level: the level stays with fewer lots.
- **crossed / locked book**: a book is *crossed* when some bid is above some ask (`bid.px > ask.px`)
  and *locked* when some bid equals some ask (`bid.px = ask.px`). Either way the two would trade, so a
  correct matching engine never leaves the book like that. `Inv`'s last part (`x.px < y.px`, `<` not
  `≤`) rules out both; the SKELETONs call it the *not-crossed part* for short.
- **trade-through**: a fill at a price worse than the order's limit (a buy filled above `px`, a sell
  below `px`). Part (3) says it never happens.
- **cancel** `cancelBid px n`: the owner withdraws `n` lots from the bid level at `px`; the level
  disappears when nothing is left.
- **mirror**: swap the two sides and negate every price. A sell at `px` is then a buy at `-px`, so the
  sell side and `cancelAsk` are defined through the mirror and inherit the buy side's proofs.
- **depth** of a side: the total lots resting on it.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α β : Type}` are any types: in the exercise `α` is `Level`
  (or `ℤ × ℕ` for fills) and `β` is `Level` again after a `map`.
- The guide's objects are not the exercise's: `spend` (spend a budget on costs from the head, stopping at
  the first cost that does not fit) plays `matchAsks`; `Bin` and `dropEmpty` play `Level` and
  `cancelLevel`; `Move` and `runM` play `Op` and `run`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `List.Pairwise (fun x y => x.px < y.px) asks` | for every `x` before `y` in `asks`, `x.px < y.px`: prices strictly ascend |
| `List.Pairwise (fun x y => x.px > y.px) bids` | prices strictly descend |
| `∀ a' ∈ l, a.px < a'.px` | `a.px` is below every price in `l` (what `List.pairwise_cons` gives for a head `a`, R6) |
| `∀ x ∈ b.bids, ∀ y ∈ b.asks, x.px < y.px` | every bid is below every ask: neither crossed nor locked |
| `(matchAsks px n asks).rest`, `.left`, `.fills` | the fields of the record `matchAsks` returns: asks left, lots unfilled, fills |
| `{ fills := f, left := k, rest := r }` | how Lean prints the record `⟨f, k, r⟩`; `{ … }.rest` is the field read `r` that is not yet done (R4) |
| `(limitBuy px n b).1`, `.2` | the fills and the new book that `limitBuy` returns |
| `{ bids := bs, asks := as }` | the book `⟨bs, as⟩` |
| `if c then x else y` inside the goal | a definition unfolded one step; split it with R5 |
| `n + 1 - a.qty` | natural subtraction: `0` when `a.qty ≥ n + 1`; in the whole-fill case (`a.qty ≤ n + 1`) it is `0` exactly when `a.qty = n + 1` (R11) |
| `List.map f l` | `l.map f`: the list with `f` applied to each element (the mirror's `map Level.neg`) |
| `(-g.1, g.2)` | the pair with first component `-g.1` (price negated) and second `g.2` (lots) |
| `True`, `False` | what `simp only` makes of `0 = 0` and `n + 1 = 0` (R4) |
| `ih : ∀ (n : ℕ), …` | the induction hypothesis, for EVERY size `n` (R1) |
| `case nil`, `case cons`, `case zero`, `case succ` | the goals after `induction` on a list and `cases` on a number |
| `case pos`, `case neg` | the goals after `split_ifs` with the condition true / false (R5) |

---

## Part 1 · `match_rest` (milestone 1)

Statement: if the asks strictly ascend and every level is non-empty, then the asks left after matching
also strictly ascend and are non-empty, and either nothing is left over (`left = 0`) or every remaining
ask is above the limit `px`. The last part is the heart of "never crosses": a buy rests only after it
has eaten every ask at or below its limit.

### Induction on a list, with a size that shrinks

**R1 · `induction l generalizing n with | nil => ?_ | cons x xs ih => ?_`** changes the **goal list and
the context**. `matchAsks px (n + 1) (a :: asks)` continues with `matchAsks px (n + 1 - a.qty) asks`: a
different size on the tail. `generalizing n` makes the induction hypothesis hold for every size.
Placeholders: `{α : Type} (P : ℕ → List α → Prop) (l : List α) (n : ℕ)`.

| Before | After |
|---|---|
| `l : List α, n : ℕ ⊢ P n l` | `n : ℕ ⊢ P n []`, `ih : ∀ (n : ℕ), P n xs, n : ℕ ⊢ P n (x :: xs)` |
| `l : List α, n : ℕ, hq : Q l ⊢ P n l` | `n : ℕ, hq : Q [] ⊢ P n []`, `ih : ∀ (n : ℕ), Q xs → P n xs, n : ℕ, hq : Q (x :: xs) ⊢ P n (x :: xs)` |

The second row is the exercise's situation. A hypothesis that mentions `l` (here `hq : Q l`; in the
exercise `hs` and `hq` about the asks) is put back into the goal by `induction` itself, without listing
it after `generalizing`. Each case gets its own copy about `[]` or `x :: xs`, and `ih` takes the tail's
version as an extra argument. That is why `ih (n + 1 - a.qty) hs hq` type-checks in the whole-fill case.
Placeholders for the second row: also `(Q : List α → Prop)`.

**R2 · `cases n with | zero => ?_ | succ n => ?_`** changes the **goal list**: `n` becomes `0` in one goal
and `n + 1` in the other. `matchAsks` and `spend` pattern-match on `0` and `n + 1`, so they compute only
after this. Placeholders: `(P : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `n : ℕ ⊢ P n` | `⊢ P 0`, `n : ℕ ⊢ P (n + 1)` |

**R3 · `simp [f]`** **closes** a goal once every call of `f` has constructor arguments (`0`, `n + 1`,
`[]`, `x :: xs`), so that an equation of `f` applies. In the exercise: `cases n <;> simp [matchAsks]` for
the `nil` case. Placeholders: `(n : ℕ) (cs : List ℕ)`.

| Before | After |
|---|---|
| `⊢ (spend 0 cs).used + (spend (n + 1) []).used = 0` | no goal |

**R4 · `simp only [f]`** changes the **goal**: one equation of `f` unfolds, field reads off a record
literal are done (`{ used := u, rest := r }.rest` becomes `r`), and equations between numerals and
successors are decided (`0 = 0` becomes `True`, `n + 1 = 0` becomes `False`). With no lemma, `simp only`
does only these clean-ups. When the two sides of an `=` become the same term, `simp only` also
**closes** the goal (by `rfl`), and a tactic written after it fails with "No goals to be solved": in
`insert_depth`'s new-level-in-front branch, `simp only [depth]` is the whole proof.
Placeholders: `(cs : List ℕ) (P : List ℕ → Prop)`.

| Before | After |
|---|---|
| `h : P cs ∧ True ⊢ P (spend 0 cs).rest ∧ (spend 0 cs).used = 0` | `⊢ P cs ∧ True` |

**R5 · `split_ifs with h1 h2`** changes the **goal list**: one goal per branch of the nested `if`s in the
goal, each with the conditions as hypotheses. `matchAsks` has two `if`s (stop at a level above the
limit; partial fill), `insertBid` and `cancelLevel` two each. Placeholders:
`{α : Type} (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂] (a b d : α) (P : α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (if c₁ then a else if c₂ then b else d)` | `h1 : c₁ ⊢ P a`, `h1 : ¬c₁, h2 : c₂ ⊢ P b`, `h1 : ¬c₁, h2 : ¬c₂ ⊢ P d` |

### Sorted lists, element by element

**R6 · `List.pairwise_cons`** changes the **context** (with `rw … at h`) or the **goal** (with
`simp only`). The lemma is `Pairwise R (a :: l) ↔ (∀ a' ∈ l, R a a') ∧ Pairwise R l`: a list is sorted
when its head is related to every later element and its tail is sorted. Placeholders:
`{α : Type} (R : α → α → Prop) (a : α) (l : List α)`.

| Before | After `rw [List.pairwise_cons] at h` | After `simp only [List.pairwise_cons]` |
|---|---|---|
| `h : List.Pairwise R (a :: l) ⊢ List.Pairwise R (a :: l)` | `h : (∀ a' ∈ l, R a a') ∧ List.Pairwise R l ⊢ List.Pairwise R (a :: l)` | `⊢ (∀ a' ∈ l, R a a') ∧ List.Pairwise R l` |

**R7 · `List.forall_mem_cons`** changes the **context** or the **goal**. The lemma is
`(∀ x ∈ a :: l, p x) ↔ p a ∧ ∀ x ∈ l, p x`. Use it for "every level has `qty > 0`" and for price bounds.
`simp only [List.pairwise_cons, List.forall_mem_cons]` unfolds both kinds at once on the goal.
Placeholders: `{α : Type} (p : α → Prop) (a : α) (l : List α)`.

| Before | After `rw [List.forall_mem_cons] at h` | After `simp only [List.forall_mem_cons]` |
|---|---|---|
| `h : ∀ x ∈ a :: l, p x ⊢ ∀ x ∈ a :: l, p x` | `h : p a ∧ ∀ x ∈ l, p x ⊢ ∀ x ∈ a :: l, p x` | `⊢ p a ∧ ∀ x ∈ l, p x` |

**R8 · `obtain ⟨ha, hb, hc⟩ := h`** changes the **context**: `h : A ∧ B ∧ C` is replaced by its parts.
It looks through a definition to find the `∧`s, so `obtain ⟨hb, ha, hbq, haq, hx⟩ := h` takes
`h : Inv b` apart without unfolding `Inv`. Placeholders: `(A B C G : Prop)` with `Both A B C := A ∧ B ∧ C`.

| Before | After |
|---|---|
| `h : Both A B C ⊢ G` | `ha : A, hb : B, hc : C ⊢ G` |

**R9 · `exact ⟨⟨e₁, e₂⟩, e₃, Or.inl trivial⟩`** **closes** a goal made of `∧`s and `∨`s: `⟨…⟩` builds an
`∧` (nest the brackets as the goal nests its parentheses), `Or.inl e` / `Or.inr e` prove an `∨` from its
left / right side, and `trivial` proves `True`. Like `obtain`, `⟨…⟩` looks through `Inv`, so
`exact ⟨hs, ha, hq, haq, hx⟩` proves `Inv ⟨_, _⟩`. Placeholders: `(A B C D : Prop)`.

| Before | After |
|---|---|
| `ha : A, hb : B, hc : C ⊢ ((A ∧ B) ∧ C ∧ (True ∨ D)) ∧ Both A B C` | no goal |

**R10 · `lt_trans`** **closes** `a < c` from `h1 : a < b` and `h2 : b < c`, written `lt_trans h1 h2`. In
the stop case of `matchAsks`: `px < a.px` and `a.px < y.px` for each later ask `y`. Placeholders:
`(a b c : ℤ)`.

| Before | After |
|---|---|
| `h1 : a < b, h2 : b < c ⊢ a < c` | no goal |

**R11 · `omega`** **closes** linear arithmetic over `ℕ` and `ℤ`. It knows that `a - k` on `ℕ` is `0`
when `k > a`, and uses `h : k < a` to remove the subtraction. Everything else is an *atom*, matched as
written: an undone field read like `{ used := c + u, rest := r }.used` is an atom, not `c + u`, so do it
with `simp only` (R4) first. Placeholders: `(a k : ℕ) (x y : ℤ)`.

| Before | After |
|---|---|
| `h : k < a, hxy : -x < -y ⊢ 0 < a - k ∧ y < x` | no goal |

**R12 · `ih m h₁` and `obtain ⟨i₁, i₂⟩ := L x h₁`** changes the **context** or **closes** the goal: a
hypothesis or lemma `∀ n, Q n → R n ∧ S n` applied to your values is a proof of `R m ∧ S m`, taken apart
at once with `obtain`. In the whole-fill case, `ih (n + 1 - a.qty) hs hq` is the whole goal.
Placeholders: `(Q R S : ℕ → Prop) (m : ℕ)`.

| Before | After |
|---|---|
| `ih : ∀ (n : ℕ), Q n → R n ∧ S n, hq : Q (m + 1) ⊢ S (m + 1)` | `i1 : R (m + 1), i2 : S (m + 1) ⊢ S (m + 1)` |

**W1: a bound through `spend`, with a shrinking budget.** `spend` stops at the first cost that does not
fit, like `matchAsks` at the first level above the limit. Prove `(spend n cs).used ≤ n`: R1 with
`generalizing n`; `nil` by `cases n <;> simp [spend]` (R2, R3); in `cons`, R2 again. The `succ` goal is

```lean-goal
⊢ (spend (n + 1) (c :: cs)).used ≤ n + 1
```

and `simp only [spend]` (R4) unfolds one step:

```lean-goal
⊢ (if n + 1 < c then { used := 0, rest := c :: cs } else { used := c + (spend (n + 1 - c) cs).used, rest := (spend (n + 1 - c) cs).rest }).used ≤ n + 1
```

`split_ifs with h` (R5) leaves, in the second branch,

```lean-goal
⊢ { used := c + (spend (n + 1 - c) cs).used, rest := (spend (n + 1 - c) cs).rest }.used ≤ n + 1
```

`have h2 := ih (n + 1 - c)` (R12), `simp only` to do the field read (R4), and `omega` (R11), which
uses `h : ¬n + 1 < c` for the natural subtraction.

---

## Part 2 · `match_bound` (milestone 2)

Statement: a number `c` below every ask is still below every ask left after matching. Matching only
removes levels or lowers a level's lots, never its price. It is the same induction as Part 1 with
the entries R1–R12, and the shortest of the milestones: do it second.

---

## Part 3 · `insert_wf` (milestone 3)

Statement: resting `k > 0` lots at `px` keeps the bids strictly descending and non-empty, and any `c`
above `px` and above every old bid is above every new bid.

The third part is what makes the induction work. In the case "keep the head `b`, insert further down",
the goal asks for `b.px` above every bid of `insertBid px k bids`. That is the third part of `ih` at
`c := b.px`. Without it the induction hypothesis says nothing about the prices in the new tail.

**R13 · `subst h`** changes the **context**: with `h : e = x` and `x` a local variable, every `x` becomes
`e` and `h` disappears. In the merge case `h2 : b.px = px`, so `subst h2` writes `b.px` for `px`
everywhere, and the merged level `⟨px, b.qty + k⟩` is visibly at `b`'s price. Placeholders:
`(e x : ℤ) (P : ℤ → Prop)`.

| Before | After |
|---|---|
| `h : e = x, hp : P e ⊢ P x` | `hp : P e ⊢ P e` |

**W2: sortedness through a filter, with a bound carried along.** `dropEmpty` keeps the bins with
`cnt ≠ 0`. Prove "still sorted, and a lower bound of all old keys is a lower bound of all kept keys".
After R1, R6, R8 and `obtain ⟨ih1, ih2⟩ := ih hs` (R12), `simp only [dropEmpty]` (R4) and `split_ifs`
(R5), the kept-head case is

| Context | Goal |
|---|---|
| `ih1 : List.Pairwise (fun x y => x.key < y.key) (dropEmpty bs), ih2 : ∀ (c : ℤ), (∀ x ∈ bs, c < x.key) → ∀ x ∈ dropEmpty bs, c < x.key, h : ¬b.cnt = 0 ⊢ List.Pairwise (fun x y => x.key < y.key) (b :: dropEmpty bs) ∧ ∀ (c : ℤ), (∀ x ∈ b :: bs, c < x.key) → ∀ x ∈ b :: dropEmpty bs, c < x.key` | the head part of the sortedness is `ih2 b.key hb`: the bound part at `c := b.key` |

---

## Part 4 · `cancel_wf` (milestone 4)

Statement: cancelling keeps the bids strictly descending and non-empty, and every bound on the old
prices bounds the new ones. Same shape as Part 3 (R1, R4–R9, R11–R13), one case easier: the level
is reduced (`subst`, then `omega` for `l.qty - n > 0`), dropped (the tail's own facts), or kept (the
head part is `ih3 l.px hl`).

---

## Part 5 · `inv_mirror` (milestone 5)

Statement: the mirror of a well-formed book is well-formed. The mirror's bids are the old asks with
negated prices, so "ascending" becomes "descending" and the not-crossed part swaps its two sides.

**R14 · `List.pairwise_map`** changes the **goal**: `Pairwise R (l.map f) ↔ Pairwise (fun a b => R (f a)
(f b)) l`. The relation moves inside, and the `map` disappears. Placeholders:
`{α β : Type} (f : α → β) (R : β → β → Prop) (l : List α)`.

| Before | After |
|---|---|
| `h : List.Pairwise (fun a b => R (f a) (f b)) l ⊢ List.Pairwise R (List.map f l)` | `⊢ List.Pairwise (fun a b => R (f a) (f b)) l` |

**R15 · `List.forall_mem_map`** changes the **goal**: `(∀ y ∈ l.map f, p y) ↔ ∀ x ∈ l, p (f x)`. The
bound variable is renamed (`j`), which does not matter. Placeholders:
`{α β : Type} (f : α → β) (p : β → Prop) (l : List α)`.

| Before | After |
|---|---|
| `⊢ ∀ y ∈ List.map f l, p y` | `⊢ ∀ j ∈ l, p (f j)` |

**R16 · `List.Pairwise.imp`** **closes** `Pairwise S l` from `h : Pairwise R l` and a proof that `R a b`
implies `S a b`, written `h.imp (fun hr => …)`. For `-a.px > -b.px` from `a.px < b.px`, the proof is
`by omega`. Placeholders: `(l : List ℤ)`.

| Before | After |
|---|---|
| `h : List.Pairwise (fun a b => a < b) l ⊢ List.Pairwise (fun a b => -a > -b) l` | no goal |

**W3: negating keys turns ascending into descending.** With `Bin.flip b := ⟨-b.key, b.cnt⟩`,
`simp only [List.pairwise_map, Bin.flip]` (R14, R4) takes

| Before | After |
|---|---|
| `⊢ List.Pairwise (fun x y => x.key > y.key) (List.map Bin.flip bs)` | `⊢ List.Pairwise (fun a b => -a.key > -b.key) bs` |

and `hs.imp (fun h => by omega)` (R16) closes it.

---

## Part 6 · `inv_limitBuy`

Statement: a limit buy keeps `Inv`. After milestone 1 and unfolding `limitBuy`, split on whether lots
are left over (R5 on `if left = 0`):

- **nothing rests:** the bids are unchanged and the asks only shrank. The not-crossed part is
  milestone 2 with `c := x.px` for each bid `x`.
- **the leftover rests at `px`:** milestone 3 with `k := left`, which is positive by R17. For a bid `x`
  and a remaining ask `y`: `px < y.px` from milestone 1's third part, whose left side `left = 0` is ruled
  out by R18; then milestone 3's bound part at `c := y.px`, with milestone 2 for every old bid.

**R17 · `Nat.pos_of_ne_zero`** **closes** `0 < n` from `h : n ≠ 0` (Lean prints `¬n = 0`, which is the
same thing). `split_ifs` gives the negative case as `h0 : ¬… = 0`. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `h : ¬n = 0 ⊢ 0 < n` | no goal |

**R18 · `Or.resolve_left`** **closes** `B` from `h : A ∨ B` and `hna : ¬A`, written `h.resolve_left hna`.
Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B, hna : ¬A ⊢ B` | no goal |

---

## Part 7 · `inv_limitSell`

Statement: a limit sell keeps `Inv`. `(limitSell px n b).2` is by definition
`mirror (limitBuy (-px) n (mirror b)).2`, so three lemmas compose: milestone 5, `inv_limitBuy` at `-px`,
milestone 5 again.

**R19 · `exact` sees through definitions** **closes** a goal about `g x` with a fact about `g`'s body: Lean
unfolds the definition while checking. No `unfold` is needed. The same holds for `run b (o :: os)`, which
is by definition `run (exec b o) os`. Placeholders: `(Q : List ℕ → Prop) (l : List ℕ)` with
`twice l := (l.map (2 * ·)).reverse`.

| Before | After |
|---|---|
| `L : ∀ (m : List ℕ), Q m.reverse ⊢ Q (twice l)` | no goal |

---

## Part 8 · `inv_cancelBid`

Statement: cancelling bid lots keeps `Inv`. Take `h` apart (R8), use milestone 4 for the bids (R12), and
give the five parts (R9). The asks are unchanged, and the not-crossed part is milestone 4's bound part at
`c := y.px` for each ask `y`.

---

## Part 9 · `inv_cancelAsk`

Statement: cancelling ask lots keeps `Inv`. Exactly as Part 7: milestone 5, `inv_cancelBid` at `-px`,
milestone 5 (R19).

---

## Part 10 · `inv_reachable`

Statement: every book reached from the empty book by any list of operations satisfies `Inv`. Two
helpers of your own: one operation keeps `Inv` (R20, then Parts 6–9), and a whole run from any
well-formed book does (R1 with `generalizing b`, R12, R19).

**R20 · `cases o with | up k => ?_ | down k => ?_`** changes the **goal list**: one goal per constructor of
an inductive type, with its arguments named. For `Op` there are four: `buy px n`, `sell px n`,
`cancelBid px n`, `cancelAsk px n`. Placeholders: `(P : Move → Prop) (o : Move)`.

| Before | After |
|---|---|
| `o : Move ⊢ P o` | `k : ℕ ⊢ P (Move.up k)`, `k : ℕ ⊢ P (Move.down k)` |

**W4: an invariant over a fold.** `stepM x (.up k) := min (x + k) 10`, `stepM x (.down k) := x - k`,
`runM x ms := ms.foldl stepM x`. First `stepM_le : x ≤ 10 → stepM x o ≤ 10` by R20, `simp only
[stepM]`, `omega`. Then `induction ms generalizing x` (R1); the `cons` case is

| Before | After |
|---|---|
| `ih : ∀ x ≤ 10, runM x ms ≤ 10, h : x ≤ 10 ⊢ runM x (o :: ms) ≤ 10` | `exact ih (stepM x o) (stepM_le x o h)`: no goal (R12, R19) |

---

## Part 11 · `no_trade_through`

Statement: every buy fill is at a price `≤ px`, and every sell fill at a price `≥ px`. A helper of your
own (see the SKELETON) gives the buy side for `matchAsks` and also the lot count of Part 12. For the sell
side, a fill of `limitSell` is a mirrored buy fill `(-g.1, g.2)`: take `g` out and use the buy side at
`-px`.

**R21 · `List.mem_map`** changes the **context**: `b ∈ l.map f ↔ ∃ a ∈ l, f a = b`. Placeholders:
`{α β : Type} (f : α → β) (l : List α) (b : β)`.

| Before | After |
|---|---|
| `h : b ∈ List.map f l ⊢ G` | `h : ∃ a ∈ l, f a = b ⊢ G` |

**R22 · `obtain ⟨a, ha, rfl⟩ := h`** changes the **context**: the witness `a` and its membership `ha`
come out, and the pattern `rfl` replaces the variable `b` by `f a` everywhere. Placeholders:
`{α β : Type} (f : α → β) (l : List α) (b : β) (P : β → Prop)`.

| Before | After |
|---|---|
| `h : ∃ a ∈ l, f a = b ⊢ P b` | `a : α, ha : a ∈ l ⊢ P (f a)` |

**W5: a bound on negated images.** From `h : ∀ g ∈ l, g.1 ≤ q` prove every element of
`l.map (fun g => (-g.1, g.2))` has first component `≥ -q`. `intro f hf`, R21, R22 give

| Before | After `simp only` (R4) |
|---|---|
| `hg : g ∈ l ⊢ -q ≤ (-g.1, g.2).1` | `⊢ -q ≤ -g.1` |

and with `have := h g hg` (R12), `omega` (R11) closes it.

---

## Part 12 · `lots_conserved`

Statement: lots filled plus the new bid depth equal `n` plus the old bid depth. Every lot of the order
either traded or now rests on the bid side. Two facts: the helper of Part 11 says
`filled fills + left = n`, and a helper of your own says resting `k` lots adds `k` to the depth
(induction on the bids, R1, R3, R4, R5, R11). In its cons case, after `split_ifs`, `simp only [depth]`
already closes the new-level-in-front branch (R4); only the merge and keep-head branches need `omega`
after it. Then split on `left = 0` (R5) and finish with `omega` (R11), after `rw [insert_depth]` in the
resting case.

---

## Traps

- **The proof starts with `by`.** Each theorem ends in `:=` and the hole `sorry` is on the next line.
  Replace `sorry` with `by` followed by the tactics. Without `by`, Lean reads `induction` as a term:
  "Unknown identifier `induction`".
- **A FAIL with no Lean error in sight: run `./check -v lean H206`.** On a failure `./check lean H206`
  prints only the last 25 lines, which are the checker's own probe output (`#print axioms`, the
  elaborated definitions). Lean's errors come before it. `-v` shows them.
- **In the `-v` output, Lean's errors are at the TOP.** The lines `…/problem.lean:l:c: error: …` come
  first, then a long probe dump (`#print axioms` and every elaborated definition). So
  `./check -v lean H206 | tail` hides them again. Read the top: `./check -v lean H206 | head -40`, or
  `./check -v lean H206 | grep -A4 error`.
- **"No goals to be solved".** A step already closed the goal, and the tactic after it has nothing to
  do. `simp only [depth]` closes `insert_depth`'s new-level-in-front branch by itself (R4); drop the
  `omega` there, or write the branches together as `split_ifs with h1 h2 <;> simp only [depth] <;> omega`.
- **"Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice".** A linter warning, not an error: `<;>`
  is for steps that leave several goals. `simp [filled] <;> omega` on one goal triggers it; write
  `simp [filled]` and `omega` on two lines.
- **`matchAsks px n asks` does not unfold for a variable `n`.** Its equations are for `0` and `n + 1`.
  Split `n` first (R2), also in the `nil` case: `cases n <;> simp [matchAsks]`.
- **The induction hypothesis is for the wrong size.** Without `generalizing n`, `ih` is about the
  original `n`, but the whole-fill case matches the tail with `n + 1 - a.qty` lots (R1).
- **Sortedness alone is not inductive for `insertBid` and `cancelLevel`.** Keeping the head `b` needs
  `b.px` above every price of the new tail, and the induction hypothesis only says that if it carries a
  price bound. Milestones 3 and 4 have that third part for this reason.
- **`Or.inl rfl` after `simp only`.** `simp only` turns `0 = 0` into `True`, so `rfl` no longer has the
  right type ("Application type mismatch … expected to have type True"). Write `Or.inl trivial` (R9).
- **Natural subtraction.** `a.qty - (n + 1)` is `0` when `n + 1 ≥ a.qty`. In the partial-fill branch
  `h2 : n + 1 < a.qty` is in the context, and `omega` uses it (R11).
- **`omega` and undone field reads.** `omega` treats `{ used := c + u, rest := r }.used` as an unknown,
  not as `c + u`. Let `simp only` (R4) do the read first. `exact` does not have this problem (R19).
- **A locked book breaks `Inv` too.** `Inv` asks `x.px < y.px`, so a bid AT the best ask price breaks it. That
  is why `limitBuy` matches every ask with `a.px ≤ px` (it stops only on `px < a.px`) before it rests,
  and why milestone 1's third part says `px < y.px`.
- **Prove the buy side first.** The sell side and `cancelAsk` are one `exact` each once `inv_limitBuy`,
  `inv_cancelBid` and milestone 5 are done (R19). Proving them directly repeats the whole work.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a list, size varies | `induction asks generalizing n with \| nil => … \| cons a asks ih => …` | R1 |
| make `matchAsks n …` compute | `cases n with \| zero => … \| succ n => …` | R2 |
| close a computed case | `simp [matchAsks]`, `cases n <;> simp [matchAsks]` | R3 |
| unfold one step, do field reads | `simp only [matchAsks]` | R4 |
| split the `if`s | `split_ifs with h1 h2` | R5 |
| sorted `a :: l` → head and tail facts | `rw [List.pairwise_cons] at hs` | R6 |
| "every element of `a :: l`" → head and tail | `rw [List.forall_mem_cons] at hq` | R7 |
| unfold both on the goal | `simp only [List.pairwise_cons, List.forall_mem_cons]` | R6, R7 |
| take `Inv b` or an `∧` apart | `obtain ⟨hb, ha, hbq, haq, hx⟩ := h` | R8 |
| build an `∧`/`∨`/`Inv` | `exact ⟨⟨ha, hs⟩, ⟨hqa, hq⟩, Or.inr ⟨h1, …⟩⟩`, `Or.inl trivial` | R9 |
| chain two `<` | `lt_trans h1 h2` | R10 |
| ℕ/ℤ arithmetic, ℕ subtraction | `omega`, `by omega` | R11 |
| use `ih` or a milestone at your values | `ih (n + 1 - a.qty) hs hq`, `obtain ⟨h1, h2, h3⟩ := insert_wf …` | R12 |
| replace a variable by its value | `subst h2` | R13 |
| sorted after `map` | `List.pairwise_map` | R14 |
| "every element" after `map` | `List.forall_mem_map` | R15 |
| change the relation of a sorted list | `hs.imp (fun h => by omega)` | R16 |
| `0 < n` from `¬n = 0` | `Nat.pos_of_ne_zero h0` | R17 |
| drop the impossible side of an `∨` | `hl.resolve_left h0` | R18 |
| prove the sell side from the buy side | one `exact`: milestone 5 around the buy-side theorem at `-px`, applied to milestone 5 for `b` | R19 |
| one goal per operation | `cases o with \| buy px n => … \| sell px n => … \| …` | R20 |
| membership in a mapped list | `simp only [limitSell, List.mem_map] at hf` | R21 |
| take the witness out | `obtain ⟨g, hg, rfl⟩ := hf` | R22 |
| invariant over `run` | `induction os generalizing b`; in `cons`, `ih` at `exec b o` | R1, R12, R19 |
| start a tactic proof | replace `sorry` with `by` and the tactics | |
| see Lean's error on a FAIL | `./check -v lean H206 \| head -40` (errors come first) | |
