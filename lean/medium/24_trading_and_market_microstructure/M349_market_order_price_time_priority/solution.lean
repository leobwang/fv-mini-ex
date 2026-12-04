/- M349 | A market order consumes the book in price-time priority | 15-20 min | structure records, recursion with a partial-fill case, induction generalizing, cases on ℕ, split_ifs, omega with min and ℕ subtraction, List.IsPrefix, List.Pairwise, helper lemma, mathlib [R59]
GOAL
  The ask side of a book is a list of resting sell orders `Resting` (price `px`, order `id`, lots
  `qty`) in priority order. `sweep n book` executes a market BUY for `n` lots against it and returns
  `(fills, remaining)`. With `depth book` (lots resting) and `filled fills` (lots filled), prove:
  (1) `filled fills = min n (depth book)`; (2) `depth remaining + filled fills = depth book`;
  (3) time priority: the fills' ids are a prefix (`<+:`) of the book's ids; (4) price priority: if
  the book's prices ascend (`List.Pairwise`), no fill is at a price above any remaining order's.
BANNED: grind, try?

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M349

/- MODEL: one market order against the ask side of a limit order book.
  · Prices are integer ticks (`ℤ`) and quantities whole lots (`ℕ`). No floats.
  · The book is the ask side: resting SELL orders, in priority order. Best (lowest) price first,
    and within one price, earlier arrival first. So price-time priority means "consume from the
    head of the list". Time is list position; there is no clock.
  · Sign convention: the modelled agent BUYS `n > 0` lots and pays `px` per lot of each fill (cash
    `-qty * px`, position `+qty`). A fill reports the resting order's `id`, its `px`, and the lots
    taken from it.
  · `sweep` is frozen. It takes the head order whole while the order fits, takes part of the first
    order that does not fit (that order stays at the head with fewer lots), and leaves the rest of
    the book untouched. If the book runs out, the unfilled lots are dropped: a market order never
    rests.
  · Any book is allowed. Orders with 0 lots are allowed too: all four claims still hold. Only (4)
    assumes something, namely that the prices ascend along the book.
-/

-- BEGIN SPEC
/-- A resting order: limit price in ticks, order id, lots still open. -/
structure Resting where
  px : ℤ
  id : ℕ
  qty : ℕ

/-- A fill reported to the buyer: which resting order, at what price, how many lots. -/
structure Fill where
  id : ℕ
  px : ℤ
  qty : ℕ

/-- A market buy for `n` lots against an ask book. Returns `(fills, remaining book)`. -/
def sweep : ℕ → List Resting → List Fill × List Resting
  | 0, bk => ([], bk)
  | _ + 1, [] => ([], [])
  | n + 1, r :: rs =>
      if n + 1 < r.qty then
        ([⟨r.id, r.px, n + 1⟩], { r with qty := r.qty - (n + 1) } :: rs)
      else
        let rest := sweep (n + 1 - r.qty) rs
        (⟨r.id, r.px, r.qty⟩ :: rest.1, rest.2)

/-- Lots resting in a book. -/
def depth : List Resting → ℕ
  | [] => 0
  | r :: rs => r.qty + depth rs

/-- Lots filled. -/
def filled : List Fill → ℕ
  | [] => 0
  | f :: fs => f.qty + filled fs
-- END SPEC

/- SKELETON · filled_eq_min   (replace `sorry` with `by`, then these steps)
  1. Induction on the book, letting the order size `n` vary (the recursive call
     uses `n + 1 - r.qty`):                                                           R1
  2. nil: split `n` into `0` and `n + 1`, then unfold and close in both:               R2, R3
  3. cons r rs ih: split `n`:                                                          R2
     zero: unfold and close                                                            R3
     succ n: unfold one step of `sweep`:                                               R4
       split on the `if`, naming the condition `h`:                                    R5
       h : n + 1 < r.qty (partial fill): unfold `filled`, `depth`, then `omega`:        R4, R6
       h : ¬n + 1 < r.qty (head order filled whole):
         h2 : filled (sweep (n + 1 - r.qty) rs).1 = min (n + 1 - r.qty) (depth rs)     R7
         unfold `filled`, `depth`, then `omega`:                                       R4, R6
  Checkpoint: before `omega` in the whole-fill case the goal is
    r.qty + filled (sweep (n + 1 - r.qty) rs).1 = min (n + 1) (r.qty + depth rs)
  with no `sweep (n + 1) …` and no `if` left.
-/
-- BEGIN SPEC
theorem filled_eq_min (n : ℕ) (book : List Resting) :
    filled (sweep n book).1 = min n (depth book) :=
-- END SPEC
  by
    induction book generalizing n with
    | nil => cases n <;> simp [sweep, filled, depth]
    | cons r rs ih =>
      cases n with
      | zero => simp [sweep, filled]
      | succ n =>
        simp only [sweep]
        split_ifs with h
        · simp only [filled, depth]
          omega
        · -- WHY: `ih` holds for every order size; the tail is swept with `n + 1 - r.qty`.
          have h2 := ih (n + 1 - r.qty)
          simp only [filled, depth]
          omega

/- SKELETON · depth_conserved   (replace `sorry` with `by`, then these steps)
  The same five cases as `filled_eq_min`; only the closing arithmetic changes.
  1. Induction on the book, letting `n` vary:                                          R1
  2. nil: split `n`, unfold and close:                                                 R2, R3
  3. cons r rs ih: split `n`; zero: unfold and close:                                  R2, R3
     succ n: unfold one step of `sweep`, split on the `if`:                            R4, R5
       partial fill: unfold `filled`, `depth`; `omega` handles `r.qty - (n + 1)`
       because `h : n + 1 < r.qty` is in the context:                                  R4, R6
       whole fill: `ih` at `n + 1 - r.qty` as `h2`, unfold, `omega`:                   R7, R4, R6
  Checkpoint: in the partial case, before `omega`, the goal is
    r.qty - (n + 1) + depth rs + (n + 1 + 0) = r.qty + depth rs
-/
-- BEGIN SPEC
theorem depth_conserved (n : ℕ) (book : List Resting) :
    depth (sweep n book).2 + filled (sweep n book).1 = depth book :=
-- END SPEC
  by
    induction book generalizing n with
    | nil => cases n <;> simp [sweep, filled, depth]
    | cons r rs ih =>
      cases n with
      | zero => simp [sweep, filled]
      | succ n =>
        simp only [sweep]
        split_ifs with h
        · -- WHY: `r.qty - (n + 1)` is ℕ subtraction; `omega` needs `h : n + 1 < r.qty` to undo it.
          simp only [filled, depth]
          omega
        · have h2 := ih (n + 1 - r.qty)
          simp only [filled, depth]
          omega

/- SKELETON · time_priority   (replace `sorry` with `by`, then these steps)
  1. Induction on the book, letting `n` vary:                                          R1
  2. nil, and cons with `n = 0`: split `n`, unfold; `simp` closes `[] <+: l`:          R2, R3, R8
  3. cons r rs ih, succ n: unfold one step of `sweep`, split on the `if`:              R4, R5
     partial fill: one fill, taken from the head order; `simp` closes it:              R8
     whole fill: peel the common head `r.id` off both sides:                           R9
       then the goal is `ih` at `n + 1 - r.qty`:                                       R7
  Checkpoint: after step 3's R9 the goal is
    List.map Fill.id (sweep (n + 1 - r.qty) rs).1 <+: List.map Resting.id rs
-/
-- BEGIN SPEC
theorem time_priority (n : ℕ) (book : List Resting) :
    (sweep n book).1.map Fill.id <+: book.map Resting.id :=
-- END SPEC
  by
    induction book generalizing n with
    | nil => cases n <;> simp [sweep]
    | cons r rs ih =>
      cases n with
      | zero => simp [sweep]
      | succ n =>
        simp only [sweep]
        split_ifs with h
        · simp
        · simp only [List.map_cons, List.cons_prefix_cons, true_and]
          exact ih (n + 1 - r.qty)

-- WHY: in the whole-fill case the head fill's price `r.px` must be compared with the book left
-- after sweeping the TAIL, which `ih` says nothing about. This lemma carries a price bound through.
theorem rem_bound (n : ℕ) (book : List Resting) (c : ℤ) (hc : ∀ y ∈ book, c ≤ y.px) :
    ∀ x ∈ (sweep n book).2, c ≤ x.px := by
  induction book generalizing n with
  | nil => cases n <;> simp [sweep]
  | cons r rs ih =>
    cases n with
    | zero =>
      simp only [sweep]
      exact hc
    | succ n =>
      rw [List.forall_mem_cons] at hc
      obtain ⟨hcr, hcrs⟩ := hc
      simp only [sweep]
      split_ifs with h
      · simp only [List.forall_mem_cons]
        exact ⟨hcr, hcrs⟩
      · exact ih (n + 1 - r.qty) hcrs

/- SKELETON · price_priority   (replace `sorry` with `by`, then these steps)
  1. FIRST a helper lemma of your own, above this theorem (outside the spec regions): a lower
     bound on every price in the book is a lower bound on every price left after the sweep.
       theorem rem_bound (n : ℕ) (book : List Resting) (c : ℤ) (hc : ∀ y ∈ book, c ≤ y.px) :
           ∀ x ∈ (sweep n book).2, c ≤ x.px
     Proof: the same induction (R1, R2, R3, R4, R5). In the cons case `hc` is about
     `r :: rs`: split it into `hcr : c ≤ r.px` and `hcrs : ∀ x ∈ rs, c ≤ x.px`.        R10, R11
       zero: unfold; the goal is `hc`                                                   R4
       partial fill: split the goal the same way and give `⟨hcr, hcrs⟩`:                R10, R12
       whole fill: the goal is `ih` at `n + 1 - r.qty`, applied to `hcrs`               R7
  2. price_priority: induction on the book, letting `n` vary:                           R1
     nil: split `n`, unfold, close:                                                    R2, R3
     cons r rs ih: split `hb` into `hr : ∀ a' ∈ rs, r.px ≤ a'.px` and `hrs`:           R13, R11
       zero: unfold and close (there are no fills):                                    R2, R3
       succ n: unfold one step, split on the `if`:                                     R4, R5
         partial fill: one fill at `r.px`; split the goal into
           `r.px ≤ r.px ∧ ∀ x ∈ rs, r.px ≤ x.px` and close it with `le_refl` and `hr`: R14, R12
         whole fill: split the goal into the head fill and the rest:                   R10
           head fill: `rem_bound` at `n + 1 - r.qty`, `rs`, `r.px`, `hr`               R12
           the rest: `ih` at `n + 1 - r.qty`, applied to `hrs`                         R7, R12
  Checkpoint: in the whole-fill case, after R10, the goal is
    (∀ r_1 ∈ (sweep (n + 1 - r.qty) rs).2, r.px ≤ r_1.px) ∧
      ∀ x ∈ (sweep (n + 1 - r.qty) rs).1, ∀ r_1 ∈ (sweep (n + 1 - r.qty) rs).2, x.px ≤ r_1.px
-/
-- BEGIN SPEC
theorem price_priority (n : ℕ) (book : List Resting)
    (hb : book.Pairwise (fun a b => a.px ≤ b.px)) :
    ∀ f ∈ (sweep n book).1, ∀ r ∈ (sweep n book).2, f.px ≤ r.px :=
-- END SPEC
  by
    induction book generalizing n with
    | nil => cases n <;> simp [sweep]
    | cons r rs ih =>
      rw [List.pairwise_cons] at hb
      obtain ⟨hr, hrs⟩ := hb
      cases n with
      | zero => simp [sweep]
      | succ n =>
        simp only [sweep]
        split_ifs with h
        · simp only [List.forall_mem_singleton, List.forall_mem_cons]
          exact ⟨le_refl r.px, hr⟩
        · simp only [List.forall_mem_cons]
          exact ⟨rem_bound (n + 1 - r.qty) rs r.px hr, ih (n + 1 - r.qty) hrs⟩

end M349

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `sweep` recurses on the book and passes a SMALLER order size `n + 1 - r.qty` to the tail. So
    induct on the book `generalizing n` (R1), and split `n` into `0` and `n + 1` (R2) in every
    case, because `sweep n …` does not unfold while `n` is a variable.
H2. In the `n + 1` case, `simp only [sweep]` (R4) leaves an `if`; `split_ifs with h` (R5) gives the
    partial-fill and the whole-fill goal. The arithmetic goals have `min` and ℕ subtraction: put
    `ih (n + 1 - r.qty)` in the context (R7) and let `omega` (R6) use it with `h`. For the
    prefix: `List.cons_prefix_cons` (R9). For prices: `List.pairwise_cons` (R13) and
    `List.forall_mem_cons` (R10), plus the helper `rem_bound` from the skeleton.
H3. Whole-fill case of (1): `have h2 := ih (n + 1 - r.qty)`, `simp only [filled, depth]`, `omega`.
    Of (3): `simp only [List.map_cons, List.cons_prefix_cons, true_and]; exact ih (n + 1 - r.qty)`.
    Of (4): `simp only [List.forall_mem_cons]`, then
    `exact ⟨rem_bound (n + 1 - r.qty) rs r.px hr, ih (n + 1 - r.qty) hrs⟩`.
    nil cases: `cases n <;> simp [sweep, filled, depth]`.
-/
