/- M349 | A market order consumes the book in price-time priority | 15-20 min | structure records, recursion with a partial-fill case, induction generalizing, cases on ℕ, split_ifs, omega with min and ℕ subtraction, List.IsPrefix, List.dropLast, by_cases, List.Pairwise, using a given lemma, mathlib [R59]
GOAL
  The ask side of a book is a list of resting sell orders `Resting` (price `px`, order `id`, lots
  `qty`) in priority order. `sweep n book` executes a market BUY for `n` lots against it and returns
  `(fills, remaining)`. With `depth book` (lots resting) and `filled fills` (lots filled), prove:
  (1) `filled fills = min n (depth book)` and `depth remaining + filled fills = depth book`;
  (2) time priority: the fills' ids are a prefix (`<+:`) of the book's ids, and every fill but the
  last (`List.dropLast`) took its order's whole `qty`; (3) price priority: if the book's prices
  ascend (`List.Pairwise`), no fill is at a price above any remaining order's.
BANNED: grind, try?

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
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
  · Sign convention: the modelled agent BUYS `n` lots and pays `px` per lot of each fill (cash
    `-qty * px`, position `+qty`). A fill reports the resting order's `id`, its `px`, and the lots
    taken from it. `n = 0` is allowed: no fills, and the book is returned unchanged.
  · `sweep` is frozen. It takes the head order whole while the order fits, takes part of the first
    order that does not fit (that order stays at the head with fewer lots), and leaves the rest of
    the book untouched. If the book runs out, the unfilled lots are dropped: a market order never
    rests.
  · Any book is allowed, including orders with 0 lots. Such an order always "fits", so `sweep`
    consumes it and reports a 0-lot fill for it (`sweep 5 [⟨100, 1, 0⟩]` has the fill
    `⟨1, 100, 0⟩`). All three claims still hold. Only (3) assumes something about the book: its
    prices ascend.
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

/- SKELETON · quantities   (replace `sorry` with `by`, then these steps)
  1. Induction on the book, letting the order size `n` vary (the recursive call
     uses `n + 1 - r.qty`):                                                           R1
  2. nil: split `n` into `0` and `n + 1`, then unfold and close in both:               R2, R3
  3. cons r rs ih: split `n`:                                                          R2
     zero: unfold and close                                                            R3
     succ n: unfold one step of `sweep`:                                               R4
       split on the `if`, naming the condition `h`:                                    R5
       h : n + 1 < r.qty (partial fill): unfold `filled`, `depth`, then `omega` proves
         both halves of the `∧` (it needs `h` for `r.qty - (n + 1)`):                  R4, R6
       h : ¬n + 1 < r.qty (head order filled whole):
         h2 : filled (sweep (n + 1 - r.qty) rs).1 = min (n + 1 - r.qty) (depth rs) ∧
              depth (sweep (n + 1 - r.qty) rs).2 + filled (sweep (n + 1 - r.qty) rs).1
                = depth rs                                                             R7
         unfold `filled`, `depth`, then `omega`:                                       R4, R6
  Checkpoint: before `omega` in the whole-fill case the goal is
    r.qty + filled (sweep (n + 1 - r.qty) rs).1 = min (n + 1) (r.qty + depth rs) ∧
      depth (sweep (n + 1 - r.qty) rs).2 + (r.qty + filled (sweep (n + 1 - r.qty) rs).1) =
        r.qty + depth rs
  with no `sweep (n + 1) …` and no `if` left.
-/
-- BEGIN SPEC
theorem quantities (n : ℕ) (book : List Resting) :
    filled (sweep n book).1 = min n (depth book) ∧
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
        · -- WHY: `ih` holds for every order size; the tail is swept with `n + 1 - r.qty`.
          have h2 := ih (n + 1 - r.qty)
          simp only [filled, depth]
          omega

/- SKELETON · time_priority   (replace `sorry` with `by`, then these steps)
  1. Induction on the book, letting `n` vary:                                          R1
  2. nil, and cons with `n = 0`: split `n`, unfold; `simp` closes both prefixes:       R2, R3, R8
  3. cons r rs ih, succ n: unfold one step of `sweep`, split on the `if`:              R4, R5
     partial fill: one fill, taken from the head order, and `[f].dropLast = []`;
       `simp` closes both prefixes:                                                    R8
     whole fill: put `ih` at `n + 1 - r.qty` in the context and split it into
       `h1` (the ids) and `h2` (the whole fills):                                      R7, R10
       is the tail's fill list empty? Split on
         h3 : (sweep (n + 1 - r.qty) rs).1 = []                                        R11
       h3: rewrite with it; one fill is left, and `simp` closes both prefixes:          rw [h3], R8
       ¬h3: `dropLast` of the fill list keeps its head (R12); peel the common heads
         off all four lists (R9); close with `h1` and `h2`:                            R12, R9, R13
  Checkpoint: in the ¬h3 case, after R9, the goal is
    List.map Fill.id (sweep (n + 1 - r.qty) rs).1 <+: List.map Resting.id rs ∧
      List.map (fun f => (f.id, f.qty)) (sweep (n + 1 - r.qty) rs).1.dropLast <+:
        List.map (fun r => (r.id, r.qty)) rs
-/
-- BEGIN SPEC
theorem time_priority (n : ℕ) (book : List Resting) :
    (sweep n book).1.map Fill.id <+: book.map Resting.id ∧
      (sweep n book).1.dropLast.map (fun f => (f.id, f.qty)) <+:
        book.map (fun r => (r.id, r.qty)) :=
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
        · obtain ⟨h1, h2⟩ := ih (n + 1 - r.qty)
          -- WHY: `(f :: l).dropLast` is `f :: l.dropLast` only when `l ≠ []`; for `l = []` it is `[]`.
          by_cases h3 : (sweep (n + 1 - r.qty) rs).1 = []
          · rw [h3]
            simp
          · rw [List.dropLast_cons_of_ne_nil h3]
            simp only [List.map_cons, List.cons_prefix_cons, true_and]
            exact ⟨h1, h2⟩

/-- GIVEN (proved for you; use it in `price_priority`). A lower bound on every price in the book
is a lower bound on every price left after the sweep. Its proof is the induction of guide W3. -/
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
  1. Induction on the book, letting `n` vary:                                          R1
  2. nil: split `n`, unfold, close:                                                    R2, R3
  3. cons r rs ih: split `hb` into `hr : ∀ a' ∈ rs, r.px ≤ a'.px` and `hrs`
     (before splitting `n`):                                                           R14, R10
     zero: unfold and close (there are no fills):                                      R2, R3
     succ n: unfold one step, split on the `if`:                                       R4, R5
       partial fill: one fill at `r.px`; split the goal into
         `r.px ≤ r.px ∧ ∀ x ∈ rs, r.px ≤ x.px`                                         R16, R15
         and close it with `le_refl r.px` and `hr`:                                    R13
       whole fill: split the goal into the head fill and the rest:                     R15
         head fill: the given `rem_bound` at `n + 1 - r.qty`, `rs`, `r.px`, `hr`;
         the rest: `ih` at `n + 1 - r.qty`, applied to `hrs`:                          R13, R7
  Checkpoint: in the whole-fill case, after R15, the goal is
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
        · -- WHY: `ih` says nothing about the head fill `r.px`; `rem_bound` carries `hr` through the tail.
          simp only [List.forall_mem_cons]
          exact ⟨rem_bound (n + 1 - r.qty) rs r.px hr, ih (n + 1 - r.qty) hrs⟩

end M349

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `sweep` recurses on the book and passes a SMALLER order size `n + 1 - r.qty` to the tail. So
    induct on the book `generalizing n` (R1), and split `n` into `0` and `n + 1` (R2) in every
    case, because `sweep n …` does not unfold while `n` is a variable.
H2. In the `n + 1` case, `simp only [sweep]` (R4) leaves an `if`; `split_ifs with h` (R5) gives the
    partial-fill and the whole-fill goal. The arithmetic goals have `min` and ℕ subtraction: put
    `ih (n + 1 - r.qty)` in the context (R7) and let `omega` (R6) use it with `h`. For the
    prefixes: `by_cases` on the tail's fills being `[]` (R11), `List.dropLast_cons_of_ne_nil`
    (R12), `List.cons_prefix_cons` (R9). For prices: `List.pairwise_cons` (R14),
    `List.forall_mem_cons` (R15), and the given `rem_bound`.
H3. Whole-fill case of (1): `have h2 := ih (n + 1 - r.qty)`, `simp only [filled, depth]`, `omega`.
    Of (2): `obtain ⟨h1, h2⟩ := ih (n + 1 - r.qty)`, `by_cases h3 : (sweep (n + 1 - r.qty) rs).1 = []`;
    then `rw [h3]; simp`, or `rw [List.dropLast_cons_of_ne_nil h3]`,
    `simp only [List.map_cons, List.cons_prefix_cons, true_and]`, `exact ⟨h1, h2⟩`.
    Of (3): `simp only [List.forall_mem_cons]`, then
    `exact ⟨rem_bound (n + 1 - r.qty) rs r.px hr, ih (n + 1 - r.qty) hrs⟩`.
    nil cases: `cases n <;> simp [sweep, filled, depth]`.
-/
