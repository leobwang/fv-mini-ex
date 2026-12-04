/- M348 | Market-maker PnL = spread capture + inventory mark-to-market | 10-15 min | structure state, List.foldl, induction generalizing, have with a stated type, linarith, mathlib
GOAL
  A market maker (MM) holds cash `cash` and signed inventory `inv`, marked at the mid price `mid`, so
  its wealth is `cash + inv * mid`. Each event moves the mid, then fills the MM for `qty` lots at `px`.
  Prove that over any event list the wealth change splits exactly into spread capture
  (`qty * (mid - px)` per fill) plus inventory PnL (old inventory times each mid move), and that if
  every fill is at the mid the wealth change is the inventory PnL alone.

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M348

/- MODEL: one market maker's account, event by event.
  · Prices are integer ticks and quantities integer lots, all in `ℤ`. No floats.
  · The mid is on the tick grid too. A one-tick spread (bid 100, ask 101) has mid 100.5: to model
    it, count prices in half-ticks (bid 200, ask 202, mid 201).
  · Sign convention: `qty > 0` means the MM BUYS `qty` lots: cash changes by `-qty * px` and
    inventory by `+qty`. `qty < 0` is a sell. `qty = 0` is a pure mid move.
  · Time is the position in the event list. Events are applied strictly in list order (`List.foldl`).
  · Fills are adversarial: ANY event list is allowed (any mids, quantities and prices).
  · Wealth is marked to market at the latest mid. The state remembers that mid.
-/

-- BEGIN SPEC
/-- One event: the mid moves to `mid`, then the MM trades signed `qty` lots at price `px`. -/
structure Step where
  mid : ℤ
  qty : ℤ
  px : ℤ

/-- The MM's account: cash, signed inventory, and the mid it is marked at. -/
structure St where
  cash : ℤ
  inv : ℤ
  mid : ℤ

/-- Apply one event. -/
def exec (s : St) (e : Step) : St :=
  ⟨s.cash - e.qty * e.px, s.inv + e.qty, e.mid⟩

/-- Apply the events in list order. -/
def run (s : St) (es : List Step) : St := es.foldl exec s

/-- Mark-to-market wealth. -/
def wealth (s : St) : ℤ := s.cash + s.inv * s.mid

/-- Spread capture: what each fill earns against the mid at that moment. -/
def spreadCapture : List Step → ℤ
  | [] => 0
  | e :: es => e.qty * (e.mid - e.px) + spreadCapture es

/-- Inventory PnL: the inventory held before each event times that event's mid move.
  `inv` is the inventory and `m` the mid before the first event. -/
def inventoryPnl (inv m : ℤ) : List Step → ℤ
  | [] => 0
  | e :: es => inv * (e.mid - m) + inventoryPnl (inv + e.qty) e.mid es
-- END SPEC

/- SKELETON · pnl_decomposition   (replace `sorry` with `by`, then these steps)
  1. Induction on the event list, letting the start state vary:                        R1
  2. nil: unfold `run` and both sums at `[]`, and `x - x` becomes `0`:                  R2
  3. cons e es ih:
     a. the one-step identity, as a `have`:
          h1 : wealth (exec s e) - wealth s = e.qty * (e.mid - e.px) + s.inv * (e.mid - s.mid)
        proof: unfold `wealth` and `exec`, the field reads of the new state reduce,     R3
        then `ring`
     b. `ih` at the new state `exec s e`, with the type WRITTEN OUT so that its
        inventory and mid read `s.inv + e.qty` and `e.mid`:                            R4
     c. unfold one step of `run` and the cons clauses of both sums, in `h2` and in
        the goal at once:                                                               R5, R6
     d. the goal is now `h1 + h2` (linear in the atoms):                                R7
-/
-- BEGIN SPEC
theorem pnl_decomposition (s : St) (es : List Step) :
    wealth (run s es) - wealth s = spreadCapture es + inventoryPnl s.inv s.mid es :=
-- END SPEC
  by
    induction es generalizing s with
    | nil => simp [run, spreadCapture, inventoryPnl]
    | cons e es ih =>
      have h1 : wealth (exec s e) - wealth s = e.qty * (e.mid - e.px) + s.inv * (e.mid - s.mid) := by
        simp only [wealth, exec]
        ring
      -- WHY: `ih (exec s e)` alone mentions `(exec s e).inv`, which `linarith` cannot match with
      -- the goal's `s.inv + e.qty`. The stated type is accepted because the two unfold to the same.
      -- (Unfolding `exec` and `wealth` in `h2` and the goal together also works, without `h1`.)
      have h2 : wealth (run (exec s e) es) - wealth (exec s e)
          = spreadCapture es + inventoryPnl (s.inv + e.qty) e.mid es := ih (exec s e)
      simp only [run, List.foldl_cons, spreadCapture, inventoryPnl] at h2 ⊢
      linarith

/- SKELETON · pnl_fills_at_mid   (replace `sorry` with `by`, then these steps)
  1. A `have hz : spreadCapture es = 0`, proved by induction on `es`:                   R8
     nil: by definition                                                                 rfl
     cons e es ih: split the hypothesis about `e :: es` into one about `e` and one
       about `es`:                                                                      R9, R10
       unfold the cons clause, substitute `e.px = e.mid`, clean up `0`s, use `ih`:      R11
  2. Rewrite with `pnl_decomposition`, then `hz`, then `0 + x`:                         R12, R11
-/
-- BEGIN SPEC
theorem pnl_fills_at_mid (s : St) (es : List Step) (h : ∀ e ∈ es, e.px = e.mid) :
    wealth (run s es) - wealth s = inventoryPnl s.inv s.mid es :=
-- END SPEC
  by
    have hz : spreadCapture es = 0 := by
      induction es with
      | nil => rfl
      | cons e es ih =>
        rw [List.forall_mem_cons] at h
        obtain ⟨he, hes⟩ := h
        simp only [spreadCapture, he, sub_self, mul_zero, ih hes, add_zero]
    rw [pnl_decomposition, hz, zero_add]

end M348

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The induction hypothesis is about a run that STARTS at `exec s e`, not at `s`. So induct with
    `generalizing s`, and in the cons case connect `wealth s` to `wealth (exec s e)` with a one-step
    identity (R3): the change is the fill's spread capture plus the old inventory times the mid move.
H2. `linarith` compares atoms as written: it sees `inventoryPnl (exec s e).inv (exec s e).mid es`
    and `inventoryPnl (s.inv + e.qty) e.mid es` as two different numbers. State `ih (exec s e)` with
    the second form (R4); Lean accepts it because the two are equal by unfolding `exec`.
H3. cons case: `have h2 : wealth (run (exec s e) es) - wealth (exec s e) = spreadCapture es +
    inventoryPnl (s.inv + e.qty) e.mid es := ih (exec s e)`, then
    `simp only [run, List.foldl_cons, spreadCapture, inventoryPnl] at h2 ⊢` and `linarith`.
    Corollary: `rw [List.forall_mem_cons] at h; obtain ⟨he, hes⟩ := h`, then
    `simp only [spreadCapture, he, sub_self, mul_zero, ih hes, add_zero]`.
-/
