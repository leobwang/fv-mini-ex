/- M392 | Behavior-tree algebra: flattening, De Morgan, and a fallback that cannot fail | 15 min | List induction, mutual recursion, cases h : e, match, simp only at, behavior trees, robotics
GOAL
  A behavior tree decides what a robot does now. Ticking a node in a world `w` makes it report a
  `Status`: `success`, `failure` or `running` (not finished yet). Leaves: `cond p` tests a condition,
  `act f` performs an action. Inner nodes: `seq` ticks its children in order while they succeed, `fb`
  (fallback) ticks them in order while they fail, `inv` swaps success and failure. Prove three laws,
  for child lists of any length:
    1. splitting a `seq` into two nested `seq`s changes nothing;
    2. De Morgan: inverting a `seq` is the same as a `fb` of the inverted children;
    3. a `fb` whose last child never fails, in any world, never fails.
BANNED: aesop, grind, try?

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M392

-- BEGIN SPEC
/-- What a node reports to its parent when it is ticked. -/
inductive Status where
  | success | failure | running
  deriving DecidableEq, Repr

/-- Swap success and failure; a running node stays running. -/
def Status.invert : Status → Status
  | .success => .failure
  | .failure => .success
  | .running => .running

/-- Behavior trees over a world type `W`: two kinds of leaf and three kinds of inner node. -/
inductive BT (W : Type) where
  | cond (p : W → Bool)
  | act (f : W → Status)
  | seq (children : List (BT W))
  | fb (children : List (BT W))
  | inv (child : BT W)

mutual
/-- Tick a tree once in the world `w`. Nothing is remembered between ticks. -/
def tick {W : Type} : BT W → W → Status
  | .cond p, w => if p w then .success else .failure
  | .act f, w => f w
  | .seq l, w => tickSeq l w
  | .fb l, w => tickFb l w
  | .inv t, w => (tick t w).invert
/-- Sequence: the first child status that is not `success`; `success` if there is none. -/
def tickSeq {W : Type} : List (BT W) → W → Status
  | [], _ => .success
  | t :: l, w =>
    match tick t w with
    | .success => tickSeq l w
    | s => s
/-- Fallback: the first child status that is not `failure`; `failure` if there is none. -/
def tickFb {W : Type} : List (BT W) → W → Status
  | [], _ => .failure
  | t :: l, w =>
    match tick t w with
    | .failure => tickFb l w
    | s => s
end
-- END SPEC

/- SKELETON · seq_append
  1. Induction on `l₁`; `l₂` and `w` stay fixed:                            R1
  2. Empty list. Compute both sides:                                       R2, R5, R6
       ⊢ tickSeq l₂ w = match tickSeq l₂ w with
                        | Status.success => Status.success
                        | s => s
     Every branch gives back the status that was matched. Split on it:      R8, then R9
  3. List `t :: l₁`. Compute in `ih` and in the goal, in one step:          R3, R5, R6 with R7
       ih : tickSeq (l₁ ++ l₂) w = match tickSeq l₁ w with …
       the goal has `match tick t w with …` on both sides
  4. Split on the status of the first child, `tick t w`:                    R8
       success          → both sides go on to the rest of the list          R11 with `ih`
       failure, running → both sides have stopped with that status          R9
-/
-- BEGIN SPEC
/-- A sequence can be split into two nested sequences at any point. -/
theorem seq_append {W : Type} (l₁ l₂ : List (BT W)) (w : W) :
    tick (.seq (l₁ ++ l₂)) w = tick (.seq [.seq l₁, .seq l₂]) w :=
-- END SPEC
  by
    induction l₁ with
    | nil =>
      simp only [List.nil_append, tick, tickSeq]
      cases tickSeq l₂ w <;> rfl
    | cons t l₁ ih =>
      simp only [List.cons_append, tick, tickSeq] at ih ⊢
      cases tick t w with
      | success => exact ih
      | failure => rfl
      | running => rfl

/- SKELETON · inv_seq
  1. Induction on `l`:                                                     R1
  2. Empty list: both sides compute to `failure`:                          R9
  3. List `t :: l`. Compute in `ih` and in the goal, in one step:           R4, R5, R6 with R7
       ih : (tickSeq l w).invert = tickFb (List.map BT.inv l) w
       ⊢ (match tick t w with | Status.success => tickSeq l w | s => s).invert =
           match (tick t w).invert with
           | Status.failure => tickFb (List.map BT.inv l) w
           | s => s
  4. Split on `tick t w`. On paper first: in which of the three cases does the `seq` on the left go
     on, and does the `fb` on the right go on in the same case?             R8
       it goes on → R11 with `ih`          it stops → R9
-/
-- BEGIN SPEC
/-- De Morgan: an inverted sequence is the fallback of the inverted children. -/
theorem inv_seq {W : Type} (l : List (BT W)) (w : W) :
    tick (.inv (.seq l)) w = tick (.fb (l.map .inv)) w :=
-- END SPEC
  by
    induction l with
    | nil => rfl
    | cons t l ih =>
      simp only [List.map_cons, tick, tickSeq, tickFb] at ih ⊢
      cases tick t w with
      | success => exact ih
      | failure => rfl
      | running => rfl

/- SKELETON · fb_never_fails
  1. Induction on `l`; the last child `t` and `w` stay fixed:               R1
  2. Empty list: `t` is the only child. Compute:                           R2, R5, R6
       ⊢ (match tick t w with | Status.failure => Status.failure | s => s) ≠ Status.failure
     Split on `tick t w`, and keep the equation `h`:                        R8
       failure          → `h` contradicts `ht` at this world                R12
       success, running → two different statuses                           R10
  3. List `s :: l`. Compute in `ih` and in the goal, in one step:           R3, R5, R6 with R7
       ih : tickFb (l ++ [t]) w ≠ Status.failure
  4. Split on `tick s w`:                                                  R8
       the `fb` goes on → R11 with `ih`    it stops → R10
-/
-- BEGIN SPEC
/-- A fallback that ends in a recovery `t` that never fails, never fails. -/
theorem fb_never_fails {W : Type} (l : List (BT W)) (t : BT W)
    (ht : ∀ w, tick t w ≠ .failure) (w : W) : tick (.fb (l ++ [t])) w ≠ .failure :=
-- END SPEC
  by
    induction l with
    | nil =>
      simp only [List.nil_append, tick, tickFb]
      -- WHY `h :`: the failure case needs the equation to contradict `ht`.
      cases h : tick t w with
      | failure => exact absurd h (ht w)
      | success => simp
      | running => simp
    | cons s l ih =>
      simp only [List.cons_append, tick, tickFb] at ih ⊢
      cases tick s w with
      | failure => exact ih
      | success => simp
      | running => simp

end M392

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `tickSeq` and `tickFb` walk through a list, so each proof is an induction on that list. What a node
    does next depends only on the status of the first child: split on that status, not on the tree.
H2. Compute with `simp only` and the names `tick`, `tickSeq`, `tickFb` (R5, R6). Doing it in `ih` too (R7) is
    optional: it shows that the goal and `ih` match. Then `cases h : tick t w` (R8). In the one case where the node goes on to the next child, the goal is `ih`
    after computation (R11). In the other two it has stopped: `rfl` (R9) for `=`, `simp` (R10) for `≠`.
H3. The `cons` case of `seq_append`:
      `simp only [List.cons_append, tick, tickSeq] at ih ⊢`, then `cases h : tick t w`, then
      `exact ih` for `success` and `rfl` for `failure` and `running`.
    `inv_seq` is the same with `List.map_cons` and `tickFb` added. In `fb_never_fails`, `failure` is the
    case that goes on, and the empty list needs `exact absurd h (ht w)`.
-/
