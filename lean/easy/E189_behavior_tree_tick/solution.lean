/- E189 | Ticking a behavior tree | 2 min | nested inductive, mutual structural recursion, decide, rfl, behavior trees, robotics
GOAL
  A behavior tree decides what a robot does now. Ticking a node in a world `w` makes it report a
  `Status`: `success`, `failure` or `running` (not finished yet). Leaves: `cond p` tests a condition,
  `act f` performs an action. Inner nodes: `seq` ticks its children in order while they succeed, `fb`
  (fallback) ticks them in order while they fail, `inv` swaps success and failure. `task` is a pick-up
  tree with a battery check. Predict its status in the two given worlds, then prove both.
  `⟨true, 50⟩ : World` means `atShelf = true`, `battery = 50` (percent).

GUIDE
  Entries R1–R4: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace E189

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

-- BEGIN SPEC
/-- What the robot senses: is it at the shelf, and its battery charge in percent. -/
structure World where
  atShelf : Bool
  battery : Nat

def lowBattery : BT World := .cond (fun w => w.battery < 20)
def recharge : BT World := .act (fun _ => .running)
def grasp : BT World := .act (fun w => if w.atShelf then .success else .running)

/-- Recharge when the battery is low; otherwise grasp the item. -/
def task : BT World := .fb [.seq [lowBattery, recharge], .seq [.inv lowBattery, grasp]]
-- END SPEC

/- SKELETON · task_charged
  1. On paper, with battery 50: what does `lowBattery` report? So what does the first `seq` report,
     and does `fb` go on to the second `seq`? What do the two children of the second `seq` report?
     (To check one of these, ask Lean about that subtree: W2.)
  2. Every value is concrete, so let Lean run the tick:                     R1 or R2
-/
-- BEGIN SPEC
theorem task_charged : tick task ⟨true, 50⟩ = .success :=
-- END SPEC
  by decide

/- SKELETON · task_low_battery
  1. On paper, with battery 10: the robot is at the shelf, so `grasp` would succeed. Which child of
     `fb` stops the fallback before `grasp` is ticked, and with which status?
  2. Let Lean run the tick:                                                 R1 or R2
-/
-- BEGIN SPEC
theorem task_low_battery : tick task ⟨true, 10⟩ = .running :=
-- END SPEC
  by rfl

end E189

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Neither statement has a variable: the tree and the world are both given. Proving it is running it.
H2. `seq` stops at the first status that is not `success`, `fb` at the first that is not `failure`, so
    `running` stops both. `Status` has decidable equality, so evaluation settles the equation (R1);
    evaluating both sides to the same value also works (R2).
H3. Battery 50: `lowBattery` fails, so the first `seq` fails, `fb` moves on, `inv lowBattery` succeeds
    and `grasp` succeeds. Battery 10: `lowBattery` succeeds, `recharge` is running, and `fb` stops there.
    After `:=`, write `by decide`.
-/
