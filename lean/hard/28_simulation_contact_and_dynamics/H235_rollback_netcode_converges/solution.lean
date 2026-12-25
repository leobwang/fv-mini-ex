/- H235 | Rollback netcode agrees with the authoritative simulation | 1-1.5 h | rollback netcode, prediction, state machine, inductive reachability, finding an inductive invariant, recursive predicate on lists, List.getLast?, induction generalizing, split, structure, mathlib [R67]
GOAL
  Two players run the same deterministic game: `step s x y` is the next state after state `s`, when the
  local player's input is `x` and the remote player's input is `y`. Remote inputs arrive late. The client
  (the local player's program) does not wait. It predicts the missing inputs, shows the result, and
  repairs it when a true input arrives and the prediction was wrong (a rollback).
  `s0` is the start state, and `loc k` and `rem k` are the true inputs of frame `k`.
  `auth step s0 loc rem k` is the authoritative state: the state at frame `k` when every step from `s0`
  on uses the true inputs. `a0` is the client's first prediction, made before any remote input is known;
  it can be any input. A frame is confirmed when the client has received and processed its true remote
  input. `c.hist` lists the steps that the client has made for later frames, which are unconfirmed.
  Prove for every client state `c` that can occur:
  · the saved state `c.base` (the snapshot) is the authoritative state at frame `c.conf`, the first frame
    that is not confirmed; and if `c.hist` is empty, so is the state on the screen, `c.cur`;
  · if every prediction in `c.hist` is right, `c.cur` is the authoritative state at frame `c.now`, the
    frame of the state on the screen.
  So the client agrees whenever nothing is unconfirmed or every guess was right. That this ever happens (that the
  missing inputs arrive) is not claimed.
  You also find the inductive invariant `Inv` (a property that every action keeps) that proves this.

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H235

/- MODEL: the client of one of two players.
  · FRAMES: frame 0 is the start state `s0`. The step with the inputs of frame `k` leads from the state
    at frame `k` to the state at frame `k + 1`.
  · CLIENT STATE `c`: the frames before `c.conf` are confirmed. `c.base` is the state saved at
    frame `c.conf`, the snapshot. `c.hist` has one entry for each later step the client has already made:
    the remote input it used (a guess) and the state after the step. `c.cur` is the last of these states
    (`c.base` if there is none), and `c.now` is its frame.
    `c.lastRem` is the prediction for the next step. At the start it is `a0`, and nothing is confirmed.
  · ACTIONS, in any order: `advance` makes one step with the predicted remote input `c.lastRem`.
    `receive` takes the true remote input of frame `c.conf`. If the client guessed it, the oldest entry
    is confirmed and its state is the new snapshot. If not, the client goes back to the snapshot, makes
    that step with the true input, and `replay` makes all later steps again. In both cases the received
    input becomes the next prediction. If `hist` is empty, the client has not made the step of frame
    `c.conf` yet. Then `receive` changes nothing: the input is ignored, and the frame stays unconfirmed
    until the input arrives again.
  · NOT MODELLED: storing a remote input that arrives before the client has made the step of its frame,
    remote inputs that are lost or out of order, input delay, a limit on the number of unconfirmed
    frames, checksums. The theorems do not say that an input ever arrives.
-/

-- BEGIN SPEC
/-- The authoritative state at frame `k`: every step uses both players' true inputs. -/
def auth {S A : Type} (step : S → A → A → S) (s0 : S) (loc rem : ℕ → A) : ℕ → S
  | 0 => s0
  | k + 1 => step (auth step s0 loc rem k) (loc k) (rem k)

/-- The state of the client. -/
structure NC (S A : Type) where
  conf : ℕ               -- the true remote inputs of frames `0, …, conf - 1` have arrived
  base : S               -- the snapshot: the saved state at frame `conf`
  hist : List (A × S)    -- per unconfirmed frame: the remote input used, the resulting state
  lastRem : A            -- the prediction for the next remote input

/-- The state on the screen: the last state in `hist`, or the snapshot if `hist` is empty. -/
def NC.cur {S A : Type} (c : NC S A) : S :=
  match c.hist.getLast? with
  | none => c.base
  | some p => p.2

/-- The frame of the state on the screen. -/
def NC.now {S A : Type} (c : NC S A) : ℕ := c.conf + c.hist.length

/-- Simulate one more frame, with the prediction as the remote input. -/
def advance {S A : Type} (step : S → A → A → S) (loc : ℕ → A) (c : NC S A) : NC S A :=
  { c with hist := c.hist ++ [(c.lastRem, step c.cur (loc c.now) c.lastRem)] }

/-- Simulate `n` frames from state `s` at frame `k`, with `a` as the remote input of each.
Returns one entry per frame, as in `NC.hist`. -/
def replay {S A : Type} (step : S → A → A → S) (loc : ℕ → A) (a : A) :
    S → ℕ → ℕ → List (A × S)
  | _, _, 0 => []
  | s, k, n + 1 => (a, step s (loc k) a) :: replay step loc a (step s (loc k) a) (k + 1) n

/-- The true remote input `a` of frame `conf` arrives. If `a` was the prediction, confirm the frame.
If not, roll back to the snapshot and simulate all unconfirmed frames again. If `hist` is empty,
ignore the input. -/
def receive {S A : Type} [DecidableEq A] (step : S → A → A → S) (loc : ℕ → A) (a : A)
    (c : NC S A) : NC S A :=
  match c.hist with
  | [] => c
  | p :: l =>
    if p.1 = a then ⟨c.conf + 1, p.2, l, a⟩
    else
      ⟨c.conf + 1, step c.base (loc c.conf) a,
        replay step loc a (step c.base (loc c.conf) a) (c.conf + 1) l.length, a⟩

/-- The client states that can occur when `loc` and `rem` are the true inputs. -/
inductive Reach {S A : Type} [DecidableEq A] (step : S → A → A → S) (s0 : S) (a0 : A)
    (loc rem : ℕ → A) : NC S A → Prop
  | init : Reach step s0 a0 loc rem ⟨0, s0, [], a0⟩
  | advance (c : NC S A) (h : Reach step s0 a0 loc rem c) :
      Reach step s0 a0 loc rem (advance step loc c)
  | receive (c : NC S A) (h : Reach step s0 a0 loc rem c) :
      Reach step s0 a0 loc rem (receive step loc (rem c.conf) c)
-- END SPEC

/- SKELETON · Chain   (milestone 1: what a correct history is; replace `sorry`)
  `Chain step loc s k l`: the list `l` is a history that starts from state `s` at frame `k`. Every state
  in it comes from the state before it by one `step`, with the right local input and with the remote
  input that is written in the SAME entry. It does not say that this remote input is the true one.
  Write a recursion on `l`, `match l with | [] => … | p :: l => …`, like the guide's `Up`. For `p :: l`:
  what must hold for `p`, and from which state and which frame does the rest start?
-/
-- MILESTONE (optional: change or delete)
def Chain {S A : Type} (step : S → A → A → S) (loc : ℕ → A) (s : S) (k : ℕ)
    (l : List (A × S)) : Prop :=
  match l with
  | [] => True
  | p :: l => p.2 = step s (loc k) p.1 ∧ Chain step loc p.2 (k + 1) l

/- SKELETON · Inv   (milestone 2: the inductive invariant; replace `sorry` by `… ∧ …`)
  It must hold at the start, survive `advance` and `receive`, and imply both theorems. The first theorem
  alone does not survive `receive` when the guess was right: a state of `hist` becomes the snapshot, and
  the theorem says nothing about the states in `hist` (W1 shows the same problem on the guide's toy).
  Two conjuncts with these roles work, in this order:
    · the snapshot is right;
    · the history is a `Chain`. From which state, and from which frame?
  `hist` may contain wrong guesses, so do not claim that its states are authoritative.
-/
-- MILESTONE (optional: change or delete; inv_advance, inv_receive and inv_correct use Inv)
def Inv {S A : Type} (step : S → A → A → S) (s0 : S) (loc rem : ℕ → A) (c : NC S A) : Prop :=
  c.base = auth step s0 loc rem c.conf ∧ Chain step loc c.base c.conf c.hist

theorem cur_cons {S A : Type} (k : ℕ) (s : S) (p : A × S) (l : List (A × S)) (a : A) :
    (NC.mk k s (p :: l) a).cur = (NC.mk (k + 1) p.2 l a).cur := by
  simp only [NC.cur]
  rw [List.getLast?_cons]
  cases l.getLast? with
  | none => rfl
  | some q => rfl

theorem chain_snoc {S A : Type} (step : S → A → A → S) (loc : ℕ → A) (a : A)
    (l : List (A × S)) (s : S) (k : ℕ) (h : Chain step loc s k l) :
    Chain step loc s k (l ++ [(a, step (NC.mk k s l a).cur (loc (k + l.length)) a)]) := by
  -- WHY: `Chain` calls itself with another state and frame, so the IH must hold for all of them.
  induction l generalizing s k with
  | nil => exact ⟨rfl, trivial⟩
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, ?_⟩
    rw [cur_cons, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact ih p.2 (k + 1) h2

/- SKELETON · inv_advance   (milestone 3: `advance` keeps `Inv`)
  1. Above this theorem, state your own lemma `cur_cons` about `cur` for a non-empty history: the client
     `⟨k, s, p :: l, a⟩` shows the same state as a client with history `l` and another snapshot. Which
     snapshot? Give that client the frame number `k + 1`: `cur` does not look at the number, but
     milestone 5 rewrites with this lemma, and there the IH speaks about frame `conf + 1`.
       unfold `cur`                                                                           R6
       the last element of `p :: l`, then its two cases; each case is `rfl`             R15, R10
  2. State a second lemma `chain_snoc`: a `Chain` stays one when one more step is appended. The new
     entry is the one that `advance` makes for the client `⟨k, s, l, a⟩`:
       `(a, step (NC.mk k s l a).cur (loc (k + l.length)) a)`
     Induction on `l`, for every `s` and `k`                                                 R12
       empty history: both sides compute                                                      R5
       `p :: l`: take the hypothesis apart, keep its first half                            R2, R5
         CHECKPOINT (the two `…` are the state and the frame that your `Chain` gives to the rest)
         ⊢ Chain step loc … …
             (l.append [(a, step { conf := k, base := s, hist := p :: l, lastRem := a }.cur
               (loc (k + (p :: l).length)) a)])
         (`l.append [x]` is `l ++ [x]`.)
       step 1, then make the frame number `k + 1 + l.length`                     R16, R17 (twice)
       the IH, at the state and the frame from which `l` starts                              R14
  3. In the theorem: the snapshot does not change, and the new history is step 2           R2, R5
-/
-- MILESTONE (optional: change or delete)
theorem inv_advance {S A : Type} {step : S → A → A → S} {s0 : S} {loc rem : ℕ → A} {c : NC S A}
    (h : Inv step s0 loc rem c) : Inv step s0 loc rem (advance step loc c) := by
  obtain ⟨hb, hc⟩ := h
  exact ⟨hb, chain_snoc step loc c.lastRem c.hist c.base c.conf hc⟩

theorem chain_replay {S A : Type} (step : S → A → A → S) (loc : ℕ → A) (a : A)
    (n : ℕ) (s : S) (k : ℕ) : Chain step loc s k (replay step loc a s k n) := by
  induction n generalizing s k with
  | zero => trivial
  | succ n ih => exact ⟨rfl, ih _ _⟩

/- SKELETON · inv_receive   (milestone 4: `receive` keeps `Inv`)
  1. Above this theorem, prove your own lemma `chain_replay`: `replay step loc a s k n` is a `Chain`
     from the same `s` and `k`. Induction on `n`, for every `s` and `k`                 R13, R5
  2. In the theorem, write `c` as its four fields, and `h` as its parts           R3, R2
     (R4 makes the parts easier to read.)
  3. Is the history empty? If so, `receive` does nothing                                      R9
  4. History `p :: l`: take the `Chain` apart, then evaluate `receive`                    R2, R6
       CHECKPOINT (the context also has the parts of your `Inv` and of your `Chain`)
         ⊢ Inv step s0 loc rem
             (if p.1 = rem conf then
               { conf := conf + 1, base := p.2, hist := l, lastRem := rem conf }
             else
               { conf := conf + 1, base := step base (loc conf) (rem conf),
                 hist := replay step loc (rem conf) (step base (loc conf) (rem conf)) (conf + 1) l.length,
                 lastRem := rem conf })
  5. Was the guess right?                                                                    R11
     5a. Yes: the old state `p.2` is the new snapshot. Write one step of `auth` (R7). Use the snapshot
         fact and the fact from step 5 from right to left (R8). What the `Chain` says about `p` closes
         the goal. The rest of the history is still a `Chain`.
           CHECKPOINT, the first half of `Inv`, after `refine ⟨?_, _⟩` (R5):
             ⊢ { conf := conf + 1, base := p.2, hist := l, lastRem := rem conf }.base =
                 auth step s0 loc rem { conf := conf + 1, base := p.2, hist := l, lastRem := rem conf }.conf
           that is, p.2 = auth step s0 loc rem (conf + 1)
     5b. No: the new snapshot is one step from the old one (R7, R8). The new history is step 1.
           CHECKPOINT, the first half of `Inv`:
             ⊢ { conf := conf + 1, base := step base (loc conf) (rem conf), … }.base =
                 auth step s0 loc rem { conf := conf + 1, … }.conf
           that is, step base (loc conf) (rem conf) = auth step s0 loc rem (conf + 1)
-/
-- MILESTONE (optional: change or delete)
theorem inv_receive {S A : Type} [DecidableEq A] {step : S → A → A → S} {s0 : S}
    {loc rem : ℕ → A} {c : NC S A} (h : Inv step s0 loc rem c) :
    Inv step s0 loc rem (receive step loc (rem c.conf) c) := by
  obtain ⟨conf, base, hist, a⟩ := c
  obtain ⟨hb, hc⟩ := h
  dsimp only at hb hc
  cases hist with
  | nil => exact ⟨hb, hc⟩
  | cons p l =>
    obtain ⟨h1, h2⟩ := hc
    simp only [receive]
    split
    · rename_i hp
      refine ⟨?_, h2⟩
      rw [auth, ← hb, ← hp]
      exact h1
    · refine ⟨?_, chain_replay step loc _ _ _ _⟩
      rw [auth, ← hb]

/- SKELETON · inv_correct   (milestone 5: with right predictions, `Inv` gives the authoritative state)
  1. Write `c` as its fields, then induction on `hist`, for every `conf` and `base`      R3, R12
  2. Empty history: `cur` and `now` compute to `base` and `conf`                    exact, R5
  3. History `p :: l`: take the hypotheses apart, make them readable                     R2, R4
       CHECKPOINT (the context also has the parts of your `Inv` and of your `Chain`)
         hp : ∀ (j : ℕ) (hj : j < (p :: l).length), (p :: l)[j].1 = rem (conf + j)
         ⊢ { conf := conf, base := base, hist := p :: l, lastRem := a }.cur =
             auth step s0 loc rem { conf := conf, base := base, hist := p :: l, lastRem := a }.now
     The IH speaks about a client whose snapshot is one frame later. Prove what it asks for:
       the first prediction is right, and all later ones are                            R18, R17
       so the first state is right:   p.2 = auth step s0 loc rem (conf + 1)               R7, R8
     Use the IH at that client                                                               R14
  4. The goal: rewrite with your `cur_cons` and with the result of the IH. Then the two frame
     numbers must agree: unfold `now` (R6), then R16, R17 and `rfl`
       CHECKPOINT, before R17:
         ⊢ auth step s0 loc rem (conf + 1 + l.length) = auth step s0 loc rem (conf + (l.length + 1))
-/
-- MILESTONE (optional: change or delete)
theorem inv_correct {S A : Type} {step : S → A → A → S} {s0 : S} {loc rem : ℕ → A} {c : NC S A}
    (h : Inv step s0 loc rem c)
    (hp : ∀ j (hj : j < c.hist.length), (c.hist[j]).1 = rem (c.conf + j)) :
    c.cur = auth step s0 loc rem c.now := by
  obtain ⟨conf, base, hist, a⟩ := c
  induction hist generalizing conf base with
  | nil => exact h.1
  | cons p l ih =>
    obtain ⟨hb, h1, h2⟩ := h
    dsimp only at hb h1 h2 hp ih
    have h0 : p.1 = rem conf := hp 0 (Nat.succ_pos _)
    have hb' : p.2 = auth step s0 loc rem (conf + 1) := by
      rw [auth, ← hb, ← h0]
      exact h1
    have hp' : ∀ j (hj : j < l.length), (l[j]).1 = rem (conf + 1 + j) := by
      intro j hj
      rw [Nat.add_right_comm]
      exact hp (j + 1) (Nat.succ_lt_succ hj)
    have h3 := ih (conf + 1) p.2 ⟨hb', h2⟩ hp'
    rw [cur_cons, h3]
    simp only [NC.now, List.length_cons]
    rw [Nat.add_right_comm]
    rfl

theorem inv_reach {S A : Type} [DecidableEq A] {step : S → A → A → S} {s0 : S} {a0 : A}
    {loc rem : ℕ → A} {c : NC S A} (h : Reach step s0 a0 loc rem c) :
    Inv step s0 loc rem c := by
  induction h with
  | init => exact ⟨rfl, trivial⟩
  | advance c _ ih => exact inv_advance ih
  | receive c _ ih => exact inv_receive ih

/- SKELETON · confirmed_correct
  Replace the `sorry` after `-- END SPEC` by `by` and indented tactics.
  1. Above this theorem, prove your own lemma `inv_reach`: every `c` with `Reach step s0 a0 loc rem c`
     satisfies `Inv step s0 loc rem c`. Both theorems use it. Induction on the run:           R1
       start: the snapshot is `s0`, the history is empty                                      R5
       the two actions: milestones 3 and 4
         CHECKPOINT, the case `advance`:
           ih : Inv step s0 loc rem c
           ⊢ Inv step s0 loc rem (advance step loc c)
  2. In the theorem, the first claim is one half of `Inv`.                                R2, R5
  3. The second claim: with an empty history, `cur` is the snapshot                    intro, R6
-/
-- BEGIN SPEC
theorem confirmed_correct {S A : Type} [DecidableEq A] (step : S → A → A → S) (s0 : S) (a0 : A)
    (loc rem : ℕ → A) (c : NC S A) (hr : Reach step s0 a0 loc rem c) :
    c.base = auth step s0 loc rem c.conf ∧
      (c.hist = [] → c.cur = auth step s0 loc rem c.conf) :=
-- END SPEC
  by
    have h := inv_reach hr
    refine ⟨h.1, fun h0 => ?_⟩
    simp only [NC.cur, h0, List.getLast?_nil]
    exact h.1

/- SKELETON · predicted_correct
  1. Your lemma `inv_reach` gives `Inv` for `c`; milestone 5 does the rest                  exact
-/
-- BEGIN SPEC
theorem predicted_correct {S A : Type} [DecidableEq A] (step : S → A → A → S) (s0 : S) (a0 : A)
    (loc rem : ℕ → A) (c : NC S A) (hr : Reach step s0 a0 loc rem c)
    (hp : ∀ j (hj : j < c.hist.length), (c.hist[j]).1 = rem (c.conf + j)) :
    c.cur = auth step s0 loc rem c.now :=
-- END SPEC
  by
    exact inv_correct (inv_reach hr) hp

end H235

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The guesses in `hist` may be wrong, but the steps never are: each state in `hist` is the correct
    result of the inputs that were used for it. So `Inv` is about steps, not about true inputs. If all
    inputs used up to an entry are the true ones, that state is the authoritative one.
H2. In `Chain`, the entry `p` is compared with the state `s`, and the rest must be a `Chain` from `p.2`
    at frame `k + 1`. In `Inv`, the history is a `Chain` from the snapshot at frame `conf`. Because `s`
    and `k` change in the recursion, every induction needs `generalizing` (R12, R13), and the IH is
    used at `p.2` and `k + 1` (R14). A right guess in `receive`: the first half of the `Chain` says
    `p.2 = step base (loc conf) p.1`, and `p.1` is the true input.
H3. `Chain`: `| [] => True`, `| p :: l => p.2 = step s (loc k) p.1 ∧ Chain step loc p.2 (k + 1) l`.
    `Inv`: `c.base = auth step s0 loc rem c.conf ∧ Chain step loc c.base c.conf c.hist`.
    `cur_cons`: `(NC.mk k s (p :: l) a).cur = (NC.mk (k + 1) p.2 l a).cur`.
    `chain_snoc`, case `p :: l`: `rw [cur_cons, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]`,
    then `exact ih p.2 (k + 1) h2`.
    `inv_receive`, right guess: `rw [auth, ← hb, ← hA]`, where `hb` is the snapshot fact and
    `hA : p.1 = rem conf`.
    `inv_correct`, the later predictions: `intro j hj; rw [Nat.add_right_comm]`, then
    `exact hp (j + 1) (Nat.succ_lt_succ hj)`.
-/
