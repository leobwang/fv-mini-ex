/- H215 | Under fair scheduling the waiter always wakes | 1.5-2 h | operating systems, condition variable, lost wakeup, liveness, fairness, trace, inductive invariant, ranking function, strong induction, Nat.strongRecOn, deterministic step function, grind
GOAL
  A waiter thread `W` sleeps until a signaler thread `S` has set `flag`. A lock protects the flag; at most one
  thread holds it. `W` checks the flag while it holds the lock; if the flag is unset, one atomic action releases
  the lock and puts `W` to sleep. `S` takes the lock, sets the flag, signals (wakes `W` if it is asleep) and
  releases the lock. `s.w` and `s.s` are the program counters (pc) of `W` and `S`: the number of the next action.
  A *schedule* `sched : Nat → Th` says which thread gets the turn at each time, and `trace sched n` is the
  state at time `n`. The scheduler is *fair* (`Fair sched`) if every thread gets a turn again and again.
  `fair_waiter_done`: under every fair schedule the waiter gets done (`w = 5`) at some time. This is a
  *liveness* property, "something good happens in the end".
  `unlocked_never_done`: without the lock this is false. In a second protocol, `unext`, the waiter checks the
  flag and goes to sleep in two separate actions. Give a fair schedule under which it is never done (`w = 3`).
  Model: one thread takes one atomic action per time step. A thread that is blocked or done uses up its turn
  and changes nothing. Left out: spurious wakeups, several waiters or signals, and how long the waiter waits.

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
  To start a theorem, replace the `sorry` after `-- END SPEC` by `by` and put the tactics on indented lines below.
-/

namespace H215

-- BEGIN SPEC
/-- The two threads: the waiter `W` and the signaler `S`. -/
inductive Th | W | S
  deriving DecidableEq

/-- The shared state: both program counters, the flag, whether `W` is asleep, and who holds the lock. -/
structure St where
  w : Nat
  s : Nat
  flag : Bool
  sleeping : Bool
  lock : Option Th

/-- Both threads are at their first action, the flag is unset, nobody sleeps, the lock is free. -/
def init : St := { w := 0, s := 0, flag := false, sleeping := false, lock := none }

/-- One action of thread `th`. If the thread is blocked or done, the state stays the same. -/
def next (th : Th) (s : St) : St :=
  match th with
  | .W => match s.w with
    -- 0: acquire the lock
    | 0 => if s.lock = none then { s with w := 1, lock := some .W } else s
    -- 1: check the flag; if it is set go to 4, else go to 2
    | 1 => if s.flag = true then { s with w := 4 } else { s with w := 2 }
    -- 2: wait, that is, release the lock and fall asleep in one action
    | 2 => { s with w := 3, lock := none, sleeping := true }
    -- 3: asleep; once woken, take the lock again when it is free, and go back to the check
    | 3 => if s.sleeping = false ∧ s.lock = none then { s with w := 1, lock := some .W } else s
    -- 4: release the lock; 5: done
    | 4 => { s with w := 5, lock := none }
    | _ => s
  | .S => match s.s with
    -- 0: acquire the lock
    | 0 => if s.lock = none then { s with s := 1, lock := some .S } else s
    -- 1: set the flag
    | 1 => { s with s := 2, flag := true }
    -- 2: signal
    | 2 => { s with s := 3, sleeping := false }
    -- 3: release the lock; 4: done
    | 3 => { s with s := 4, lock := none }
    | _ => s

/-- The state at time `n` when, at each time `k`, the scheduler lets thread `sched k` move. -/
def trace (sched : Nat → Th) : Nat → St
  | 0 => init
  | n + 1 => next (sched n) (trace sched n)

/-- A fair scheduler: from every time `n` on, every thread `t` gets a turn again. -/
def Fair (sched : Nat → Th) : Prop := ∀ t n, ∃ m ≥ n, sched m = t
-- END SPEC

/- SKELETON · Inv   (milestone 1: the invariant, for you to find)
  `Inv` collects what is true in every state that the protocol can reach. The later milestones reason about
  one state at a time and know nothing else about it. Replace the `sorry` by clauses joined by `∧`:
  1. the lock: exactly at which program counters does each thread hold it? You need both directions (`↔`):
     "who is at these counters holds the lock", and "who holds the lock is at one of these counters"
  2. what the program counter of `S` says about `flag`
  3. what `S` has done while `W` is about to fall asleep
  4. a sleeping waiter: is the signal still to come? A waiter that has been woken: what will it find?
  5. the largest value of `s.w`
  Start with 1 and 2. Add the others when a proof below asks for them.
-/
-- MILESTONE (optional: change or delete; inv_trace, V_next and progress use Inv)
def Inv (s : St) : Prop :=
  (s.lock = some .W ↔ s.w = 1 ∨ s.w = 2 ∨ s.w = 4) ∧
  (s.lock = some .S ↔ s.s = 1 ∨ s.s = 2 ∨ s.s = 3) ∧
  (2 ≤ s.s → s.flag = true) ∧
  (s.w = 2 → s.s = 0) ∧
  (s.w = 3 → s.sleeping = true → s.s ≤ 2) ∧
  -- WHY: without this clause a woken waiter could find the flag unset and go round again, and `V` would not drop.
  (s.w = 3 → s.sleeping = false → s.flag = true) ∧
  s.w ≤ 5

/- SKELETON · inv_trace   (milestone 2: safety. `Inv` holds at every time, under every schedule)
  1. Induction on the time `n`. Time 0 is a computation:                                      R1, R9
  2. Time `n + 1`: write it as one action on the state at time `n`, and give that state a name: R2, R3
     Checkpoint: `ih : Inv s ⊢ Inv (next (sched n) s)`
  3. One goal per thread and program counter:                                                 R4, R5, R6
     Checkpoint: 11 goals, 6 for `W` and 5 for `S`. The third one is
       `heq✝ : s.w = 2 ⊢ Inv { w := 3, s := s.s, flag := s.flag, sleeping := true, lock := none }`
  4. Close them with one tactic. A goal that stays says what `Inv` lacks: what must be true
     BEFORE this action?                                                                      R7, R8, W1
-/
-- MILESTONE (optional: change or delete)
theorem inv_trace (sched : Nat → Th) (n : Nat) : Inv (trace sched n) := by
  induction n with
  | zero => simp [Inv, trace, init]
  | succ n ih =>
    simp only [trace]
    generalize trace sched n = s at *
    cases sched n <;> simp only [next] <;> split <;> grind [Inv]

/- SKELETON · V   (milestone 3: the rank, for you to find)
  `V s` is a number that says how much work is left. Every action must lower it or change nothing (`V_next`).
  1. Work of `S`: how many actions are left?
  2. Work of `W`: give each program counter a number, by a `match` on `s.w`. The path of `W` is not a straight
     line: it can go 1 → 2 → 3 → 1. It does this at most once. What has changed when it is back at 1?
     So the number at one program counter has to depend on a second field.
  3. Add the two.
-/
-- MILESTONE (optional: change or delete; V_next uses V)
def V (s : St) : Nat :=
  (4 - s.s) + match s.w with
    | 0 => 6
    -- WHY: with the flag unset, the way from 1 still goes through 2, 3 and 1 again.
    | 1 => if s.flag = true then 2 else 5
    | 2 => 4
    | 3 => 3
    | 4 => 1
    | _ => 0

/- SKELETON · V_next   (milestone 4: ranking. An action changes nothing or lowers `V`)
  1. One goal per thread and program counter, as in `inv_trace`:                              R4, R5, R6
     Checkpoint: 11 goals again. The third one is
       `⊢ { w := 3, s := s.s, flag := s.flag, sleeping := true, lock := none } = s ∨
            V { w := 3, s := s.s, flag := s.flag, sleeping := true, lock := none } < V s`
  2. Close them with one tactic, which has to know both `Inv` and `V`:                         R7
     A goal that stays means that `V` does not drop at this action. Repair `V`, or, if the
     action only happens in states that cannot be reached, add a clause to `Inv`:             R8, W2, W3
-/
-- MILESTONE (optional: change or delete)
theorem V_next (th : Th) (s : St) (h : Inv s) : next th s = s ∨ V (next th s) < V s := by
  cases th <;> simp only [next] <;> split <;> grind [Inv, V]

/- SKELETON · progress   (milestone 5: until `W` is done, some thread can move)
  1. Take the state apart into its fields:                                                    R10
  2. Who can move? Ask who holds the lock:                                                    R11
     Checkpoint: three goals. With the pattern `some .W` the first is
       `⊢ ∃ th, next th { w := w, s := p, flag := flag, sleeping := sleeping, lock := some Th.W } ≠
            { w := w, s := p, flag := flag, sleeping := sleeping, lock := some Th.W }`
  3. If a thread holds the lock, name it. If the lock is free, there are two cases; which one
     has to be left to `S`?                                                                   R12
  4. In each case: replace `next` by its actions, then close the goal with `Inv`:              R5, R7, W4
     If this fails although you named the right thread, `Inv` lacks a clause.
-/
-- MILESTONE (optional: change or delete)
theorem progress (s : St) (h : Inv s) (hw : s.w ≠ 5) : ∃ th, next th s ≠ s := by
  obtain ⟨w, p, flag, sleeping, lock⟩ := s
  match lock with
  | some .W => exact ⟨.W, by simp only [next]; grind [Inv]⟩
  | some .S => exact ⟨.S, by simp only [next]; grind [Inv]⟩
  | none =>
    by_cases hs : w = 3 ∧ sleeping = true
    · exact ⟨.S, by simp only [next]; grind [Inv]⟩
    · exact ⟨.W, by simp only [next]; grind [Inv]⟩

/- SKELETON · fair_waiter_done
  1. From every time `n` the waiter gets done. State it with a name `v` for the rank at time `n`:
       h : ∀ v n, V (trace sched n) = v → ∃ m, (trace sched m).w = 5
     by strong induction on `v`, for all `n` at once:                                         R13, W5
     Checkpoint, after `intro n hn`:
       `ih : ∀ (m : Nat), m < v → ∀ (n : Nat), V (trace sched n) = m → ∃ m, (trace sched m).w = 5,
        hn : V (trace sched n) = v ⊢ ∃ m, (trace sched m).w = 5`
  2. Is `W` done at time `n`? Then `n` is the answer:                                         R12
  3. If not, compare every later time `k` with time `n`. Two things are possible: nothing has changed yet, or
     the rank is already below `v`. State this as a fact for all `k` with `n ≤ k`, and prove it by induction
     that starts at `n`. For the step, first put what `V_next` says about time `k` into the
     context; it needs `Inv` at time `k`, which is `inv_trace`:                               R14, R17, R2, R7
  4. Some thread `th` can move at time `n` (`progress`). It gets a turn at some time `m ≥ n` (`hf`):  R17, R15
     Checkpoint: `hm : m ≥ n, hth : next (sched m) (trace sched n) ≠ trace sched n`
  5. Apply step 3 to `m`:                                                                     R16
       the rank is already smaller:  use `ih` at time `m`
       nothing has changed:          so this turn is not wasted, and the rank is smaller at time `m + 1`.
                                     Use `ih` there, with `V_next` once more                  R17, R2, R7
-/
-- BEGIN SPEC
theorem fair_waiter_done (sched : Nat → Th) (hf : Fair sched) : ∃ n, (trace sched n).w = 5 :=
-- END SPEC
  by
    have h : ∀ v n, V (trace sched n) = v → ∃ m, (trace sched m).w = 5 := by
      intro v
      induction v using Nat.strongRecOn with
      | _ v ih =>
        intro n hn
        by_cases hw : (trace sched n).w = 5
        · exact ⟨n, hw⟩
        have hc : ∀ k, n ≤ k → trace sched k = trace sched n ∨ V (trace sched k) < v := by
          intro k hk
          induction hk with
          | refl => exact .inl rfl
          | @step k _ ihk =>
            have hd := V_next (sched k) _ (inv_trace sched k)
            simp only [trace]
            grind
        obtain ⟨th, hth⟩ := progress _ (inv_trace sched n) hw
        obtain ⟨m, hm, rfl⟩ := hf th n
        rcases hc m hm with he | hlt
        · -- WHY: only now is fairness used up: thread `sched m` could move at `n`, and nothing has changed since.
          have hd := V_next (sched m) _ (inv_trace sched m)
          refine ih _ ?_ (m + 1) rfl
          simp only [trace]
          grind
        · exact ih _ hlt m rfl
    exact h _ 0 rfl

-- BEGIN SPEC
/-- The state of the protocol without a lock: two program counters and the flag. -/
structure USt where
  w : Nat
  s : Nat
  flag : Bool

/-- Both threads are at their first action, and the flag is unset. -/
def uinit : USt := { w := 0, s := 0, flag := false }

/-- One action of thread `th` in the protocol without a lock. -/
def unext (th : Th) (s : USt) : USt :=
  match th with
  | .W => match s.w with
    -- 0: check the flag; if it is set go to 3, else go to 1
    | 0 => if s.flag = true then { s with w := 3 } else { s with w := 1 }
    -- 1: fall asleep, without another look at the flag; 2: asleep; 3: done
    | 1 => { s with w := 2 }
    | _ => s
  | .S => match s.s with
    -- 0: set the flag
    | 0 => { s with s := 1, flag := true }
    -- 1: signal, which wakes the waiter if it is asleep and otherwise has no effect; 2: done
    | 1 => if s.w = 2 then { s with w := 3, s := 2 } else { s with s := 2 }
    | _ => s

/-- The state at time `n` of the protocol without a lock, under the schedule `sched`. -/
def utrace (sched : Nat → Th) : Nat → USt
  | 0 => uinit
  | n + 1 => unext (sched n) (utrace sched n)
-- END SPEC

/- SKELETON · unlocked_never_done
  1. On paper: find an order of the first four actions after which `W` is asleep and `S` is done. Then go on so
     that both threads get turns for ever. Write the schedule as a function of the time, in a `def` of your own
     before the theorem (outside the spec), or as a `fun`. Both facts about it are then left:  `refine ⟨mySched, ?_, ?_⟩`
  2. Fair: take a thread `t` and a time `n`, one case per thread. Give a time that is at least `n` and has the
     right remainder:                                                                         R4, R18, R7
  3. Never done. First prove that the state is the same at every time from 4 on:              R14, R2
     Checkpoint, in the step, with your schedule for `sched` and after replacing the old state:
       `⊢ unext (sched n) { w := 2, s := 2, flag := true } = { w := 2, s := 2, flag := true }`
     Close it with one case per thread:                                                       R4, `rfl`
  4. Then split at time 4. The four times before that are computations:                       R12, R19, R20, W6
-/

/-- `W` checks, `S` sets the flag, `S` signals, `W` falls asleep; then `S` and `W` take turns. -/
def badSched (n : Nat) : Th := if n = 0 ∨ (3 ≤ n ∧ n % 2 = 1) then .W else .S

-- BEGIN SPEC
theorem unlocked_never_done : ∃ sched, Fair sched ∧ ∀ n, (utrace sched n).w ≠ 3 :=
-- END SPEC
  by
    refine ⟨badSched, ?_, ?_⟩
    · intro t n
      cases t
      · exact ⟨2 * n + 3, by omega, by grind [badSched]⟩
      · exact ⟨2 * n + 4, by omega, by grind [badSched]⟩
    · have h : ∀ n, 4 ≤ n → utrace badSched n = ⟨2, 2, true⟩ := by
        intro n hn
        induction hn with
        | refl => rfl
        | @step n _ ih =>
          simp only [utrace, ih]
          cases badSched n <;> rfl
      intro n
      by_cases hn : 4 ≤ n
      · simp [h n hn]
      · have h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases h4 with rfl | rfl | rfl | rfl <;> decide

end H215

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not look for the time at which the waiter wakes: it depends on the schedule. Look for a number that goes
    down whenever something happens (W3), and show that something always happens again. Fairness is needed once:
    the thread that can move gets its turn. For the second theorem, a blocked thread may get as many turns as you
    like. Fairness then holds, and helps nobody.
H2. `Inv` needs seven clauses. A sleeping waiter still has the signal ahead of it (`s.s ≤ 2`); a woken waiter will
    find the flag set. `V` is the number of actions left for `S` plus a number for `W`: 6, then 5 or 2, then 4, 3,
    1, 0 at the program counters 0 to 5. In `progress`, a free lock means that `W` can move unless it is asleep.
    The fact in step 3 of `fair_waiter_done` is
    `hc : ∀ k, n ≤ k → trace sched k = trace sched n ∨ V (trace sched k) < v` (R14).
    The bad order is: `W` checks, `S` sets the flag, `S` signals, `W` falls asleep.
H3. The clauses about the lock are `(s.lock = some .W ↔ s.w = 1 ∨ s.w = 2 ∨ s.w = 4)` and
    `(s.lock = some .S ↔ s.s = 1 ∨ s.s = 2 ∨ s.s = 3)`; about the woken waiter,
    `(s.w = 3 → s.sleeping = false → s.flag = true)`. In `V`, program counter 1 counts
    `if s.flag = true then 2 else 5`. `inv_trace` ends with
    `cases sched n <;> simp only [next] <;> split <;> grind [Inv]`, and `V_next` is the same with `grind [Inv, V]`.
    Step 3 of `fair_waiter_done`: `have hd := V_next (sched k) _ (inv_trace sched k)`, `simp only [trace]`, `grind`.
    Step 5: `refine ih _ ?_ (m + 1) rfl`. The schedule is `if n = 0 ∨ (3 ≤ n ∧ n % 2 = 1) then .W else .S`, and the
    times for step 2 are `2 * n + 3` and `2 * n + 4`.
-/
