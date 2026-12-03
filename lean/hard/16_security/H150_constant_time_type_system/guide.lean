/- Guide for H150 (Constant-time type system).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P`, `Q` and `G` stand for "the rest of your goal": the step changes only the part shown. A
hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
The entries work on toy objects (tags `Tag` with `Tag.both`, stores `Store := Nat → Nat` with
`agree` and `set`, toy events `Ev` with `Ev.price` and `total`, toy commands `Cmd` with a loop
`rep`, the toy run relation `Runs` with a trace and a count, and the toy check `Ok`), NOT on the
exercise's `Lbl`, `Mem`, `lowEq`, `upd`, `Obs`, `Obs.cost`, `cost`, `Com`, `Exec` and `CT`; every
tactic behaves the same way on both.
Part W: worked combinations on the toy objects.
Assumed: Lean basics (E001–E033), E148, M250 and H149. Core Lean only.
-/

namespace H150Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- Two tags: `pub` (anyone may read) and `sec` (secret). -/
inductive Tag where
  | pub | sec
  deriving DecidableEq

/-- `a.both b` tags data built from `a`-data and `b`-data: `pub` only when both are. -/
def Tag.both : Tag → Tag → Tag
  | .pub, b => b
  | .sec, _ => .sec

/-- A store gives every cell `i : Nat` a value. -/
abbrev Store := Nat → Nat

/-- `σ` and `τ` agree on every cell that `vis` tags `pub`. -/
def agree (vis : Nat → Tag) (σ τ : Store) : Prop :=
  ∀ i, vis i = .pub → σ i = τ i

/-- `σ` with cell `j` overwritten by `v`. -/
def set (σ : Store) (j : Nat) (v : Nat) : Store := fun i => if i = j then v else σ i

/-- Toy events: a `tick` for a write, and a `peek` at cell `i` for a loop test. -/
inductive Ev where
  | tick
  | peek (i : Nat)

/-- What each event costs. -/
def Ev.price : Ev → Nat
  | .tick => 2
  | .peek _ => 3

/-- The total price of a list of events. -/
def total : List Ev → Nat
  | [] => 0
  | e :: es => e.price + total es

/-- Toy commands: do nothing, write a constant, one after the other, and `rep i c`, which runs
`c` again and again while cell `i` is nonzero. -/
inductive Cmd where
  | nop
  | put (j v : Nat)
  | both (c d : Cmd)
  | rep (i : Nat) (c : Cmd)

/-- `Runs c σ τ es n`: `c`, started in `σ`, stops in `τ`, emitting the events `es` and taking `n`
steps. `rep` has two rules: `stop` (cell zero) and `go` (cell nonzero: run once more). -/
inductive Runs : Cmd → Store → Store → List Ev → Nat → Prop where
  | nop (σ : Store) : Runs .nop σ σ [] 0
  | put (j v : Nat) (σ : Store) : Runs (.put j v) σ (set σ j v) [.tick] 2
  | both (c d : Cmd) (σ σ' τ : Store) (es₁ es₂ : List Ev) (n₁ n₂ : Nat) :
      Runs c σ σ' es₁ n₁ → Runs d σ' τ es₂ n₂ → Runs (.both c d) σ τ (es₁ ++ es₂) (n₁ + n₂)
  | stop (i : Nat) (c : Cmd) (σ : Store) : σ i = 0 → Runs (.rep i c) σ σ [.peek i] 3
  | go (i : Nat) (c : Cmd) (σ σ' τ : Store) (es₁ es₂ : List Ev) (n₁ n₂ : Nat) :
      σ i ≠ 0 → Runs c σ σ' es₁ n₁ → Runs (.rep i c) σ' τ es₂ n₂ →
      Runs (.rep i c) σ τ (.peek i :: (es₁ ++ es₂)) (n₁ + n₂ + 3)

/-- `Ok vis c`: every loop in `c` tests a `pub` cell. A function by recursion, so `Ok vis (c.both d)`
IS the conjunction `Ok vis c ∧ Ok vis d`. -/
def Ok (vis : Nat → Tag) : Cmd → Prop
  | .nop => True
  | .put _ _ => True
  | .both c d => Ok vis c ∧ Ok vis d
  | .rep i c => vis i = .pub ∧ Ok vis c

/-- Cell 0 is secret, every other cell public. -/
def vis₀ : Nat → Tag := fun i => if i = 0 then .sec else .pub

/-! # Part R · Reference entries -/

/-! ## Lists and counting -/

/-! ### R1. `induction es with | nil => … | cons e es ih => …` · goal list: `[]` and `e :: es` -/
example (P : List Ev → Prop) (h0 : P []) (hs : ∀ e es, P es → P (e :: es)) (es : List Ev) :
    P es := by
  induction es with
  | nil => ?_
  | cons e es ih => ?_
  exact h0
  exact hs e es ih

/-! ### R2. `simp only [List.nil_append]`, `simp only [List.cons_append]` · goal: an append with a
known first list → one step computed -/
example (fs : List Ev) (P : List Ev → Prop) (k : P fs) : P ([] ++ fs) := by
  simp only [List.nil_append]
  exact k

example (e : Ev) (es fs : List Ev) (P : List Ev → Prop) (k : P (e :: (es ++ fs))) :
    P (e :: es ++ fs) := by
  simp only [List.cons_append]
  exact k

/-! ### R3. `simp only [total]`, then `simp only [Ev.price]` · goal: compute a function defined
by cases, one equation at a time. `total` and `Ev.price` are two functions: name both. -/
example (es : List Ev) (P : Nat → Prop) (k : P (2 + total es)) : P (total (.tick :: es)) := by
  simp only [total]
  simp only [Ev.price]
  exact k

/-! ### R4. `omega` · closes linear arithmetic over `Nat` and `Int`
Anything that is not `+`, `-`, `*` by a numeral, `/`, `%` or a numeral (here `total es`) is an
unknown. Hypotheses that are linear facts are used. -/
example (es fs : List Ev) (n : Nat) (h : n = total es) :
    n + total fs + 3 = 3 + total es + total fs := by
  omega

/-! ## Rule induction on one run -/

/-! ### R5. `induction h with` on a derivation · goal list, one goal per rule
Each premise of a rule that is itself a derivation gets an IH. -/
example (Q : Cmd → List Ev → Nat → Prop) (hQ : ∀ c es n, Q c es n) (c : Cmd) (σ τ : Store)
    (es : List Ev) (n : Nat) (h : Runs c σ τ es n) : Q c es n := by
  induction h with
  | nop σ => ?_
  | put j v σ => ?_
  | both c d σ σ' τ es₁ es₂ n₁ n₂ hc hd ihc ihd => ?_
  | stop i c σ hi => ?_
  | go i c σ σ' τ es₁ es₂ n₁ n₂ hi hc hr ihc ihr => ?_
  all_goals exact hQ _ _ _

/-! ## Working with `agree` -/

/-! ### R6. `intro i hi` · goal `agree vis σ τ` → one cell; context gains `i`, `hi`
`intro` looks through `agree`, which unfolds to `∀ i, vis i = Tag.pub → …`. -/
example (vis : Nat → Tag) (σ τ : Store) (k : ∀ i, vis i = .pub → σ i = τ i) : agree vis σ τ := by
  intro i hi
  exact k i hi

/-! ### R7. `by_cases h : i = j` · goal list: the same goal with `h : i = j` and with `h : ¬i = j` -/
example (i j : Nat) (G : Prop) (hp : i = j → G) (hn : ¬i = j → G) : G := by
  by_cases h : i = j
  exact hp h
  exact hn h

/-! ### R8. `simp only [set, if_pos h]` · goal: `set σ j v i` with `h : i = j` → `v` -/
example (σ : Store) (i j v : Nat) (h : i = j) (P : Nat → Prop) (k : P v) : P (set σ j v i) := by
  simp only [set, if_pos h]
  exact k

/-! ### R9. `simp only [set, if_neg h]` · goal: `set σ j v i` with `h : ¬i = j` → `σ i`
The goal closes only if its two sides become the same term (second example). Two different old
values (first example) leave an equation to prove, here with R11. -/
example (σ τ : Store) (i j v w : Nat) (h : ¬i = j) (k : σ i = τ i) :
    set σ j v i = set τ j w i := by
  simp only [set, if_neg h]
  exact k

example (i j v : Nat) (h : ¬i = j) : (fun _ => 0 : Store) i = set (fun _ => 0) j v i := by
  simp only [set, if_neg h]

/-! ### R10. `rw [h] at hi` · context: with `h : i = j`, `i` → `j` inside `hi` -/
example (vis : Nat → Tag) (i j : Nat) (h : i = j) (hi : vis i = .pub) (Q : Prop)
    (k : vis j = .pub → Q) : Q := by
  rw [h] at hi
  exact k hi

/-! ### R11. `exact hs i hi` · closes the goal by feeding a hypothesis its arguments
`hs : agree vis σ τ` is a `∀`, `hv : vis j = Tag.pub → a = b` an implication: both are
functions, applied by juxtaposition. -/
example (vis : Nat → Tag) (σ τ : Store) (i : Nat) (hs : agree vis σ τ) (hi : vis i = .pub) :
    σ i = τ i := by
  exact hs i hi

/-! ## Two runs at once -/

/-! ### R12. `induction h generalizing σ₂ τ₂ es₂ n₂ with` · goal list; every IH is `∀ σ₂ τ₂ es₂ n₂, …`
`hq`, `hs` and `h₂` mention the command or the generalized values, so they become premises of the
IHs, after the generalized values. -/
example (vis : Nat → Tag) (Q : Store → Store → Prop) (hQ : ∀ τ τ₂, Q τ τ₂) (c : Cmd)
    (σ τ σ₂ τ₂ : Store) (es es₂ : List Ev) (n n₂ : Nat) (hq : Ok vis c) (hs : agree vis σ σ₂)
    (h : Runs c σ τ es n) (h₂ : Runs c σ₂ τ₂ es₂ n₂) : Q τ τ₂ := by
  induction h generalizing σ₂ τ₂ es₂ n₂ with
  | nop σ => ?_
  | put j v σ => ?_
  | both c d σ σ' τ fs₁ fs₂ m₁ m₂ hc hd ihc ihd => ?_
  | stop i c σ hi => ?_
  | go i c σ σ' τ fs₁ fs₂ m₁ m₂ hi hc hr ihc ihr => ?_
  all_goals exact hQ _ _

/-! ### R13. `cases h₂` when only one rule fits · goal: the run's outputs → the rule's
`Runs .nop σ₂ τ₂ es₂ n₂` holds only by the rule `nop`, so `τ₂`, `es₂` and `n₂` are replaced by
`σ₂`, `[]` and `0` everywhere. -/
example (σ₂ τ₂ : Store) (es₂ : List Ev) (n₂ : Nat) (P : Store → List Ev → Nat → Prop)
    (h₂ : Runs .nop σ₂ τ₂ es₂ n₂) (k : P σ₂ [] 0) : P τ₂ es₂ n₂ := by
  cases h₂
  exact k

/-! ### R14. `cases h₂ with | rule _ … names => …` · goal list: one goal per rule that fits, its
premises named
Name what you need; `_` for what Lean already knows. -/
example (c d : Cmd) (σ₂ τ₂ : Store) (es₂ : List Ev) (n₂ : Nat) (h₂ : Runs (.both c d) σ₂ τ₂ es₂ n₂)
    (Q : Prop) (k : ∀ σ₂' es₃ es₄ n₃ n₄, Runs c σ₂ σ₂' es₃ n₃ → Runs d σ₂' τ₂ es₄ n₄ → Q) : Q := by
  cases h₂ with
  | both _ _ _ σ₂' _ es₃ es₄ n₃ n₄ h₃ h₄ => ?_
  exact k σ₂' es₃ es₄ n₃ n₄ h₃ h₄

example (i : Nat) (c : Cmd) (σ₂ τ₂ : Store) (es₂ : List Ev) (n₂ : Nat)
    (h₂ : Runs (.rep i c) σ₂ τ₂ es₂ n₂) (G : Prop) (k₀ : σ₂ i = 0 → G) (k₁ : σ₂ i ≠ 0 → G) : G := by
  cases h₂ with
  | stop _ _ _ h0 => ?_
  | go _ _ _ σ₂' _ es₃ es₄ n₃ n₄ hne h₃ h₄ => ?_
  exact k₀ h0
  exact k₁ hne

/-! ### R15. `obtain ⟨hi, hc⟩ := hq` · context: a conjunction → its two halves
`Ok vis (Cmd.rep i c)` computes to `vis i = Tag.pub ∧ Ok vis c`, so `obtain` splits it directly.
The same for a theorem's conclusion: `obtain ⟨h₁, h₂⟩ := thm args…`. -/
example (vis : Nat → Tag) (i : Nat) (c : Cmd) (hq : Ok vis (.rep i c)) (Q : Prop)
    (k : vis i = .pub → Ok vis c → Q) : Q := by
  obtain ⟨hi, hc⟩ := hq
  exact k hi hc

/-! ### R16. `obtain ⟨he, ht⟩ := ih _ _ _ _ hq hs h₂` · context gains the IH's two conclusions
After `generalizing`, the IH takes the generalized values FIRST; `_` lets Lean read them off the
premises that follow. -/
example (vis : Nat → Tag) (c : Cmd) (σ σ' σ₂ τ₂ : Store) (es es₂ : List Ev) (n₂ : Nat)
    (ih : ∀ (σ₂ τ₂ : Store) (es₂ : List Ev) (n₂ : Nat), Ok vis c → agree vis σ σ₂ →
      Runs c σ₂ τ₂ es₂ n₂ → es = es₂ ∧ agree vis σ' τ₂)
    (hq : Ok vis c) (hs : agree vis σ σ₂) (h₂ : Runs c σ₂ τ₂ es₂ n₂) (Q : Prop)
    (k : es = es₂ → agree vis σ' τ₂ → Q) : Q := by
  obtain ⟨he, ht⟩ := ih _ _ _ _ hq hs h₂
  exact k he ht

/-! ### R17. `exact absurd h0 hne` · closes the goal from `h0 : A` and `hne : ¬A`
`x ≠ 0` is `¬(x = 0)`. The first argument is the plain fact, the second its negation. -/
example (σ₂ : Store) (i : Nat) (hne : σ₂ i ≠ 0) (h0 : σ₂ i = 0) (G : Prop) : G := by
  exact absurd h0 hne

/-! ### R18. `exact ⟨rfl, hs⟩` · closes `A ∧ B` from its two halves (anonymous constructor)
`⟨_, _⟩` builds any conjunction, including one that a definition computes to, such as
`Ok vis (Cmd.rep i c)`. `rfl` proves an equation whose sides are the same. -/
example (vis : Nat → Tag) (σ σ₂ : Store) (es : List Ev) (hs : agree vis σ σ₂) :
    es = es ∧ agree vis σ σ₂ := by
  exact ⟨rfl, hs⟩

example (vis : Nat → Tag) (i : Nat) (c : Cmd) (hi : vis i = .pub) (hc : Ok vis c) :
    Ok vis (.rep i c) := by
  exact ⟨hi, hc⟩

/-! ## Building a run -/

/-! ### R19. `refine ⟨σ, _, _, _, ?_, run⟩` · goal: an `∃` with several witnesses → the `?_` parts
`_` asks Lean to find a witness from the rest (here from `run`'s type); `?_` leaves a goal. -/
example (σ : Store) (P : Store → Prop) (k : P σ) :
    ∃ (σ' τ : Store) (es : List Ev) (n : Nat), P σ' ∧ Runs (.put 0 1) σ' τ es n := by
  refine ⟨σ, _, _, _, ?_, Runs.put 0 1 σ⟩
  exact k

/-! ### R20. `Runs.put j v σ` · a rule is a function from its arguments to its conclusion
`Runs.put j v σ : Runs (Cmd.put j v) σ (set σ j v) [Ev.tick] 2`. A rule with premises takes them
too: `Runs.stop i c σ h0`. -/
example (j v : Nat) (σ : Store) (Q : Prop) (k : ∀ τ es n, Runs (.put j v) σ τ es n → Q) : Q := by
  exact k _ _ _ (Runs.put j v σ)

/-! ### R21. `cases hy` on an impossible computed equation · closes the goal
`vis₀ 0` computes to `Tag.sec` (`0 = 0` is decided by computation), and `Tag.sec = Tag.pub` is two
different constructors: no case is left. -/
example (hy : vis₀ 0 = .pub) (G : Prop) : G := by
  cases hy

/-! # Part W · Worked combinations on the toy objects (not the exercise's) -/

/-! ### W1. A list induction with `simp only` and `omega` (R1, R2, R3, R4) -/
example (es : List Ev) : total (es ++ [.tick]) = total es + 2 := by
  induction es with
  | nil =>
    simp only [List.nil_append, total, Ev.price]
  | cons e es ih =>
    simp only [List.cons_append, total]
    -- `omega` uses `ih : total (es ++ [Ev.tick]) = total es + 2` from the context.
    omega

/-! ### W2. Two runs of `both`, with the IHs given (R14, R16, `rw`, R18) -/
example (vis : Nat → Tag) (c d : Cmd) (σ σ' τ σ₂ τ₂ : Store) (es₁ es₂ fs : List Ev) (m : Nat)
    (ih₁ : ∀ (σ₂ τ₂ : Store) (es : List Ev) (n : Nat), Runs c σ₂ τ₂ es n → agree vis σ σ₂ →
      es₁ = es ∧ agree vis σ' τ₂)
    (ih₂ : ∀ (σ₂ τ₂ : Store) (es : List Ev) (n : Nat), Runs d σ₂ τ₂ es n → agree vis σ' σ₂ →
      es₂ = es ∧ agree vis τ τ₂)
    (h₂ : Runs (.both c d) σ₂ τ₂ fs m) (hs : agree vis σ σ₂) :
    es₁ ++ es₂ = fs ∧ agree vis τ τ₂ := by
  cases h₂ with
  | both _ _ _ σ₂' _ es₃ es₄ n₃ n₄ h₃ h₄ =>
    obtain ⟨he₁, hm⟩ := ih₁ _ _ _ _ h₃ hs
    obtain ⟨he₂, ht⟩ := ih₂ _ _ _ _ h₄ hm
    rw [he₁, he₂]
    exact ⟨rfl, ht⟩

/-! ### W3. Two runs of `rep` on a public cell: the mixed case is impossible (R14, R10, R17) -/
example (i : Nat) (c : Cmd) (σ σ₂ τ₂ : Store) (es₂ : List Ev) (n₂ : Nat) (hne : σ i ≠ 0)
    (hg : σ i = σ₂ i) (h₂ : Runs (.rep i c) σ₂ τ₂ es₂ n₂) (G : Prop)
    (k : ∀ σ₂' es₃ es₄ n₃ n₄, Runs c σ₂ σ₂' es₃ n₃ → Runs (.rep i c) σ₂' τ₂ es₄ n₄ → G) : G := by
  cases h₂ with
  | stop _ _ _ h0 =>
    rw [hg] at hne
    exact absurd h0 hne
  | go _ _ _ σ₂' _ es₃ es₄ n₃ n₄ _ h₃ h₄ => exact k σ₂' es₃ es₄ n₃ n₄ h₃ h₄

/-! ### W4. A loop on a secret cell leaks through its step count (R19, R20, R6, R7, R10, R21, R9)
Two stores that differ only in the secret cell 0: in the first the loop stops at once, in the
second it runs its body once. -/
example : ∃ (σ₁ σ₂ τ₁ τ₂ : Store) (es₁ es₂ : List Ev) (n₁ n₂ : Nat),
    agree vis₀ σ₁ σ₂ ∧ Runs (.rep 0 (.put 0 0)) σ₁ τ₁ es₁ n₁ ∧
    Runs (.rep 0 (.put 0 0)) σ₂ τ₂ es₂ n₂ ∧ n₁ ≠ n₂ := by
  refine ⟨fun _ => 0, set (fun _ => 0) 0 1, _, _, _, _, _, _, ?_,
    Runs.stop 0 _ _ rfl,
    Runs.go 0 _ _ _ _ _ _ _ _ (by decide) (Runs.put 0 0 _) (Runs.stop 0 _ _ rfl), ?_⟩
  · intro i hi
    by_cases h : i = 0
    · rw [h] at hi
      cases hi
    · simp only [set, if_neg h]
  · decide

end H150Guide
