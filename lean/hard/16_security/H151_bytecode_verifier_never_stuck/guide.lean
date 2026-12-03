/- Guide for H151 (Bytecode verifier never stuck).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P`, `Q` and `G` stand for "the rest of your goal": the step changes only the part shown. A
hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
The entries work on toy objects (cells `Cell` with kinds `Kind`, operations `Op` with `Op.run` and
`Op.sig`, configurations `Cfg`, the toy path relation `Steps` with `bump`, the toy program `prog`
with `done`, and the toy Bool check `allBelow`), NOT on the exercise's `Val`, `Ty`, `Instr`,
`exec`, `transfer`, `State`, `Reach`, `step`, `halted` and `check`; every tactic behaves the same
way on both.
Part W: worked combinations on the toy objects.
Assumed: Lean basics (E001–E033) and M254. Core Lean only.
-/

namespace H151Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- A toy cell holds a number or a flag. -/
inductive Cell where
  | num (k : Nat)
  | flag (b : Bool)

/-- The kind of a cell. -/
inductive Kind where
  | num
  | flag
  deriving DecidableEq

def Cell.kind : Cell → Kind
  | .num _ => .num
  | .flag _ => .flag

/-- Toy operations: push a number, add the top two numbers, test a flag, stop. -/
inductive Op where
  | put (k : Nat)
  | sum2
  | test (t : Nat)
  | stop

/-- A toy configuration: a location and a list of cells (top = head). -/
structure Cfg where
  loc : Nat
  cells : List Cell

/-- One operation at location `l`; `none` when the cells have the wrong shape, and for `stop`. -/
def Op.run : Op → Nat → List Cell → Option Cfg
  | .put k, l, cs => some ⟨l + 1, .num k :: cs⟩
  | .sum2, l, .num a :: .num b :: cs => some ⟨l + 1, .num (a + b) :: cs⟩
  | .test t, l, .flag b :: cs => some ⟨if b then l + 1 else t, cs⟩
  | _, _, _ => none

/-- What an operation does to the kinds of the cells. -/
def Op.sig : Op → List Kind → Option (List Kind)
  | .put _, ks => some (.num :: ks)
  | .sum2, .num :: .num :: ks => some (.num :: ks)
  | .test _, .flag :: ks => some ks
  | .stop, ks => some ks
  | _, _ => none

/-- `Steps f a b`: from `a`, zero or more `f`-steps reach `b`. -/
inductive Steps (f : Nat → Option Nat) (a : Nat) : Nat → Prop where
  | here : Steps f a a
  | more {b c : Nat} : Steps f a b → f b = some c → Steps f a c

/-- Count up to 3, then stop. -/
def bump (n : Nat) : Option Nat := if n < 3 then some (n + 1) else none

def prog : List Op := [.put 1, .sum2, .stop]

/-- Location `l` of `ops` holds `stop`. -/
def done (ops : List Op) (l : Nat) : Prop := ops[l]? = some .stop

/-- `f` holds at every index below `n`. -/
def allBelow (n : Nat) (f : Nat → Bool) : Bool := (List.range n).all f

/-! # Part R · Reference entries -/

/-! ## A concrete run -/

/-! ### R1. `refine ⟨w, ?_, ?_, ?_⟩` · goal `∃ x, A x ∧ B x ∧ C x` → three goals about `w` -/
example (A B C : Nat → Prop) (w : Nat) (ha : A w) (hb : B w) (hc : C w) :
    ∃ x, A x ∧ B x ∧ C x := by
  refine ⟨w, ?_, ?_, ?_⟩
  exact ha
  exact hb
  exact hc

/-! ### R2. `exact .more (.more .here rfl) rfl` · closes a derivation built from constructors
The last step is the outermost constructor. Each `bump b = some c` premise is a computation, so
`rfl` proves it. -/
example : Steps bump 0 2 := by
  exact .more (.more .here rfl) rfl

/-! ### R3. `simp [done, prog]` · closes `¬ done prog 1`
`simp` unfolds both names, looks up index 1 of the literal list (`Op.sum2`) and sees that two
different constructors are not equal. -/
example : ¬ done prog 1 := by
  simp [done, prog]

/-! ## From Bool to Prop -/

/-! ### R4. `unfold allBelow at h` · context: a defined name in `h` → its body
`unfold allBelow` (no `at`) does the same in the goal. -/
example (n : Nat) (f : Nat → Bool) (h : allBelow n f = true) (Q : Prop)
    (k : (List.range n).all f = true → Q) : Q := by
  unfold allBelow at h
  exact k h

/-! ### R5. `Bool.and_eq_true` · `(a && b) = true ↔ a = true ∧ b = true` · context -/
example (a b : Bool) (h : (a && b) = true) (Q : Prop) (k : a = true ∧ b = true → Q) : Q := by
  simp only [Bool.and_eq_true] at h
  exact k h

/-! ### R6. `decide_eq_true_eq` · `decide p = true` → `p` · context -/
example (m n : Nat) (h : decide (m < n) = true) (Q : Prop) (k : m < n → Q) : Q := by
  simp only [decide_eq_true_eq] at h
  exact k h

/-! ### R7. `List.all_eq_true` · `l.all f = true ↔ ∀ x, x ∈ l → f x = true` · context -/
example (l : List Nat) (f : Nat → Bool) (h : l.all f = true) (Q : Prop)
    (k : (∀ x, x ∈ l → f x = true) → Q) : Q := by
  simp only [List.all_eq_true] at h
  exact k h

/-! ### R8. `List.mem_range` · `m ∈ List.range n ↔ m < n` · context -/
example (n : Nat) (f : Nat → Bool) (h : ∀ x, x ∈ List.range n → f x = true) (Q : Prop)
    (k : (∀ x, x < n → f x = true) → Q) : Q := by
  simp only [List.mem_range] at h
  exact k h

/-! ## Splitting a `match` in a hypothesis -/

/-! ### R9. `split at h` · goal list: one goal per arm of the `match` in `h`
In each goal `h` holds that arm's value, and `heq✝` says which arm was taken. (When the matched
term is a plain variable, `split` substitutes it instead.) -/
example (f : Nat → Option Nat) (n : Nat)
    (h : (match f n with | none => false | some m => decide (m < 5)) = true) (G : Prop)
    (k0 : false = true → G) (k1 : ∀ m, f n = some m → decide (m < 5) = true → G) : G := by
  split at h
  exact k0 h
  exact k1 _ ‹_› h

/-! ### R10. `next m hm => …` · focuses the first goal and names its inaccessible variables
The names go to the LAST inaccessible variables, in order: here `m✝` and `heq✝`. `next => tac`
(no names) just focuses. `rename_i m hm` names them without opening a block, so the infoview
shows the result. -/
example (f : Nat → Option Nat) (n : Nat)
    (h : (match f n with | none => false | some m => decide (m < 5)) = true) (G : Prop)
    (k0 : false = true → G) (k1 : ∀ m, f n = some m → decide (m < 5) = true → G) : G := by
  split at h
  next => exact k0 h
  rename_i m hm
  exact k1 m hm h

/-! ### R11. `obtain ⟨a, b, -⟩ := h` · context: take an `∃`/`∧` apart; `-` drops a part
The same anonymous constructor builds one: `exact ⟨w, ha, hb⟩`. -/
example (A B C : Nat → Prop) (h : ∃ x, A x ∧ B x ∧ C x) (Q : Prop) (k : ∀ x, A x → B x → Q) :
    Q := by
  obtain ⟨x, ha, hb, -⟩ := h
  exact k x ha hb

/-- Building: the witness first, then one proof per conjunct, in the statement's order. -/
example (A B C : Nat → Prop) (w : Nat) (ha : A w) (hb : B w) (hc : C w) :
    ∃ x, A x ∧ B x ∧ C x := by
  exact ⟨w, ha, hb, hc⟩

/-- `&&` and `∧` nest to the LEFT as written: `(a && b) && c` becomes `(… ∧ …) ∧ …`, so the
pattern nests the same way. -/
example (a b c : Bool) (h : (a && b && c) = true) (Q : Prop) (k : a = true → b = true → Q) :
    Q := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hb⟩, -⟩ := h
  exact k ha hb

/-! ## One operation at a time -/

/-! ### R12. `unfold Op.run at h` · context: a function defined by pattern matching → a `match` on
ALL its arguments, one arm per equation, the catch-all `x, x_1, x_2 => none` last -/
example (o : Op) (l : Nat) (cs : List Cell) (c : Cfg) (h : o.run l cs = some c) (Q : Prop)
    (k : ∀ x : Option Cfg, x = some c → Q) : Q := by
  unfold Op.run at h
  exact k _ h

/-! ### R13. `cases h` on `h : some a = some c` · `c` is replaced by `a` everywhere
On an impossible equation (`none = some c`, `false = true`) it closes the goal instead. -/
example (a c : Cfg) (h : some a = some c) (P : Cfg → Prop) (k : P a) : P c := by
  cases h
  exact k

example (c : Cfg) (h : none = some c) (G : Prop) : G := by
  cases h

example (h : false = true) (G : Prop) : G := by
  cases h

/-! ### R14. `simp [Op.sig, Cell.kind] at h` · context: compute in `h`
`h` becomes an equation, or `False`, which closes the goal. `at h ⊢` simplifies the goal too. -/
example (a b : Nat) (cs : List Cell) (ks : List Kind)
    (h : Op.sum2.sig ((Cell.num a :: Cell.num b :: cs).map Cell.kind) = some ks) (Q : Prop)
    (k : Kind.num :: cs.map Cell.kind = ks → Q) : Q := by
  simp [Op.sig, Cell.kind] at h
  exact k h

example (b : Bool) (cs : List Cell) (ks : List Kind)
    (h : Op.sum2.sig ((Cell.flag b :: cs).map Cell.kind) = some ks) (G : Prop) : G := by
  simp [Op.sig, Cell.kind] at h

/-! ### R15. `subst h` · `h : t = ks` with `ks` a local variable: `ks` → `t` everywhere -/
example (cs : List Cell) (ks : List Kind) (h : Kind.num :: cs.map Cell.kind = ks)
    (P : List Kind → Prop) (k : P (Kind.num :: cs.map Cell.kind)) : P ks := by
  subst h
  exact k

/-! ### R16. `split` · goal list: an `if c then x else y` in the goal → the `then` goal with
`h✝ : c` and the `else` goal with `h✝ : ¬c` -/
example (b : Bool) (l t : Nat) (P : Nat → Prop) (k1 : P (l + 1)) (k2 : P t) :
    P (if b = true then l + 1 else t) := by
  split
  exact k1
  exact k2

/-! ### R17. `all_goals (try split)` · goal list: splits the goals that have an `if`, leaves the rest
`try t` runs `t` and does nothing when `t` fails. -/
example (b : Bool) (l t : Nat) (P : Nat → Prop) (k1 : P (l + 1)) (k2 : P t) :
    P (l + 1) ∧ P (if b = true then l + 1 else t) := by
  constructor
  all_goals (try split)
  exact k1
  exact k1
  exact k2

/-! ## Every operation, every shape -/

/-! ### R18. `cases o` · goal list: one goal per constructor of `Op` -/
example (P : Op → Prop) (h1 : ∀ k, P (.put k)) (h2 : P .sum2) (h3 : ∀ t, P (.test t))
    (h4 : P .stop) (o : Op) : P o := by
  cases o
  exact h1 _
  exact h2
  exact h3 _
  exact h4

/-! ### R19. `rcases cs with _ | ⟨_ | _, cs⟩` · goal list: the list is empty, or its head is
each constructor of `Cell`
`_ | ⟨hd, tl⟩` splits the list; the head pattern `_ | _` splits the cell. Nest once more for
the second cell: `_ | ⟨_ | _, _ | ⟨_ | _, cs⟩⟩`. -/
example (P : List Cell → Prop) (h0 : P []) (h1 : ∀ k cs, P (.num k :: cs))
    (h2 : ∀ b cs, P (.flag b :: cs)) (cs : List Cell) : P cs := by
  rcases cs with _ | ⟨_ | _, cs⟩
  exact h0
  exact h1 _ _
  exact h2 _ _

/-! ## Programs: one lookup, a rewrite, a run -/

/-! ### R20. `simp only [f, ho] at h` · context: `f`'s body is a `match` on `e`, and with
`ho : e = some o` the `match` reduces to the `some` arm -/
def fetchRun (ops : List Op) (c : Cfg) : Option Cfg :=
  match ops[c.loc]? with
  | some o => o.run c.loc c.cells
  | none => none

example (ops : List Op) (c d : Cfg) (o : Op) (ho : ops[c.loc]? = some o)
    (h : fetchRun ops c = some d) (Q : Prop) (k : o.run c.loc c.cells = some d → Q) : Q := by
  simp only [fetchRun, ho] at h
  exact k h

/-! ### R21. `rw [← e] at h` · context: with `e : x = y`, `y` → `x` inside `h` -/
example (o : Op) (cs : List Cell) (ks out : List Kind) (e : cs.map Cell.kind = ks)
    (h : o.sig ks = some out) (Q : Prop) (k : o.sig (cs.map Cell.kind) = some out → Q) : Q := by
  rw [← e] at h
  exact k h

/-! ### R22. `induction hs with | here => … | more _ hf ih => …` · goal list: one goal per rule
of `Steps`; `more` gives the earlier derivation (`_`), the step `hf` and the IH `ih` -/
example (f : Nat → Option Nat) (Q : Nat → Prop) (h0 : Q 0)
    (hstep : ∀ b c, Q b → f b = some c → Q c) (b : Nat) (hs : Steps f 0 b) : Q b := by
  induction hs with
  | here => ?_
  | more _ hf ih => ?_
  exact h0
  exact hstep _ _ ih hf

/-! ## Two outcomes -/

/-! ### R23. `by_cases hh : o = .stop` · goal list: the same goal with `hh : o = Op.stop` and with
`hh : ¬o = Op.stop` -/
example (o : Op) (G : Prop) (k1 : o = .stop → G) (k2 : o ≠ .stop → G) : G := by
  by_cases hh : o = .stop
  exact k1 hh
  exact k2 hh

/-! ### R24. `left` / `right` · goal `A ∨ B` → `A` / `B` -/
example (A B : Prop) (hb : B) : A ∨ B := by
  right
  exact hb

/-! # Part W · Worked combinations -/

/-! ### W1. A concrete path that ends: R1, R2, then `rfl` -/
example : ∃ n, Steps bump 0 n ∧ n ≠ 0 ∧ bump n = none := by
  refine ⟨3, ?_, ?_, ?_⟩
  · exact .more (.more (.more .here rfl) rfl) rfl
  · decide
  · rfl

/-! ### W2. Bool check → one index: R4, R5–R8, R11 -/
example (n m : Nat) (f : Nat → Bool) (h : (decide (0 < n) && allBelow n f) = true)
    (hm : m < n) : f m = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, h⟩ := h
  unfold allBelow at h
  simp only [List.all_eq_true, List.mem_range] at h
  exact h m hm

/-! ### W3. A run stays in bounds and keeps the count `sig` predicts: R12, R9, R13, R14, R15, R17
If `l + 1 ≤ n` and every `test` target is at most `n`, a successful run lands at a location at most
`n`, and it leaves as many cells as `sig` gives kinds. Without the `split`, the `test` goal stops at
`(if b✝ = true then l + 1 else t✝) ≤ n`. -/
example (o : Op) (l n : Nat) (cs : List Cell) (c : Cfg) (ks : List Kind)
    (h : o.run l cs = some c) (hk : o.sig (cs.map Cell.kind) = some ks)
    (hl : l + 1 ≤ n) (ht : ∀ t, o = .test t → t ≤ n) :
    c.loc ≤ n ∧ c.cells.length = ks.length := by
  unfold Op.run at h
  split at h <;> cases h <;> simp [Op.sig, Cell.kind] at hk <;> subst hk
  all_goals (try split) <;> simp [hl, ht]

/-! ### W4. A run that succeeds had a kind-correct stack: R18, R19, R14
The converse direction: if `run` gives a configuration, `sig` accepts the cells' kinds. -/
example (o : Op) (l : Nat) (cs : List Cell) (c : Cfg)
    (h : o.run l cs = some c) : ∃ ks, o.sig (cs.map Cell.kind) = some ks := by
  cases o <;> rcases cs with _ | ⟨_ | _, _ | ⟨_ | _, cs⟩⟩ <;>
    simp [Op.sig, Op.run, Cell.kind] at h ⊢

end H151Guide
