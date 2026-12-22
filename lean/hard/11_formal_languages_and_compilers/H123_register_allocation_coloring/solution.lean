/- H123 | Register allocation by interference-graph coloring | 45-60 min | compiler pass, graph coloring, simulation, liveness, renaming, List.filter, decide
GOAL
  A program is a list of assignments `x := a`, run front to back by `exec`; a state gives every variable
  (a number) an integer. A processor has only a few registers, so a compiler gives every variable `x` a register
  `r x`, and several variables may share one. `rename r p` is the program `p` with registers for variables.
  Sharing is safe if no register is overwritten while its old value is still needed. A variable is live at a
  point of the program if its value there may still matter for `L`, the output variables. Chaitin's interference
  graph has an edge between two variables that must not share. `x := a` gives an edge from `x` to every other
  variable that is live after it, with one exception: after the move `x := z` both hold the same value, so `x` and
  `z` may share. An allocation that gives the two ends of every edge different registers is a coloring (`Proper`).
  Prove:
  (1) `rename_sim`: if `r` is a coloring and the registers hold the right values at the start, then the
      renamed program ends with the right outputs;
  (2) `alloc_correct`: the same from a real start. `load` writes the inputs into their registers, and the
      graph also has the edges between inputs (they are all live at the start);
  (3) `three_registers`: three registers are enough for `prog`, which has five variables.

GUIDE
  Entries R1–R25: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace H123

-- BEGIN SPEC
/-- A state gives every variable (a number) its value. -/
abbrev State := Nat → Int

/-- Expressions: constants, variables, sums, products. -/
inductive AExp where
  | num (n : Int)
  | var (x : Nat)
  | plus (a b : AExp)
  | times (a b : AExp)
  deriving DecidableEq

/-- The value of an expression in state `s`. -/
def aeval (s : State) : AExp → Int
  | .num n => n
  | .var x => s x
  | .plus a b => aeval s a + aeval s b
  | .times a b => aeval s a * aeval s b

/-- `s` with variable `x` set to `v`. -/
def update (s : State) (x : Nat) (v : Int) : State := fun y => if y = x then v else s y

/-- Straight-line code: a list of assignments `x := a`, run front to back. -/
abbrev Prog := List (Nat × AExp)

/-- The final state after running a program from a given state. -/
def exec : Prog → State → State
  | [], s => s
  | (x, a) :: p, s => exec p (update s x (aeval s a))

/-- The variables occurring in an expression. -/
def fv : AExp → List Nat
  | .num _ => []
  | .var x => [x]
  | .plus a b => fv a ++ fv b
  | .times a b => fv a ++ fv b

/-- Backward liveness: a superset of the variables whose initial values can influence the
    variables in `L` after running `p` (`fv a` is added even when `x` is dead). -/
def live : Prog → List Nat → List Nat
  | [], L => L
  | (x, a) :: p, L => (live p L).filter (· ≠ x) ++ fv a

/-- Put the register `r x` in place of every variable `x` of an expression. -/
def renameA (r : Nat → Nat) : AExp → AExp
  | .num n => .num n
  | .var x => .var (r x)
  | .plus a b => .plus (renameA r a) (renameA r b)
  | .times a b => .times (renameA r a) (renameA r b)

/-- The allocated program: every assigned and every read variable becomes its register. -/
def rename (r : Nat → Nat) : Prog → Prog
  | [] => []
  | (x, a) :: p => (r x, renameA r a) :: rename r p

/-- Chaitin's edges: `x := a` gives an edge from `x` to every other variable `z` that is live just
    after it, except when the assignment is the move `x := z`. -/
def interf : Prog → List Nat → List (Nat × Nat)
  | [], _ => []
  | (x, a) :: p, L =>
    ((live p L).filter (fun z => z ≠ x ∧ a ≠ .var z)).map (fun z => (x, z)) ++ interf p L

/-- An edge between any two different variables of the list. -/
def clique : List Nat → List (Nat × Nat)
  | [] => []
  | w :: zs => (zs.filter (· ≠ w)).map (fun z => (w, z)) ++ clique zs

/-- `r` is a coloring of the graph with edges `E`: the two ends of every edge get different registers. -/
abbrev Proper (r : Nat → Nat) (E : List (Nat × Nat)) : Prop := ∀ e ∈ E, r e.1 ≠ r e.2

/-- The whole interference graph: edges between the variables that are live at the start, and Chaitin's edges. -/
def graph (p : Prog) (L : List Nat) : List (Nat × Nat) := clique (live p L) ++ interf p L

/-- The register file before the run: the value `s z` of every listed `z` is written to register `r z`,
    the last one of the list first. All other registers hold 0. -/
def load (r : Nat → Nat) : List Nat → State → State
  | [], _ => fun _ => 0
  | w :: zs, s => update (load r zs s) (r w) (s w)

/-- `x1 := x0; x4 := x2 * x3; x4 := x1 * x0 + x4`, with inputs `x0`, `x2`, `x3`. -/
def prog : Prog :=
  [(1, .var 0), (4, .times (.var 2) (.var 3)), (4, .plus (.times (.var 1) (.var 0)) (.var 4))]

/-- With output `x4`: the move `x1 := x0` gives no edge between 1 and 0, although `x0` is live after it. -/
theorem interf_demo : interf prog [4] = [(1, 2), (1, 3), (4, 1), (4, 0)] := rfl
-- END SPEC

/- SKELETON · renameA_agree   (milestone 1: used by milestone 2)
  The registers hold the values of the variables of `a`. Then the renamed expression has the value of `a`.
  1. Induction on `a`:                                                          R1
       num:          both sides compute to the same number                      R2
       var:          `h`, used at this variable                                 R3 with R4
       plus, times:  unfold both functions by one step                          R5
                     Checkpoint (plus):
                       `⊢ aeval s' (renameA r a) + aeval s' (renameA r b) = aeval s a + aeval s b`
                     rewrite with each induction hypothesis. Each one has a premise about fewer variables;
                     get it from `h`                                            R6 with R4
-/
-- MILESTONE (optional: change or delete)
theorem renameA_agree {r : Nat → Nat} {s s' : State} {a : AExp}
    (h : ∀ z ∈ fv a, s' (r z) = s z) : aeval s' (renameA r a) = aeval s a := by
  induction a with
  | num n => rfl
  | var x => exact h x (by simp [fv])
  | plus a b iha ihb =>
    simp only [renameA, aeval]
    rw [iha fun z hz => h z (by simp [fv, hz]), ihb fun z hz => h z (by simp [fv, hz])]
  | times a b iha ihb =>
    simp only [renameA, aeval]
    rw [iha fun z hz => h z (by simp [fv, hz]), ihb fun z hz => h z (by simp [fv, hz])]

/- SKELETON · step_preserves   (milestone 2: used by `rename_sim`)
  Run one assignment on both sides, `x := a` on the variables and its renamed form on the registers. If the
  registers were right before it, they are right after it, for every variable that is still live.
  1. hv : both sides store the same number                                      R7, with milestone 1
     Its premise is about `fv a`; why are these variables live before `x := a`?   R4
  2. Take one variable `z` that is live after the assignment; rewrite with hv:  R8, rw
  3. Is `z` the assigned variable?                                              R9
       yes: replace `x` by `z`; both sides read the number just stored          R10, R11
       no:  hsz : the register of `z` was right before. (Why was `z` live before?)   R7, R4
            on the right side, `x` was written and `z` is read                  R12
              Checkpoint: `⊢ (if r z = r x then aeval s a else s' (r z)) = s z`
            Do `z` and `x` share a register? If there is an edge, no. When is there no edge?   R9
              `a` is the variable `z`: replace `a`. The two may share. Why does this do no harm?   R10, R13
              it is not:  hne : the registers differ, by the edge               R7, R14
                          so the write leaves the register of `z` alone         R12 with R15
-/
-- MILESTONE (optional: change or delete)
theorem step_preserves {r : Nat → Nat} {x : Nat} {a : AExp} {p : Prog} {L : List Nat}
    {s s' : State} (hr : Proper r (interf ((x, a) :: p) L))
    (h : ∀ z ∈ live ((x, a) :: p) L, s' (r z) = s z) :
    ∀ z ∈ live p L,
      update s' (r x) (aeval s' (renameA r a)) (r z) = update s x (aeval s a) z := by
  have hv : aeval s' (renameA r a) = aeval s a :=
    renameA_agree fun z hz => h z (by simp [live, hz])
  intro z hz
  rw [hv]
  by_cases hzx : z = x
  · subst hzx
    simp only [update, if_pos]
  · have hsz : s' (r z) = s z := h z (by simp [live, hz, hzx])
    simp only [update, if_neg hzx]
    by_cases hm : a = .var z
    -- WHY: after the move `x := z` there is no edge, so `r z = r x` is possible. Both branches of the `if`
    -- are then the value of `z`.
    · subst hm
      simp only [aeval, hsz, ite_self]
    · have hne : r x ≠ r z := hr (x, z) (by simp [interf, hz, hzx, hm])
      simp only [if_neg hne.symm]
      exact hsz

/- SKELETON · rename_sim
  1. Induction on `p`. The states change with every assignment. For which of them must the induction
     hypothesis hold?                                                           R16
       nil:   nothing runs, and nothing is live but `L`                         R3
       cons:  split the pair; use the induction hypothesis on the two runs after the first assignment   R17, R18
              Its two premises become goals:
                the coloring:  the edges of `p` are among the edges of the whole program   R4
                the registers: milestone 2                                      R3
-/
-- BEGIN SPEC
theorem rename_sim (r : Nat → Nat) (p : Prog) (L : List Nat) (s s' : State)
    (hr : Proper r (interf p L)) (h : ∀ z ∈ live p L, s' (r z) = s z) :
    ∀ y ∈ L, exec (rename r p) s' (r y) = exec p s y :=
-- END SPEC
  by
    induction p generalizing s s' with
    | nil => exact h
    | cons xa p ih =>
      obtain ⟨x, a⟩ := xa
      apply ih
      · exact fun e he => hr e (by simp [interf, he])
      · exact step_preserves hr h

/- SKELETON · load_correct   (milestone 3: used by `alloc_correct`)
  If different variables of the list `zs` have different registers, then `load` puts all their values in place.
  1. Induction on `zs`:                                                         R16
       nil:   no `z` is in the empty list                                       R8, R19
       cons:  the list is now `w :: zs`, and `w` is written last. Take one `z`; is it `w`?   R8, R9
         yes: replace `w` by `z`; evaluate the write                            R10, R11
         no:  hz'  : `z` is in the rest of the list                             R7, R20
              hne  : `w` and `z` have different registers. Which edge says so?   R7, R14
              evaluate the write, which misses the register of `z`              R12 with R15
                Checkpoint: `⊢ load r zs s (r z) = s z`
              use the induction hypothesis; its premise is about fewer edges    R3, R4
-/
-- MILESTONE (optional: change or delete)
theorem load_correct {r : Nat → Nat} {zs : List Nat} (hr : Proper r (clique zs)) (s : State) :
    ∀ z ∈ zs, load r zs s (r z) = s z := by
  induction zs with
  | nil => intro z hz; contradiction
  | cons w zs ih =>
    intro z hz
    by_cases hzw : z = w
    · subst hzw
      simp only [load, update, if_pos]
    · have hz' : z ∈ zs := by simpa [hzw] using hz
      have hne : r w ≠ r z := hr (w, z) (by simp [clique, hz', hzw])
      simp only [load, update, if_neg hne.symm]
      exact ih (fun e he => hr e (by simp [clique, he])) z hz'

/- SKELETON · alloc_correct
  1. This is `rename_sim` for one particular start state of the registers:      R21
       Two premises are left. The graph is `clique … ++ interf …`, and `r` is a coloring of all of it.
         the coloring for `rename_sim`: the right part of the graph             R22
         the registers at the start:    milestone 3, with the left part of the graph   R3, R22
-/
-- BEGIN SPEC
theorem alloc_correct (r : Nat → Nat) (p : Prog) (L : List Nat) (hr : Proper r (graph p L)) (s : State) :
    ∀ y ∈ L, exec (rename r p) (load r (live p L) s) (r y) = exec p s y :=
-- END SPEC
  by
    apply rename_sim
    · exact fun e he => hr e (List.mem_append_right _ he)
    · exact load_correct (fun e he => hr e (List.mem_append_left _ he)) s

/- SKELETON · three_registers
  1. On paper: `interf_demo` lists Chaitin's edges. Add the edges between the inputs, then give each of the
     variables 0 to 4 one of the registers 0, 1, 2. Which two variables have to share?
  2. Write your table as a function, and give it as the witness:                R23, R24
  3. First part: a concrete graph and a concrete table, so let Lean check every edge:   R25
     Second part: `alloc_correct`. Its remaining premises have no variables:    R3, R25
-/
-- BEGIN SPEC
/-- `Fin 3` is the type of the numbers 0, 1, 2, and `(reg x).val` is `reg x` as a natural number. -/
theorem three_registers : ∃ reg : Nat → Fin 3,
    Proper (fun x => (reg x).val) (graph prog [4]) ∧
    ∀ s : State, exec (rename (fun x => (reg x).val) prog)
      (load (fun x => (reg x).val) (live prog [4]) s) (reg 4).val = exec prog s 4 :=
-- END SPEC
  by
    refine ⟨fun x => [0, 0, 1, 2, 1].getD x 0, ?_, ?_⟩
    · decide
    · exact fun s => alloc_correct _ prog [4] (by decide) s 4 (by decide)

end H123

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compare the two runs step by step. The relation between them is "for every variable `z` that is live now, the
    register `r z` holds the value of `z`". Dead variables may be wrong, since nobody reads them. One assignment
    changes one variable and one register, so only the variables that share this register can become wrong.
H2. `step_preserves`: first `hv : aeval s' (renameA r a) = aeval s a` (milestone 1). For a live `z`, three cases:
      `z = x`             both sides are the new value                          (R10, R11)
      `a = .var z`        there may be no edge, but the new value is the value of `z`   (R13)
      neither             `hne : r x ≠ r z := hr (x, z) …`                      (R14)
    `rename_sim`: `induction p generalizing s s' with` (R16), then `apply ih` (R18) and milestone 2.
    `load_correct`: `induction zs with`; for `z ≠ w` use the edge `(w, z)` of the clique (R14).
    `alloc_correct`: `apply rename_sim` (R21), then `load_correct` for the start.
    `three_registers`: the inputs 0, 2, 3 are live together, so they need three registers. Variable 1 has edges to 2
    and 3, so it shares with 0. That is allowed because `x1 := x0` is a move.
H3. Membership goals: `by simp [live, hz]` for `z ∈ fv a`, `by simp [live, hz, hzx]` for `z ≠ x`, and for the edge
    `by simp [interf, hz, hzx, hm]` with `hm : ¬a = .var z`.
    Case `a = .var z`: `subst hm; simp only [aeval, hsz, ite_self]`.
    `load_correct`, `z ≠ w`: `have hz' : z ∈ zs := by simpa [hzw] using hz`,
    `have hne : r w ≠ r z := hr (w, z) (by simp [clique, hz', hzw])`, `simp only [load, update, if_neg hne.symm]`,
    `exact ih (fun e he => hr e (by simp [clique, he])) z hz'`.
    `alloc_correct`: `load_correct (fun e he => hr e (List.mem_append_left _ he)) s`.
    `three_registers`: `refine ⟨fun x => [0, 0, 1, 2, …].getD x 0, ?_, ?_⟩`, where `…` differs from 0; then `decide`
    and `alloc_correct _ prog [4] (by decide) s 4 (by decide)`.
-/
