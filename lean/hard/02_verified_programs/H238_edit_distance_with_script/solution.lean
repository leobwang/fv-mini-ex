/- H238 | Edit distance with an optimal script | 1-2 h | inductive relation, induction on a derivation, dynamic programming table, List.drop, fun_induction, min, omega, optimality [R25]
GOAL
  An edit script turns a word `a` into a word `b`, reading both from the front. `keep` moves past one equal letter,
  `sub c` replaces the next letter of `a` by `c`, `ins c` inserts `c`, `del` deletes the next letter of `a`.
  `Edits ops a b` says that the script `ops` turns `a` into `b`. `cost ops` counts every step except `keep`.
  `editScript a b` returns a number and a script. It fills a table `T` (dynamic programming): row `i` belongs to `a`
  without its first `i` letters, column `j` to `b` without its first `j` letters, and `T[i]![j]!` is the cell in
  row `i`, column `j`. Then `trace` walks from cell (0, 0) to the ends of both words and writes down the steps.
  Prove that the script turns `a` into `b` and costs the returned number, and that no script from `a` to `b` is
  cheaper.

GUIDE
  Entries R1–R24: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace H238

-- BEGIN SPEC
/-- One edit step, acting on the front of the word that is left. -/
inductive Op (α : Type) where
  | keep
  | sub (c : α)
  | ins (c : α)
  | del
  deriving DecidableEq, Repr

/-- `Edits ops a b`: the script `ops` turns the word `a` into the word `b`. -/
inductive Edits {α : Type} : List (Op α) → List α → List α → Prop
  | nil : Edits [] [] []
  | keep {x ops a b} : Edits ops a b → Edits (.keep :: ops) (x :: a) (x :: b)
  | sub {x c ops a b} : Edits ops a b → Edits (.sub c :: ops) (x :: a) (c :: b)
  | ins {c ops a b} : Edits ops a b → Edits (.ins c :: ops) a (c :: b)
  | del {x ops a b} : Edits ops a b → Edits (.del :: ops) (x :: a) b

/-- Every step costs 1, except `keep`. -/
def cost {α : Type} : List (Op α) → Nat
  | [] => 0
  | .keep :: ops => cost ops
  | _ :: ops => cost ops + 1

variable {α : Type} [DecidableEq α]

/-- The row of the empty word: `|b|`, …, `1`, `0`. -/
def lastRow : List α → List Nat
  | [] => [0]
  | _ :: b => (b.length + 1) :: lastRow b

/-- The row of `x :: a` from the row `below` of `a`, computed from the right end. -/
def nextRow (x : α) : List α → List Nat → List Nat
  | y :: b, down :: diag :: below =>
    match nextRow x b (diag :: below) with
    | right :: row => min (diag + if x = y then 0 else 1) (min (down + 1) (right + 1)) :: right :: row
    | [] => []
  | _, below => below.map (· + 1)

/-- One row for every suffix of `a`, longest suffix first; each row is computed once. -/
def table (b : List α) : List α → List (List Nat)
  | [] => [lastRow b]
  | x :: a =>
    match table b a with
    | below :: rows => nextRow x b below :: below :: rows
    | [] => []

/-- Walk from cell `(i, j)` to the end of both words and write down the steps. -/
def trace (T : Array (Array Nat)) : List α → List α → Nat → Nat → List (Op α)
  | [], b, _, _ => b.map .ins
  | a, [], _, _ => a.map fun _ => .del
  | x :: a, y :: b, i, j =>
    if x = y ∧ T[i]![j]! = T[i + 1]![j + 1]! then .keep :: trace T a b (i + 1) (j + 1)
    else if T[i]![j]! = T[i + 1]![j + 1]! + 1 then .sub y :: trace T a b (i + 1) (j + 1)
    else if T[i]![j]! = T[i + 1]![j]! + 1 then .del :: trace T a (y :: b) (i + 1) j
    else .ins y :: trace T (x :: a) b i (j + 1)
termination_by a b => a.length + b.length

/-- The distance, read from the first cell of the table, and a script of that cost. -/
def editScript (a b : List α) : Nat × List (Op α) :=
  let T := ((table b a).map List.toArray).toArray
  (T[0]![0]!, trace T a b 0 0)
-- END SPEC

/- The proofs go through a recurrence that `editScript` never computes: `ed a b`, the cheapest way to go on when
   `a` and `b` are left. Milestones 1 and 2 say that no script beats `ed`; 3 and 4 say that the table holds `ed`;
   5 says that the walk pays exactly `ed`. Both definitions are outside the spec: change them if you like. -/

/-- The edit distance as a recurrence. -/
def ed : List α → List α → Nat
  | [], b => b.length
  | _ :: a, [] => a.length + 1
  | x :: a, y :: b =>
    min (ed a b + if x = y then 0 else 1) (min (ed a (y :: b) + 1) (ed (x :: a) b + 1))
termination_by a b => a.length + b.length

/-- The distances from `a` to every suffix of `b`, longest first: what the row of `a` should be. -/
def row (a : List α) : List α → List Nat
  | [] => [ed a []]
  | y :: b => ed a (y :: b) :: row a b

theorem ed_nil (a : List α) : ed a [] = a.length := by
  cases a <;> simp only [ed, List.length]

/- SKELETON · ed_step   (milestone 1: used by milestone 2)
  One letter more, in either word, costs at most 1 more.
  0. A small lemma of your own, `ed_nil`: `ed a [] = a.length`. Cases on `a`:                R6
  1. Split the `∧`. First half: cases on `b`; second half: cases on `a`.
     Empty list: `simp` with `ed_nil`, or with `ed`                                          R6
     Otherwise unfold ONE call of `ed`, the one with two nonempty words:                     R1
       Checkpoint, first half, `b` is now `z :: b`:
         `⊢ min (ed a b + if x = z then 0 else 1) (min (ed a (z :: b) + 1) (ed (x :: a) b + 1)) ≤
              ed a (z :: b) + 1`
     One of the three numbers under `min` is the right side:                                 R2
-/
-- MILESTONE (optional: change or delete)
theorem ed_step (x y : α) (a b : List α) :
    ed (x :: a) b ≤ ed a b + 1 ∧ ed a (y :: b) ≤ ed a b + 1 := by
  constructor
  · cases b with
    | nil => simp [ed_nil]
    | cons z b => rw [ed]; omega
  · cases a with
    | nil => simp [ed]
    | cons z a => rw [ed]; omega

/- SKELETON · lower   (milestone 2: used by editScript_optimal)
  No script is cheaper than `ed`.
  1. Induction on the derivation `h`, not on the lists: one case per rule of `Edits`:        R3
  2. nil: both sides are 0                                                                   R6
     keep: unfold `ed` and `cost`; the test is `x = x`                                       R1, R4, R2
     sub: unfold both; the script may replace a letter by the same letter, so the test
          `x = c` has two possible answers                                                   R6, R5, R2
     ins, del: do not unfold `ed`. Take the half of milestone 1 that fits; unfold `cost`     R6, R2
       Checkpoint, ins:
         `ih : ed a b ≤ cost ops, s : ed a (c :: b) ≤ ed a b + 1 ⊢ ed a (c :: b) ≤ cost ops + 1`
-/
-- MILESTONE (optional: change or delete)
theorem lower (a b : List α) (ops : List (Op α)) (h : Edits ops a b) : ed a b ≤ cost ops := by
  induction h with
  | nil => simp [ed]
  | keep h ih => rw [ed, if_pos rfl, cost]; omega
  -- WHY: `sub c` is allowed on an equal letter (at cost 1), so the test `x = c` stays open.
  | @sub x c ops a b h ih => simp only [ed, cost]; split <;> omega
  | @ins c ops a b h ih => have s := (ed_step c c a b).2; simp only [cost]; omega
  | @del x ops a b h ih => have s := (ed_step x x a b).1; simp only [cost]; omega

theorem lastRow_eq (b : List α) : lastRow b = row [] b := by
  induction b with
  | nil => simp [lastRow, row, ed]
  | cons y b ih => simp [lastRow, row, ed, ih]

/- SKELETON · nextRow_eq   (milestone 3: used by milestone 4)
  1. Induction on `b`. nil: `simp` with the definitions and `ed_nil`                         R6
  2. cons: `nextRow` looks at the first TWO cells of the row below. The second one is visible only when you
     know whether the rest of `b` is empty, so split it too. Rest empty: as for nil, with `ed`   R6
  3. Rest nonempty: unfold `row` in `ih` and in the goal, or `ih` does not match:            R7
       Checkpoint:
         `ih : nextRow x (z :: b) (ed a (z :: b) :: row a b) = ed (x :: a) (z :: b) :: row (x :: a) b`
     Now unfold `nextRow`; `ih` decides the `match`, and `ed` unfolds to the new cell        R6, with `ih`
     Unfold `ed` with `simp only`, not with `rw`: several calls fit, and `rw` takes another one than the new cell
-/
-- MILESTONE (optional: change or delete)
theorem nextRow_eq (x : α) (a b : List α) : nextRow x b (row a b) = row (x :: a) b := by
  induction b with
  | nil => simp [nextRow, row, ed_nil]
  | cons y b ih =>
    cases b with
    | nil => simp [nextRow, row, ed, ed_nil]
    | cons z b => simp only [row] at ih ⊢; simp only [nextRow, ih, ed]

theorem row_get (a b : List α) (j : Nat) (hj : j ≤ b.length) :
    (row a b)[j]? = some (ed a (b.drop j)) := by
  induction b generalizing j with
  | nil => obtain rfl : j = 0 := by simpa using hj
           simp [row]
  | cons y b ih =>
    cases j with
    | zero => simp [row]
    | succ j => simpa [row] using ih j (by simpa using hj)

theorem table_get (a b : List α) (i : Nat) (hi : i ≤ a.length) :
    (table b a)[i]? = some (row (a.drop i) b) := by
  induction a generalizing i with
  | nil => obtain rfl : i = 0 := by simpa using hi
           simp [table, lastRow_eq]
  | cons x a ih =>
    -- WHY: `table` matches on the table of `a`; `h0` says that its first row is `row a b`.
    have h0 := ih 0 (Nat.zero_le _)
    cases hT : table b a with
    | nil => simp [hT] at h0
    | cons below rows =>
      simp only [hT] at h0 ih
      obtain rfl : below = row a b := by simpa using h0
      simp only [table, hT, nextRow_eq]
      cases i with
      | zero => simp
      | succ i => simpa using ih i (by simpa using hi)

/- SKELETON · cell   (milestone 4: used by both theorems)
  Two lemmas of your own first; then they are put together.
  1. `row_get`: for j ≤ b.length, `(row a b)[j]? = some (ed a (b.drop j))`.
     Induction on `b`, for every `j`:                                                        R8
       nil: `j` is 0                                                                         R9
       cons: cases on `j`; zero is the head of the row, succ is `ih`                         R10, R11
  2. `table_get`: for i ≤ a.length, `(table b a)[i]? = some (row (a.drop i) b)`.
     Induction on `a`, for every `i`:                                                        R8
       nil: `i` is 0. The only row is `lastRow b`, and `lastRow b = row [] b` is one more
            small lemma, by induction on `b`                                                 R9, R6
       cons: a. `h0`: `ih` at 0. It says that the first row of `table b a` is `row a b`      `have`
             b. `table b (x :: a)` matches on `table b a`: cases on that value, with an
                equation. Empty: h0 is impossible                                            R12
             c. Put the equation into h0 and ih; h0 gives the value of the first row         `simp only … at`, R13
             d. Unfold `table`, with the equation and milestone 3                            R12
                Checkpoint:
                  `⊢ (row (x :: a) b :: row a b :: rows)[i]? = some (row (List.drop i (x :: a)) b)`
             e. Cases on `i`: the new row, or `ih`                                           R10, R11
  3. The milestone: 1 and 2 as facts; `simp` turns both `[ ]!` into `[ ]?` and uses them     R14, R15
-/
-- MILESTONE (optional: change or delete)
theorem cell (a b : List α) (i j : Nat) (hi : i ≤ a.length) (hj : j ≤ b.length) :
    ((table b a).map List.toArray).toArray[i]![j]! = ed (a.drop i) (b.drop j) := by
  have h1 := table_get a b i hi
  have h2 := row_get (a.drop i) b j hj
  simp [h1, h2]

theorem insAll {β : Type} (b : List β) : Edits (b.map .ins) [] b ∧ cost (b.map .ins) = b.length := by
  induction b with
  | nil => exact ⟨.nil, rfl⟩
  | cons y b ih => exact ⟨.ins ih.1, by simp [cost, ih.2]⟩

theorem delAll {β : Type} (a : List β) :
    Edits (a.map fun _ => .del) a [] ∧ cost (a.map fun _ => (.del : Op β)) = a.length := by
  induction a with
  | nil => exact ⟨.nil, rfl⟩
  | cons x a ih => exact ⟨.del ih.1, by simp [cost, ih.2]⟩

theorem drop_cons {β : Type} {x : β} {l l₀ : List β} {i : Nat} (h : x :: l = l₀.drop i) :
    i + 1 ≤ l₀.length ∧ l = l₀.drop (i + 1) := by
  constructor
  · have h1 := congrArg List.length h
    simp only [List.length_cons, List.length_drop] at h1
    omega
  · have h2 := congrArg List.tail h
    simpa using h2

/- SKELETON · trace_spec   (milestone 5: used by editScript_valid)
  hT: every cell of `T` holds `ed` of the two suffixes that belong to it. ha, hb: `a` and `b` are the suffixes
  at the walk's position (i, j).
  0. Small lemmas of your own:
       the script `b.map .ins` builds `b` from `[]` and costs `b.length`: induction on `b`   R16, R6
       the script `a.map fun _ => .del` turns `a` into `[]` and costs `a.length`: induction on `a`.
         Under `cost`, write `(.del : Op β)` for letters of type `β`: a `del` names no letter   R16, R6
       `drop_cons`: `x :: l = l₀.drop i` gives `i + 1 ≤ l₀.length` and `l = l₀.drop (i + 1)`.
         Take the length of both sides, and the tail of both sides                           R17, R18
  1. Induction along `trace`, with hi, hj, ha, hb in the context. Six cases:                 R19
  2. case1, case2 (one word is empty): the first two small lemmas, and `ed` of an empty word   R6
  3. case3 to case6, all in the same way:
       `drop_cons` for each word that gets shorter; then `ih` for the next cell              `obtain`
       (case6 needs `drop_cons` for both words: only `b` gets shorter, but its tests read row i + 1 too)
       turn the cells in the tests into `ed` of suffixes, and the suffixes into `a`, `b`     R20
       build the derivation with the rule of this step; the cost is arithmetic               R16, R6, R2
     case3 (keep): the test also says `x = y`                                                R21
       Checkpoint: `h : ed (x :: a) (x :: b) = ed a b`
     case4 (sub), case5 (del): the test that succeeded is the claim about the cost
       Checkpoint, case5: `h3 : ed (x :: a) (y :: b) = ed a (y :: b) + 1`
     case6 (ins): no test succeeded. Rewrite all three (h1, h2, h3 are the names you give them):
       Checkpoint: `h1 : ¬(x = y ∧ ed (x :: a) (y :: b) = ed a b)`,
                   `h2 : ¬ed (x :: a) (y :: b) = ed a b + 1`,
                   `h3 : ¬ed (x :: a) (y :: b) = ed a (y :: b) + 1`
       Unfold `cost` in the goal and rewrite with the cost equation from `ih` now, before the split:
         `⊢ ed (x :: a) b + 1 = ed (x :: a) (y :: b)`                                        R6, with `ih`
       Unfold `ed (x :: a) (y :: b)` in the three tests and in the goal, and split on `x = y`:
       two of the three numbers under `min` are ruled out; the third one is this step        R1, R22, R2
-/
-- MILESTONE (optional: change or delete)
theorem trace_spec (T : Array (Array Nat)) (a₀ b₀ : List α)
    (hT : ∀ i j, i ≤ a₀.length → j ≤ b₀.length → T[i]![j]! = ed (a₀.drop i) (b₀.drop j))
    (a b : List α) (i j : Nat) (hi : i ≤ a₀.length) (hj : j ≤ b₀.length)
    (ha : a = a₀.drop i) (hb : b = b₀.drop j) :
    Edits (trace T a b i j) a b ∧ cost (trace T a b i j) = ed a b := by
  fun_induction trace T a b i j with
  | case1 b i j => simpa [ed] using insAll b
  | case2 a i j hne => simpa [ed_nil] using delAll a
  | case3 x a y b i j h ih =>
    obtain ⟨hi', ha'⟩ := drop_cons ha
    obtain ⟨hj', hb'⟩ := drop_cons hb
    obtain ⟨ih1, ih2⟩ := ih hi' hj' ha' hb'
    rw [hT i j hi hj, hT _ _ hi' hj', ← ha, ← hb, ← ha', ← hb'] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨.keep ih1, by rw [cost, ih2, h]⟩
  | case4 x a y b i j h1 h2 ih =>
    obtain ⟨hi', ha'⟩ := drop_cons ha
    obtain ⟨hj', hb'⟩ := drop_cons hb
    obtain ⟨ih1, ih2⟩ := ih hi' hj' ha' hb'
    rw [hT i j hi hj, hT _ _ hi' hj', ← ha, ← hb, ← ha', ← hb'] at h2
    exact ⟨.sub ih1, by simp only [cost]; omega⟩
  | case5 x a y b i j h1 h2 h3 ih =>
    obtain ⟨hi', ha'⟩ := drop_cons ha
    obtain ⟨ih1, ih2⟩ := ih hi' hj ha' hb
    rw [hT i j hi hj, hT _ _ hi' hj, ← ha, ← hb, ← ha'] at h3
    exact ⟨.del ih1, by simp only [cost]; omega⟩
  | case6 x a y b i j h1 h2 h3 ih =>
    obtain ⟨hi', ha'⟩ := drop_cons ha
    obtain ⟨hj', hb'⟩ := drop_cons hb
    obtain ⟨ih1, ih2⟩ := ih hi hj' ha hb'
    rw [hT i j hi hj, hT _ _ hi' hj', ← ha, ← hb, ← ha', ← hb'] at h1 h2
    rw [hT i j hi hj, hT _ _ hi' hj, ← ha, ← hb, ← ha'] at h3
    refine ⟨.ins ih1, ?_⟩
    simp only [cost, ih2]
    rw [ed] at h1 h2 h3 ⊢
    by_cases hxy : x = y
    · simp only [hxy, if_true, true_and] at h1 h2 h3 ⊢
      omega
    · simp only [hxy, if_false] at h1 h2 h3 ⊢
      omega

/- SKELETON · editScript_valid
  1. Milestone 5 for the table of `editScript`, from cell (0, 0). Milestone 4 is its premise hT; `rfl` proves
     ha and hb, `a = List.drop 0 a` and `b = List.drop 0 b`                                  R24
  2. Milestone 4 at cell (0, 0), as a fact `h0`                                              `have`
  3. The first half of the goal is the first half of step 1                                  `refine`
  4. The second half: unfold `editScript`, then rewrite with h0:                             R23, rw
       Checkpoint, before the `rw`:
         `⊢ cost (trace (List.map List.toArray (table b a)).toArray a b 0 0) =
              (List.map List.toArray (table b a)).toArray[0]![0]!`
     `List.drop 0 a` is `a` by computation, so `exact` accepts the second half of step 1
-/
-- BEGIN SPEC
theorem editScript_valid (a b : List α) :
    Edits (editScript a b).2 a b ∧ cost (editScript a b).2 = (editScript a b).1 :=
-- END SPEC
  by
  have h := trace_spec _ a b (cell a b) a b 0 0 (Nat.zero_le _) (Nat.zero_le _) rfl rfl
  have h0 := cell a b 0 0 (Nat.zero_le _) (Nat.zero_le _)
  refine ⟨h.1, ?_⟩
  simp only [editScript]
  rw [h0]
  exact h.2

/- SKELETON · editScript_optimal
  1. Milestone 4 at cell (0, 0) again; unfold `editScript` and rewrite                       R23, rw
       Checkpoint: `⊢ ed (List.drop 0 a) (List.drop 0 b) ≤ cost ops`
  2. Milestone 2                                                                             `exact`
-/
-- BEGIN SPEC
theorem editScript_optimal (a b : List α) (ops : List (Op α)) (h : Edits ops a b) :
    (editScript a b).1 ≤ cost ops :=
-- END SPEC
  by
  have h0 := cell a b 0 0 (Nat.zero_le _) (Nat.zero_le _)
  simp only [editScript]
  rw [h0]
  exact lower a b ops h

end H238

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove the milestones in file order. Neither theorem needs an induction of its own: both read cell (0, 0) with
    `cell`. A given script asks for induction on the derivation (R3), a table of suffixes for `List.drop` (R11),
    the walk for `fun_induction` (R19).
H2. `ed_step`: `cases b with …`, then `rw [ed]; omega` (R1, R2). `lower`: `induction h with …`; in `ins` and `del`
    use `(ed_step …).2` and `(ed_step …).1`. `nextRow_eq`: `induction b`, then `cases b` again, then
    `simp only [row] at ih ⊢` (R7). `cell`: `row_get` and `table_get` with `[ ]?`, both by induction with
    `generalizing` (R8), then `simp [h1, h2]` (R14, R15).
H3. `table_get`, cons: `have h0 := ih 0 (Nat.zero_le _)`, `cases hT : table b a with …`, `simp only [hT] at h0 ih`,
    `obtain rfl : below = row a b := by simpa using h0`, `simp only [table, hT, nextRow_eq]`, `cases i with …`.
    `trace_spec`, each step: `obtain ⟨hi', ha'⟩ := drop_cons ha`, `obtain ⟨ih1, ih2⟩ := ih hi' hj' ha' hb'`,
    `rw [hT i j hi hj, hT _ _ hi' hj', ← ha, ← hb, ← ha', ← hb'] at h`, `exact ⟨.keep ih1, …⟩`. In case6:
    `simp only [cost, ih2]; rw [ed] at h1 h2 h3 ⊢; by_cases hxy : x = y`, then R22 and `omega` in both cases.
    `editScript_valid`: `have h := trace_spec _ a b (cell a b) a b 0 0 (Nat.zero_le _) (Nat.zero_le _) rfl rfl`.
-/
