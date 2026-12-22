/- H121 | The CYK table is correct | 1-2 h | context-free grammar, Chomsky normal form, CYK, dynamic programming, List.any_eq_true, List.mem_range, List.take, List.drop, List.append_inj, induction generalizing, generalize, inductive predicate, omega, mathlib
GOAL
  A context-free grammar in Chomsky normal form (CNF) has two kinds of rules, `A → B C` and `A → a`. Here
  `A B C` are nonterminals (placeholders still to be rewritten, of type `N`) and `a` is a terminal (a letter,
  of type `T`). A word is a list of terminals. `Gen g A w` says that `A` generates the word `w`: either `w` is
  the one letter of a rule `A → a`, or `w` is cut in two, and for a rule `A → B C` the nonterminal `B`
  generates the first part and `C` the second.
  The CYK algorithm (Cocke, Younger, Kasami) decides this with a table. The entry for `len`, `i` and `A`
  tells whether `A` generates the segment of `w` that starts at position `i` (counted from 0) and has `len`
  letters. In Lean the segment is `(w.drop i).take len`: leave out the first `i` letters, keep the next `len`.
  Row 1 reads the rules `A → a`. A longer segment tries every cut and every rule `A → B C`, and looks up
  the two parts in shorter rows. `table g w n len i A` is that entry when rows `1` to `n` are filled.
  Prove that every entry with `1 ≤ len ≤ n` inside the word is right, and that `accepts`, which reads the
  entry for the whole word and the start symbol, says exactly whether the grammar generates `w`.

BANNED: grind, try?

GUIDE
  Entries R1–R33: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Tactic

namespace H121

-- BEGIN SPEC
/-- A grammar in Chomsky normal form: `(A, B, C) ∈ bin` is the rule A → B C, and `(A, a) ∈ term` is A → a. -/
structure CNF (N T : Type) where
  bin : List (N × N × N)
  term : List (N × T)
  start : N

/-- `Gen g A w`: the nonterminal `A` generates the word `w`. -/
inductive Gen {N T : Type} (g : CNF N T) : N → List T → Prop
  | term (A : N) (a : T) (h : (A, a) ∈ g.term) : Gen g A [a]
  | bin (A B C : N) (u v : List T) (h : (A, B, C) ∈ g.bin) (hB : Gen g B u) (hC : Gen g C v) :
      Gen g A (u ++ v)

/-- The CYK table with rows 1 to `n` filled: does `A` generate the `len` letters of `w` from position `i`?
Row `n + 1` uses the rows below it. `w[i]?` is `some` letter, or `none` after the end of `w`. -/
def table {N T : Type} [DecidableEq N] [DecidableEq T] (g : CNF N T) (w : List T) :
    ℕ → ℕ → ℕ → N → Bool
  | 0, _, _, _ => false
  | n + 1, len, i, A =>
    if len ≤ n then table g w n len i A
    else if len = 1 then g.term.any fun (X, a) => X == A && w[i]? == some a
    else (List.range len).any fun k => decide (0 < k) && g.bin.any fun (X, B, C) =>
      X == A && table g w n k i B && table g w n (len - k) (i + k) C

/-- The answer of the algorithm: the entry for the whole word and the start symbol. -/
def accepts {N T : Type} [DecidableEq N] [DecidableEq T] (g : CNF N T) (w : List T) : Bool :=
  table g w w.length w.length 0 g.start
-- END SPEC

/- SKELETON · gen_ne_nil   (milestone 1: used by milestone 4 and by `accepts_correct`)
  1. Induction on the proof `h`, one case per rule kind:                                   R1
  2. Case term: a word written `[a]` is not empty:                                         R2
     Case bin: `u ++ v` is not empty, because one of its parts is not. Which `ih` is enough?  R3
-/
-- MILESTONE (optional: change or delete)
theorem gen_ne_nil {N T : Type} {g : CNF N T} {A : N} {w : List T} (h : Gen g A w) : w ≠ [] := by
  induction h with
  | term A a h => exact List.cons_ne_nil a []
  | bin A B C u v h hB hC ihB ihC => exact List.append_ne_nil_of_left_ne_nil ihB v

/- SKELETON · segment_split   (milestone 2: used by milestone 4 and by `table_correct`)
  Cut a segment after `k` letters. The second part starts `k` letters later and has `len - k` letters.
  1. Write `len` as `k` plus a rest `m`, so that no subtraction stands in the way:         R4
     Checkpoint: `⊢ List.take (k + m) (List.drop i w) =
       List.take k (List.drop i w) ++ List.take (k + m - k) (List.drop (i + k) w)`.
  2. Three rewrites: cut the `take` on the left, join the two `drop`s, cancel `k`:         R5, R6, R7
-/
-- MILESTONE (optional: change or delete)
theorem segment_split {T : Type} (w : List T) (i : ℕ) {k len : ℕ} (hk : k ≤ len) :
    (w.drop i).take len = (w.drop i).take k ++ (w.drop (i + k)).take (len - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [List.take_add, List.drop_drop, Nat.add_sub_cancel_left]

/- SKELETON · segment_one   (milestone 3: used by `table_correct`, row 1)
  1. Turn the segment of length 1 into the optional letter `w[i]?`:                        R8, R9
     Checkpoint: `⊢ w[i]?.toList = [a] ↔ w[i]? = some a`.
  2. Two cases for the value of `w[i]?`; `simp` closes both:                               R10
-/
-- MILESTONE (optional: change or delete)
theorem segment_one {T : Type} (w : List T) (i : ℕ) (a : T) :
    (w.drop i).take 1 = [a] ↔ w[i]? = some a := by
  rw [List.take_one, List.head?_drop]
  cases w[i]? with
  | none => simp
  | some b => simp

/- SKELETON · split_of_gen   (milestone 4: used by `table_correct`, direction ←)
  A segment was cut into two generated words `u ++ v`. Then the cut is a legal `k`, namely `u.length`, and
  both words are the segments that the table looks up.
  1. Two facts, from milestone 1:                                                         R11
       hu : 0 < u.length,   hv : 0 < v.length
  2. Compare the lengths of the two sides of `h`, and evaluate them:                      R12, R13
       hl : u.length + v.length = min len (w.length - i)
  3. Arithmetic with `hv` and `hl`:                                                       R14
       hk : u.length < len
  4. Cut the segment in `h` after `u.length` letters, with milestone 2 `at h`. It asks for
     `u.length ≤ len`, and hk is a `<`:                                                   R15
     Checkpoint: `h : u ++ v =
       List.take u.length (List.drop i w) ++ List.take (len - u.length) (List.drop (i + u.length) w)`.
  5. Two joined lists are equal and their first parts have the same length, so the parts are
     equal. Prove the fact about the lengths first:                                       R13 → R14, R16
       hs : u.length = (List.take u.length (List.drop i w)).length
  6. Put the four facts together:                                                         `exact ⟨…⟩`
-/
-- MILESTONE (optional: change or delete)
theorem split_of_gen {N T : Type} {g : CNF N T} {B C : N} {u v w : List T} {i len : ℕ}
    (hB : Gen g B u) (hC : Gen g C v)
    (h : u ++ v = (w.drop i).take len) :
    0 < u.length ∧ u.length < len ∧ u = (w.drop i).take u.length ∧
      v = (w.drop (i + u.length)).take (len - u.length) := by
  have hu : 0 < u.length := List.length_pos_iff.mpr (gen_ne_nil hB)
  have hv : 0 < v.length := List.length_pos_iff.mpr (gen_ne_nil hC)
  have hl := congrArg List.length h
  rw [List.length_append, List.length_take, List.length_drop] at hl
  have hk : u.length < len := by omega
  rw [segment_split w i hk.le] at h
  have hs : u.length = ((w.drop i).take u.length).length := by
    rw [List.length_take, List.length_drop]
    omega
  obtain ⟨h₁, h₂⟩ := List.append_inj h hs
  exact ⟨hu, hk, h₁, h₂⟩

/- SKELETON · table_correct
  Prove milestones 2, 3 and 4 first (4 needs 1). The statement ends in `:=`: start the proof with `by`.
  1. Induction on the row bound `n`. The entry looks up other lengths, other positions and other
     nonterminals, so `ih` must hold for all of them:                                     R17
     Checkpoint, case succ:
       ih : ∀ (len i : ℕ) (A : N), 1 ≤ len → len ≤ n → i + len ≤ w.length → (…)
     Case zero: no `len` fits:                                                            R14
  2. Case succ. Unfold one row, then follow the two `if`s of `table`. Two `by_cases`:      R18, R19, R20
       len ≤ n                  the entry is in an old row: `ih`                          R29
       len = 1                  steps 3 and 4 (first put 1 for `len`)                     R21
       neither, so 2 ≤ len      steps 5 and 6
     In both new cases split the `↔` and `intro h`.
  3. Row 1, →. Some rule passed the test. Take it, and turn the `Bool` test into facts:   R22, R24, R26
       hr : (X, a) ∈ g.term,   ha : w[i]? = some a       (`X` now stands for `A`)
     Which milestone turns the segment in the goal into `[a]`? Then the goal is a constructor of `Gen`.
     Checkpoint: `⊢ Gen g X [a]`.
  4. Row 1, ←. How was the segment generated? Name it first, then two cases for `h`:       R27
       term   `hs : List.take 1 (List.drop i w) = [a]`. Milestone 3 reads `w[i]?` from it.
              Give the rule; the test holds:                                              R23, R30
       bin    `hs : List.take 1 (List.drop i w) = u ++ v`. Milestone 4 wants this equation
              the other way round:                                                        R28
              What does it say about the cut? Impossible here:                            R14
  5. Longer rows, →. Some cut passed the test, and at that cut some rule did. Unpack twice:
       hk : k < len                                                                       R22, R25
       h0 : 0 < k                                                                         R24
     Checkpoint, before you take h0 out (`x` is a rule; `x.1`, `x.2.1`, `x.2.2` are its parts):
       h : 0 < k ∧ (g.bin.any fun x =>
             x.1 == A && table g w n k i x.2.1 && table g w n (len - k) (i + k) x.2.2) = true
     It is still the test of `table`; only the `match` is gone. The second half is the inner search:
       hr : (X, B, C) ∈ g.bin,  hB : table g w n k i B = true,
       hC : table g w n (len - k) (i + k) C = true                                        R22, R24, R26
     Cut the segment in the goal at `k` with milestone 2, which asks for `k ≤ len`:       R15
     Now it is a `u ++ v`, so the goal is a constructor of `Gen`; `ih` gives its two parts
     from hB and hC:                                                                      R29
     Checkpoint: `⊢ Gen g X (List.take k (List.drop i w) ++ List.take (len - k) (List.drop (i + k) w))`.
  6. Longer rows, ←. As in step 4, name the segment, then two cases for `h`:               R27
       term   the segment has one letter, but `len` is at least 2; compare lengths:       R12, R13, R14
       bin    turn hs round, then milestone 4 gives h0, hk, hu, hv:                       R28
              Rewrite hB with hu and hC with hv, so that they are about segments; then
              `ih`, now from right to left, gives two entries:                            R29
                hB' : table g w n u.length i B = true
                hC' : table g w n (len - u.length) (i + u.length) C = true
              Pass the search: which cut, and why is it in the range?                      R23, R25
              Turn the `Bool` test into an `∧`:                                            R24
              Checkpoint: `⊢ 0 < u.length ∧ (g.bin.any fun x => x.1 == A && … && …) = true`.
              The first half is h0. The second half is the inner search: which rule? hB' and
              hC' finish the test:                                                         R23, R30
-/
-- BEGIN SPEC
theorem table_correct {N T : Type} [DecidableEq N] [DecidableEq T] (g : CNF N T) (w : List T)
    (n len i : ℕ) (A : N) (h1 : 1 ≤ len) (hn : len ≤ n) (hi : i + len ≤ w.length) :
    table g w n len i A = true ↔ Gen g A ((w.drop i).take len) :=
-- END SPEC
  by
    -- WHY: `generalizing`, because row `n + 1` looks up other lengths, positions and nonterminals.
    induction n generalizing len i A with
    | zero => omega
    | succ n ih =>
      rw [table]
      by_cases hle : len ≤ n
      · rw [if_pos hle]
        exact ih len i A h1 hle hi
      rw [if_neg hle]
      by_cases hone : len = 1
      · rw [if_pos hone]
        subst hone
        constructor
        · intro h
          obtain ⟨⟨X, a⟩, hr, h⟩ := List.any_eq_true.mp h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, ha⟩ := h
          rw [(segment_one w i a).mpr ha]
          exact Gen.term X a hr
        · intro h
          -- WHY: `cases h` works only when the word in `h` is a variable.
          generalize hs : (w.drop i).take 1 = s at h
          cases h with
          | term _ a hr =>
            refine List.any_eq_true.mpr ⟨(A, a), hr, ?_⟩
            simp [(segment_one w i a).mp hs]
          | bin _ B C u v hr hB hC =>
            obtain ⟨h0, hk, hu, hv⟩ := split_of_gen hB hC hs.symm
            omega
      · rw [if_neg hone]
        constructor
        · intro h
          obtain ⟨k, hk, h⟩ := List.any_eq_true.mp h
          rw [List.mem_range] at hk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨h0, h⟩ := h
          obtain ⟨⟨X, B, C⟩, hr, h⟩ := List.any_eq_true.mp h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨rfl, hB⟩, hC⟩ := h
          rw [segment_split w i hk.le]
          exact Gen.bin X B C _ _ hr
            ((ih _ _ B (by omega) (by omega) (by omega)).mp hB)
            ((ih _ _ C (by omega) (by omega) (by omega)).mp hC)
        · intro h
          generalize hs : (w.drop i).take len = s at h
          cases h with
          | term _ a hr =>
            have hl := congrArg List.length hs
            rw [List.length_take, List.length_drop, List.length_singleton] at hl
            omega
          | bin _ B C u v hr hB hC =>
            obtain ⟨h0, hk, hu, hv⟩ := split_of_gen hB hC hs.symm
            rw [hu] at hB
            rw [hv] at hC
            have hB' := (ih _ _ B (by omega) (by omega) (by omega)).mpr hB
            have hC' := (ih _ _ C (by omega) (by omega) (by omega)).mpr hC
            refine List.any_eq_true.mpr ⟨u.length, List.mem_range.mpr hk, ?_⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨h0, List.any_eq_true.mpr ⟨(A, B, C), hr, ?_⟩⟩
            simp [hB', hC']

/- SKELETON · accepts_correct
  The first theorem at the whole word. It asks for `1 ≤ len`, so the empty word is a case of its own.
  1. Unfold `accepts`, then two cases for `w`:                                            R18, R10
  2. The empty word: both sides of the `↔` are false. Split it, and `intro h` in both parts:
       →   `h : table g [] [].length [].length 0 g.start = true`. The left side computes to `false`:  R31
       ←   `h : Gen g g.start []`, against milestone 1:                                   R32
  3. A word `a :: w`: add the first theorem as a fact `h`. Which `n`, `len`, `i` and `A` does `accepts`
     use? `simp` proves `1 ≤ (a :: w).length`, `omega` the other two premises.
     Then simplify the segment in `h`:                                                    R33 `at h`
     Checkpoint (before R33): the right side of `h` is
       `Gen g g.start (List.take (a :: w).length (List.drop 0 (a :: w)))`.
-/
-- BEGIN SPEC
theorem accepts_correct {N T : Type} [DecidableEq N] [DecidableEq T] (g : CNF N T) (w : List T) :
    accepts g w = true ↔ Gen g g.start w :=
-- END SPEC
  by
    rw [accepts]
    cases w with
    | nil =>
      constructor
      · intro h
        cases h
      · intro h
        exact absurd rfl (gen_ne_nil h)
    | cons a w =>
      have h := table_correct g (a :: w) (a :: w).length (a :: w).length 0 g.start
        (by simp) (by omega) (by omega)
      rw [List.drop_zero, List.take_length] at h
      exact h

end H121

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The proof has the shape of the program. `table` recurses on `n`, so induct on `n`; it has two `if`s, so
    make two case splits; it searches with `any`, and `any … = true` means that a witness exists. From left
    to right you receive the witness (a rule, or a cut and a rule) and build a proof of `Gen`. From right to
    left you take a proof of `Gen` apart and hand over the witness. The word arithmetic is in the milestones.
H2. `gen_ne_nil`: `ihB` alone is enough (R3). `split_of_gen`: the cut is `k := u.length`; R12 and R13 at
    `h` give hl, `rw [segment_split w i hk.le] at h` (R15) cuts the segment, and `List.append_inj h hs`
    (R16) gives the last two parts.
    `table_correct`: `induction n generalizing len i A with` (R17), `rw [table]` (R18), then
    `by_cases hle : len ≤ n` and `by_cases hone : len = 1` (R19) with `if_pos`/`if_neg` (R20). Direction →:
    `List.any_eq_true.mp` (R22). Direction ←: `generalize hs : (w.drop i).take len = s at h`, `cases h with`
    (R27), and `List.any_eq_true.mpr` (R23).
    In the case `bin`, `split_of_gen hB hC hs.symm` (R28) gives the cut. In row 1 it says `0 < u.length` and
    `u.length < 1`.
    `accepts_correct`: the first theorem at `n := len := (a :: w).length`, `i := 0`, `A := g.start`.
H3. Longer rows, →, after `obtain ⟨k, hk, h⟩ := List.any_eq_true.mp h`:
      `rw [List.mem_range] at hk`, `simp only [Bool.and_eq_true, decide_eq_true_eq] at h`,
      `obtain ⟨h0, h⟩ := h`, `obtain ⟨⟨X, B, C⟩, hr, h⟩ := List.any_eq_true.mp h`,
      `simp only [Bool.and_eq_true, beq_iff_eq] at h`, `obtain ⟨⟨rfl, hB⟩, hC⟩ := h`,
      `rw [segment_split w i hk.le]`, and `exact Gen.bin X B C _ _ hr (…) (…)`, where the first part is
      `(ih _ _ B (by omega) (by omega) (by omega)).mp hB`.
    Longer rows, ←, case `bin`, after `rw [hu] at hB` and `rw [hv] at hC`:
      `have hB' := (ih _ _ B (by omega) (by omega) (by omega)).mpr hB`, the same for `hC'`,
      `refine List.any_eq_true.mpr ⟨u.length, List.mem_range.mpr hk, ?_⟩`,
      `simp only [Bool.and_eq_true, decide_eq_true_eq]`,
      `refine ⟨h0, List.any_eq_true.mpr ⟨(A, B, C), hr, ?_⟩⟩`, `simp [hB', hC']`.
-/
