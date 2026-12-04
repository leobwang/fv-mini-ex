/- H201 | CuTe rank-n layouts: injectivity and compact bijections | 1-1.5 h | GPU kernels, CuTe layouts, list induction, rcases on lists, recursive Prop definitions, Set.InjOn, Set.BijOn, Nat.add_mul_div_left, Nat.add_mul_mod_self_left, Nat.div_lt_iff_lt_mul, Nat.mod_add_div, mathlib
GOAL
  A CuTe layout is a list of modes `(s, d)` (shape `s`, stride `d`) listed OUTERMOST first, the reverse
  of CuTe's printed order: `(s0, s1, s2):(d0, d1, d2)` (mode 0 innermost) is `[(s2, d2), (s1, d1), (s0, d0)]`.
  A coordinate is a list `c` of naturals, listed the same way. `Valid ms c`: one entry per mode, with
  `c_k < s_k`. `offset ms c = Σ d_k * c_k` is the memory offset. `maxOff ms = Σ d_k * (s_k - 1)` is the
  largest offset. `NonOverlap ms`: every stride is larger than the `maxOff` of the modes inside it.
  `size ms = Π s_k` is the number of coordinates. `Compact ms`: every stride is the `size` of the modes
  inside it (CuTe's compact column-major strides `1, s0, s0*s1, …`).
  Part 1: a non-overlapping layout is injective on valid coordinates (`Set.InjOn`).
  Part 2: a compact layout is a bijection (`Set.BijOn`: maps into, injective, onto) from the valid
  coordinates to `Set.Iio (size ms) = {0, 1, …, size ms - 1}`. (A shape 0 leaves no valid
  coordinate and `size ms = 0`: both sets are empty.)
  Part 3: the 4×4 column-major tile padded to leading dimension 5 is injective, but not onto
  `{0, …, 15}`: offset 4 is a padding word.

GUIDE
  Entries R1–R35: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H201

-- BEGIN SPEC
-- CuTe: a mode is `s:d` (shape `s`, stride `d`). `Layout<Shape<s0, s1, …>, Stride<d0, d1, …>>` is
-- stored OUTERMOST first: `(s0, s1, s2):(d0, d1, d2)` is `[(s2, d2), (s1, d1), (s0, d0)]`.
abbrev Layout := List (ℕ × ℕ)

-- CuTe: `crd2idx(c, shape, stride)` = `c0*d0 + c1*d1 + …`, i.e. `L(c)`. The coordinate is listed
-- outermost first like the modes. Lists of different lengths give 0 (they are never `Valid`).
def offset : Layout → List ℕ → ℕ
  | (_, d) :: ms, c :: cs => offset ms cs + d * c
  | _, _ => 0

-- CuTe: `elem_less(c, shape)`: one coordinate per mode, each below its shape.
def Valid : Layout → List ℕ → Prop
  | [], [] => True
  | (s, _) :: ms, c :: cs => c < s ∧ Valid ms cs
  | _, _ => False

-- CuTe: `cosize(L) - 1` = `L(size(L) - 1)`: the largest offset, at the coordinate `(s0-1, s1-1, …)`.
def maxOff : Layout → ℕ
  | [] => 0
  | (s, d) :: ms => maxOff ms + d * (s - 1)

-- Each stride is above the largest offset of the modes inside it. This is sufficient for
-- injectivity; CuTe's full test first sorts the modes by stride (out of scope here).
def NonOverlap : Layout → Prop
  | [] => True
  | (_, d) :: ms => maxOff ms < d ∧ NonOverlap ms

-- CuTe: `size(L)` = `product(shape(L))`, the number of coordinates.
def size (ms : Layout) : ℕ := (ms.map Prod.fst).prod

-- CuTe: `make_layout(shape, LayoutLeft{})` (`compact_col_major`): each stride is the product of
-- the shapes inside it, `d0 = 1`, `d1 = s0`, `d2 = s0*s1`, ….
def Compact : Layout → Prop
  | [] => True
  | (_, d) :: ms => d = size ms ∧ Compact ms
-- END SPEC

-- MILESTONE (optional: change or delete)
/- SKELETON · offset_le   (milestone 1; used in `offset_injOn` step 5 and `compact_bijOn` step 2)
  1. Induction on the modes, for every coordinate list `c`:                                   R1
       `nil`: `offset [] c ≤ maxOff []` is `0 ≤ 0` (automatic: `simp` with both names)
  2. `cons`: name the head mode `(s, d)`, then split `c` into `[]` and `a :: cs`:            R2, R3
  3. `c = []`: `hc : Valid ((s, d) :: ms) []` is False; this closes the case:                 R4
  4. `c = a :: cs`: unfold `hc` to `a < s ∧ Valid ms cs`, and the goal to
       offset ms cs + d * a ≤ maxOff ms + d * (s - 1)                                         R5, R6
  5. Add two inequalities: the tail is `ih cs hc.2`; the head is `a ≤ s - 1`
     (by omega) multiplied by `d`:                                                           R7, R8
-/
theorem offset_le (ms : Layout) (c : List ℕ) (hc : Valid ms c) : offset ms c ≤ maxOff ms := by
  induction ms generalizing c with
  | nil => simp [offset, maxOff]
  | cons m ms ih =>
    obtain ⟨s, d⟩ := m
    rcases c with _ | ⟨a, cs⟩
    · -- WHY: a coordinate shorter than the layout is not `Valid`: `hc` unfolds to `False`
      simp [Valid] at hc
    · simp only [Valid] at hc
      simp only [offset, maxOff]
      exact Nat.add_le_add (ih cs hc.2) (Nat.mul_le_mul_left d (by omega))

-- MILESTONE (optional: change or delete)
/- SKELETON · cancel   (milestone 2; used in `offset_injOn` step 5)
  This is the topic's "offset + width * block" decode, with width `d`.
  1. `hd : 0 < d` (by omega, from `hr`)
  2. Divide both sides of `h` by `d`, and take both sides mod `d`:
       e1 : (r + d * c) / d = (r' + d * c') / d
       e2 : (r + d * c) % d = (r' + d * c') % d                                              R9
  3. In `e1`: split each quotient. The first `rw` hits the left side (the first match, since
     `_ _` is filled from it); the same lemma again hits the right side. Then send `r / d`
     and `r' / d` to 0:   e1 : 0 + c = 0 + c'                                                R10, R10, R11
  4. In `e2`: drop the `d * _` terms (the first `rw` again hits the left side), then
     `r % d` → `r`:   e2 : r = r'                                                            R12, R12, R13
  5. omega
-/
theorem cancel {r r' d c c' : ℕ} (hr : r < d) (hr' : r' < d) (h : r + d * c = r' + d * c') :
    c = c' ∧ r = r' := by
  have hd : 0 < d := by omega
  have e1 : (r + d * c) / d = (r' + d * c') / d := by rw [h]
  have e2 : (r + d * c) % d = (r' + d * c') % d := by rw [h]
  -- WHY: the first `rw` is filled from the left side; the second copy takes the right side
  rw [Nat.add_mul_div_left _ _ hd, Nat.add_mul_div_left _ _ hd] at e1
  rw [Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] at e1
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at e2
  rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at e2
  omega

/- SKELETON · offset_injOn   (prove milestones 1 and 2 first; step 5 uses both)
  In this theorem and the two spec theorems below, `:=` ends the spec and the hole is the
  `sorry` on the line after `-- END SPEC`: replace it with `by` and indented tactics (the
  milestones already start with `:= by`). Without `by`, Lean reads the first tactic as a term:
  "Unknown identifier `induction`".
  1. Induction on the modes (`h` comes along: `ih : NonOverlap ms → Set.InjOn …`):           R1
  2. `nil`: take `c hc c' hc' _`, split both lists, then `simp_all` with `Valid`
     (automatic: `Valid [] c` forces `c = []`):                                             R15, R3
  3. `cons`: name the head mode `(s, d)`; split `h` into `hd : maxOff ms < d` and
     `hno : NonOverlap ms`; take `c hc c' hc' he`:                                           R2, R14, R15
  4. Split both lists (four cases) and unfold `hc hc'` with `Set.mem_setOf_eq` and `Valid` in
     the same `<;>` chain. The three mismatched cases close; one goal is left:               R3, R16, R4, R5
       ⊢ a :: cs = b :: cs'
     unfold `offset` in `he`:   he : offset ms cs + d * a = offset ms cs' + d * b             R5
  5. Milestone 2 on `he`. Its bounds are milestone 1 then `hd`, for `cs` and for `cs'`.
     `rfl` in the pattern replaces `b` by `a`:   hr : offset ms cs = offset ms cs'            R17, R18
  6. `ih hno hc.2 hc'.2 hr : cs = cs'`; `rw` with it, and the rewrite closes the goal:        R19
-/
-- BEGIN SPEC
theorem offset_injOn (ms : Layout) (h : NonOverlap ms) :
    Set.InjOn (offset ms) {c | Valid ms c} :=
-- END SPEC
  by
    induction ms with
    | nil =>
      intro c hc c' hc' _
      rcases c with _ | ⟨a, cs⟩ <;> rcases c' with _ | ⟨b, cs'⟩ <;> simp_all [Valid]
    | cons m ms ih =>
      obtain ⟨s, d⟩ := m
      obtain ⟨hd, hno⟩ := h
      intro c hc c' hc' he
      -- WHY: three of the four length cases make `hc` or `hc'` False, which closes them
      rcases c with _ | ⟨a, cs⟩ <;> rcases c' with _ | ⟨b, cs'⟩ <;>
        simp only [Set.mem_setOf_eq, Valid] at hc hc'
      simp only [offset] at he
      obtain ⟨rfl, hr⟩ := cancel ((offset_le ms cs hc.2).trans_lt hd)
        ((offset_le ms cs' hc'.2).trans_lt hd) he
      rw [ih hno hc.2 hc'.2 hr]

-- MILESTONE (optional: change or delete)
/- SKELETON · maxOff_compact   (milestone 3; used in milestone 4 and `compact_bijOn` step 2)
  The valid coordinate `c` is there only to make every shape positive (`a < s` gives `0 < s`).
  1. Induction on the modes, for every `c` (generalizing c); `nil` is `0 + 1 = 1`: `rfl`      R1
  2. `cons`: name `(s, d)`; split `h` into `hd : d = size ms` and `hc : Compact ms`:          R2, R14
  3. Split `c`; `c = []` makes `hv` False, which closes that case:                           R3, R4
  4. `c = a :: cs`: split `hv` into `ha : a < s` and `hv : Valid ms cs`; then
     `e : maxOff ms + 1 = size ms` from `ih cs hv hc`                                         R14
  5. Unfold one step of `maxOff` and `size` on the goal with `change`:                        R21
       ⊢ maxOff ms + d * (s - 1) + 1 = s * size ms
  6. Write `s = k + 1` (by omega, from `ha`):                                                 R22
  7. rw [hd, ← e]: `hd` turns `d` into `size ms`, then `← e` turns EVERY `size ms` into
     `maxOff ms + 1`; then `k + 1 - 1` → `k`:                                                R23
       ⊢ maxOff ms + (maxOff ms + 1) * k + 1 = (k + 1) * (maxOff ms + 1)
  8. ring
-/
theorem maxOff_compact (ms : Layout) (c : List ℕ) (hv : Valid ms c) (h : Compact ms) :
    maxOff ms + 1 = size ms := by
  induction ms generalizing c with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨s, d⟩ := m
    obtain ⟨hd, hc⟩ := h
    -- WHY: a valid coordinate has one entry per mode, so `c = []` makes `hv` False
    rcases c with _ | ⟨a, cs⟩
    · simp [Valid] at hv
    obtain ⟨ha, hv⟩ := hv
    have e := ih cs hv hc
    -- WHY: `size` of a cons is `s * size ms` only after unfolding; `change` shows that form
    change maxOff ms + d * (s - 1) + 1 = s * size ms
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    rw [hd, ← e, Nat.add_sub_cancel]
    ring

-- MILESTONE (optional: change or delete)
/- SKELETON · compact_nonOverlap   (milestone 4; uses milestone 3; used in `compact_bijOn` step 3)
  1. Induction on the modes, for every `c`; `nil` is `True`: `trivial`                       R1
  2. `cons`: as steps 2–4 of milestone 3, with `e : maxOff ms + 1 = size ms` from
     milestone 3 on the tail (`maxOff_compact ms cs hv hc`):                                 R2, R14, R3, R4
  3. The goal unfolds to `maxOff ms < d ∧ NonOverlap ms`: build it with
     `⟨by omega, ih cs hv hc⟩`:                                                               R24
-/
theorem compact_nonOverlap (ms : Layout) (c : List ℕ) (hv : Valid ms c) (h : Compact ms) :
    NonOverlap ms := by
  induction ms generalizing c with
  | nil => trivial
  | cons m ms ih =>
    obtain ⟨s, d⟩ := m
    obtain ⟨hd, hc⟩ := h
    rcases c with _ | ⟨a, cs⟩
    · simp [Valid] at hv
    obtain ⟨_, hv⟩ := hv
    have e := maxOff_compact ms cs hv hc
    exact ⟨by omega, ih cs hv hc⟩

-- MILESTONE (optional: change or delete)
/- SKELETON · compact_surj   (milestone 5; used in `compact_bijOn` step 4)
  The preimage of `x`: head coordinate `x / d`, the rest a preimage of `x % d` (by `ih`).
  1. Induction on the modes, for every `x` (generalizing x):                                  R1
  2. `nil`: `hx` unfolds to `x < 1` (change … at hx); take `c = []`, `Valid [] []` is
     `trivial`; the goal `offset [] [] = x` is `0 = x` (change), then omega:                  R21, R24
  3. `cons`: name `(s, d)`; split `h` into `hd : d = size ms` and `hc`:                       R2, R14
  4. `hx` unfolds to `x < s * size ms` (change … at hx); `rw [← hd] at hx` turns every
     `size ms` into `d`:   hx : x < s * d                                                     R21
  5. `hpos : 0 < d` (if `d = 0`, `hx : x < s * 0` is False):                                  R30
  6. `hmod : x % d < size ms` (rw [← hd], then R31); then
     `obtain ⟨cs, hcs, hoff⟩ := ih hc (x % d) hmod`:                                          R31
  7. Give `x / d :: cs`; its `Valid` is `⟨(Nat.div_lt_iff_lt_mul hpos).2 hx, hcs⟩`:            R24, R32
       ⊢ offset ((s, d) :: ms) (x / d :: cs) = x
  8. change it to `offset ms cs + d * (x / d) = x`, rw [hoff], then R33:                      R21, R33
-/
theorem compact_surj (ms : Layout) (h : Compact ms) (x : ℕ) (hx : x < size ms) :
    ∃ c, Valid ms c ∧ offset ms c = x := by
  induction ms generalizing x with
  | nil =>
    change x < 1 at hx
    refine ⟨[], trivial, ?_⟩
    change 0 = x
    omega
  | cons m ms ih =>
    obtain ⟨s, d⟩ := m
    obtain ⟨hd, hc⟩ := h
    change x < s * size ms at hx
    rw [← hd] at hx
    have hpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
    have hmod : x % d < size ms := by
      rw [← hd]
      exact Nat.mod_lt x hpos
    obtain ⟨cs, hcs, hoff⟩ := ih hc (x % d) hmod
    refine ⟨x / d :: cs, ⟨(Nat.div_lt_iff_lt_mul hpos).2 hx, hcs⟩, ?_⟩
    change offset ms cs + d * (x / d) = x
    rw [hoff]
    exact Nat.mod_add_div x d

/- SKELETON · compact_bijOn   (prove milestones 1, 3, 4 and 5 first; Part 1 is used in step 3)
  (Start the proof with `by` after `-- END SPEC`, as in Part 1.)
  1. Split `Set.BijOn` into its three parts:                                                  R25
       ⊢ Set.MapsTo …    ⊢ Set.InjOn …    ⊢ Set.SurjOn …
  2. MapsTo: take `c hc`; milestone 1 gives `offset ms c ≤ maxOff ms` and milestone 3 at this
     `c` gives `maxOff ms + 1 = size ms`; turn `∈ Set.Iio` into `<`, then omega:              R26, R27
  3. InjOn: take `c hc c' hc' he`; milestone 4 at `c` gives `NonOverlap ms`, so Part 1
     applies; give it `hc hc' he`:                                                            R15, R20
  4. SurjOn: take `x hx`; milestone 5 at `x` gives `c, hc, e`; then
       ⊢ x ∈ offset ms '' {c | Valid ms c}     is closed by ⟨c, hc, e⟩                         R28, R29
-/
-- BEGIN SPEC
theorem compact_bijOn (ms : Layout) (h : Compact ms) :
    Set.BijOn (offset ms) {c | Valid ms c} (Set.Iio (size ms)) :=
-- END SPEC
  by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      have h1 := offset_le ms c hc
      have h2 := maxOff_compact ms c hc h
      rw [Set.mem_Iio]
      omega
    · intro c hc c' hc' he
      exact offset_injOn ms (compact_nonOverlap ms c hc h) hc hc' he
    · intro x hx
      obtain ⟨c, hc, e⟩ := compact_surj ms h x hx
      exact ⟨c, hc, e⟩

-- BEGIN SPEC
-- CuTe: `make_layout(make_shape(4, 4), make_stride(1, 5))`, printed `(4,4):(1,5)`: a 4×4
-- column-major tile with leading dimension 5, one padding word per column. Outermost first here.
def padded : Layout := [(4, 5), (4, 1)]
-- END SPEC

/- SKELETON · padded_injOn_not_surjOn
  (Start the proof with `by` after `-- END SPEC`, as in Part 1.)
  1. Split the `∧`, giving Part 1 at `padded` for the left half:     refine ⟨offset_injOn padded ?_, ?_⟩
  2. `NonOverlap padded` (automatic: `simp` with `padded, NonOverlap, maxOff`)
  3. Assume `h : Set.SurjOn …`; the goal is `False`:                                         intro h
  4. Ask `h` for a preimage of 4 (`4 ∈ Set.Iio (size padded)` by decide):                   R34
       c : List ℕ, hc : c ∈ {c | Valid padded c}, e : offset padded c = 4 ⊢ False
  5. Split `c` by length (0, 1, 2, or 3 and more); `simp` with `padded, Valid, offset` at
     `hc e` closes every length but 2:                                                       R35, R4
       hc : a < 4 ∧ b < 4, e : b + 5 * a = 4 ⊢ False
  6. omega
-/
-- BEGIN SPEC
theorem padded_injOn_not_surjOn :
    Set.InjOn (offset padded) {c | Valid padded c} ∧
      ¬Set.SurjOn (offset padded) {c | Valid padded c} (Set.Iio (size padded)) :=
-- END SPEC
  by
    refine ⟨offset_injOn padded ?_, ?_⟩
    · simp [padded, NonOverlap, maxOff]
    · intro h
      obtain ⟨c, hc, e⟩ := h (show 4 ∈ Set.Iio (size padded) by decide)
      -- WHY: only a coordinate of length 2 is `Valid`; the other lengths make `hc` False
      rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨x, cs⟩⟩⟩ <;> simp [padded, Valid, offset] at hc e
      omega

end H201

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every proof is an induction on the mode list `ms`, splitting the coordinate list at the same
    time: a coordinate of the wrong length is never `Valid`, so `simp [Valid] at hc` closes those
    cases. On a cons, `offset` is "remainder + d * head": the remainder `offset ms cs` is below `d`
    (Part 1: milestone 1 and `maxOff ms < d`; Part 2: `maxOff ms + 1 = size ms = d`), so milestone 2
    reads off the head and the remainder. Onto: the head of a preimage of `x` is `x / d`, the rest is
    a preimage of `x % d`. Part 2 has no positivity hypothesis: in its MapsTo and InjOn parts a
    valid coordinate `hc` is in the context, and it makes every shape positive (`a < s`).
H2. Milestone 2: `have e1 : (r + d * c) / d = (r' + d * c') / d := by rw [h]`, then
    `rw [Nat.add_mul_div_left _ _ hd, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] at e1`;
    the same with `%`, `Nat.add_mul_mod_self_left` and `Nat.mod_eq_of_lt`; then omega.
    Part 1, cons case: `obtain ⟨s, d⟩ := m`, `obtain ⟨hd, hno⟩ := h`, `intro c hc c' hc' he`,
    `rcases c with _ | ⟨a, cs⟩ <;> rcases c' with _ | ⟨b, cs'⟩ <;> simp only [Set.mem_setOf_eq, Valid] at hc hc'`.
    Milestones 3 and 4, cons case: `rcases c with _ | ⟨a, cs⟩`, `· simp [Valid] at hv`,
    `obtain ⟨ha, hv⟩ := hv`. Milestone 3: `change maxOff ms + d * (s - 1) + 1 = s * size ms` and
    `obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩`.
H3. Part 1: `simp only [offset] at he`,
    `obtain ⟨rfl, hr⟩ := cancel ((offset_le ms cs hc.2).trans_lt hd) ((offset_le ms cs' hc'.2).trans_lt hd) he`,
    `rw [ih hno hc.2 hc'.2 hr]`. Milestone 3 ends `rw [hd, ← e, Nat.add_sub_cancel]; ring`.
    Milestone 5, cons case: `refine ⟨x / d :: cs, ⟨(Nat.div_lt_iff_lt_mul hpos).2 hx, hcs⟩, ?_⟩`,
    `change offset ms cs + d * (x / d) = x`, `rw [hoff]`, `exact Nat.mod_add_div x d`.
    Part 2: `refine ⟨?_, ?_, ?_⟩`; InjOn: `intro c hc c' hc' he`,
    `exact offset_injOn ms (compact_nonOverlap ms c hc h) hc hc' he`.
    Part 3: `obtain ⟨c, hc, e⟩ := h (show 4 ∈ Set.Iio (size padded) by decide)`,
    `rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨x, cs⟩⟩⟩ <;> simp [padded, Valid, offset] at hc e`, `omega`.
-/
