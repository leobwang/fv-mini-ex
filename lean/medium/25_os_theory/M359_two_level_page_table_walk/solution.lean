/- M359 | A two-level page table implements its map | 15-20 min | operating systems, virtual memory, page table, Option.bind, match, Function.update, funext, cases with an equation, by_cases, Fin arithmetic, omega, mathlib
GOAL
  Memory is translated in fixed-size blocks: a virtual block is a page, a physical one a frame. A virtual
  address `va` is here just the page's number, 4 bits, `Fin 16`. Its upper two bits `hi va` choose an entry of
  the level-1 table, its lower two bits `lo va` an entry of a level-2 table. A level-1 entry is `some l2` (a
  level-2 table) or `none`; a level-2 entry is `some f` (`va` is mapped to frame number `f`) or `none`.
  `walk t va` is the lookup the hardware does in table `t`. Prove that the tree behaves like one flat function
  from addresses to `Option Nat`: `map t va f` changes the walk at `va` to `some f` and `unmap t va` changes it
  to `none`; at each of the other 15 addresses the walk stays the same.
  Model: `map` and `unmap` are atomic. Left out: the offset inside a page (never translated), freeing an
  empty level-2 table, huge pages, permission bits, the TLB (the hardware's cache of recent walks).

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Logic.Function.Basic

namespace M359

-- BEGIN SPEC
/-- A level-2 table: 4 entries, each a frame number or `none`. -/
abbrev L2 := Fin 4 → Option Nat

/-- A level-1 table: 4 entries, each a level-2 table or `none`. -/
abbrev L1 := Fin 4 → Option L2

/-- The upper two bits of an address: the index into the level-1 table. -/
def hi (va : Fin 16) : Fin 4 := ⟨va.val / 4, by omega⟩

/-- The lower two bits of an address: the index into the level-2 table. -/
def lo (va : Fin 16) : Fin 4 := ⟨va.val % 4, by omega⟩

/-- The hardware lookup: `none` if there is no level-2 table, else that table's entry. -/
def walk (t : L1) (va : Fin 16) : Option Nat :=
  (t (hi va)).bind fun l2 => l2 (lo va)

/-- Map `va` to frame `f`: write into the level-2 table if there is one, else allocate an empty one first. -/
def map (t : L1) (va : Fin 16) (f : Nat) : L1 :=
  match t (hi va) with
  | some l2 => Function.update t (hi va) (some (Function.update l2 (lo va) (some f)))
  | none => Function.update t (hi va) (some (Function.update (fun _ => none) (lo va) (some f)))

/-- Unmap `va`: clear its level-2 entry and keep the level-2 table. Without one there is nothing to do. -/
def unmap (t : L1) (va : Fin 16) : L1 :=
  match t (hi va) with
  | some l2 => Function.update t (hi va) (some (Function.update l2 (lo va) none))
  | none => t
-- END SPEC

/- SKELETON · va_eq_iff   (milestone: an address is determined by its two indices)
  1. Three equations between `Fin`s → three equations between numbers:             R1, R2
     Checkpoint: `↑x = ↑y ↔ ↑x / 4 = ↑y / 4 ∧ ↑x % 4 = ↑y % 4`
  2. Arithmetic:                                                                   R3
-/
-- MILESTONE (optional: change or delete)
theorem va_eq_iff (x y : Fin 16) : x = y ↔ hi x = hi y ∧ lo x = lo y := by
  simp only [Fin.ext_iff, hi, lo]
  omega

/- SKELETON · walk_map
  1. Equal functions → equal at every address `x`:                                 R4
  2. Right side: the update becomes an `if`; restate `x = va` by the milestone:    R5, R6
     Checkpoint: `walk (map t va f) x = if hi x = hi va ∧ lo x = lo va then some f else walk t x`
  3. Unfold `walk` and `map`:                                                      R7
  4. Is there a level-2 table for `va`? Split on `t (hi va)`, keep the equation:   R8
  5. In both cases: does `x` use the same level-1 entry as `va`? Name it `hh`:     R9
     Checkpoint: four goals. Each has `h : t (hi va) = none` or `h : t (hi va) = some …`, and
     `hh : hi x = hi va` or `hh : ¬hi x = hi va`.
  6. Close all four with one `simp`, given `h`, `hh` and R5. It does R10, R11 and R12 by itself.
-/
-- BEGIN SPEC
theorem walk_map (t : L1) (va : Fin 16) (f : Nat) :
    walk (map t va f) = Function.update (walk t) va (some f) :=
-- END SPEC
  by
    funext x
    simp only [Function.update_apply, va_eq_iff]
    unfold walk map
    -- WHY `h :`: the walk of the old table on the right still needs to know what `t (hi va)` is.
    cases h : t (hi va) <;> by_cases hh : hi x = hi va <;>
      simp [hh, h, Function.update_apply]

/- SKELETON · walk_unmap
  The steps of walk_map, with `unmap` for `map`:                                   R4, R5, R6, R7, R8, R9
     Checkpoint: after the unfolding and both splits, four goals as before. If `h : t (hi va) = none`,
     then `unmap` returned `t` itself, and the walk was already `none` at `va`.
  Close all four as in walk_map:                                                   R10, R11, R12
-/
-- BEGIN SPEC
theorem walk_unmap (t : L1) (va : Fin 16) :
    walk (unmap t va) = Function.update (walk t) va none :=
-- END SPEC
  by
    funext x
    simp only [Function.update_apply, va_eq_iff]
    unfold walk unmap
    -- WHY `h :`: the walk of the old table on the right still needs to know what `t (hi va)` is.
    cases h : t (hi va) <;> by_cases hh : hi x = hi va <;>
      simp [hh, h, Function.update_apply]

end M359

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both sides of `walk_map` are functions, so compare them at one address `x` (R4). There are two yes/no
    questions: does `va` have a level-2 table already (R8), and does `x` share it (R9)?
H2. Prove `va_eq_iff` first (R1, R2, R3). It turns the condition `x = va` into the two comparisons that
    `walk` makes. In `walk_map`, `simp` must see the bodies of `walk` and `map` (R7). When you split on
    `t (hi va)` (R8), keep the equation `h`: the right side still reads the old table `t`.
H3. The core of `walk_map`, once both sides are applied to `x` and unfolded: `cases h : t (hi va)`, then
    `by_cases hh : hi x = hi va`. Every goal then closes by `simp [hh, h, Function.update_apply]`.
-/
