/- M210 | A write-back cache refines flat memory | 20 min | computer architecture, cache, refinement, abstraction function, invariant, Function.update, funext, by_cases, split, Fin, omega, mathlib [R36]
GOAL
  A cache is a small fast copy of part of memory. Here it has 4 lines, each holding one word. Address `a`
  can only live in line `idx a = a % 4`, and `tag a = a / 4` tells apart the addresses that share a line.
  Writes go to the cache only and mark the line dirty; a dirty line is copied to memory when it is evicted
  (replaced). `view s a` is the value the CPU should see at `a`: the line's data on a hit, else memory.
  Prove that the CPU cannot tell the cache from flat memory: a read returns `view s a` and leaves `view s`
  unchanged, and a write of `v` changes `view s` at `a` only. Both need and keep the invariant `Clean`.
  One read or one write is one atomic step; there is one CPU, and nothing else touches memory.
BANNED: bv_decide

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Logic.Function.Basic

namespace M210

-- BEGIN SPEC
/-- One cache line. `valid`: it holds a copy of a word. `dirty`: the copy was written since it was loaded. -/
structure Line where
  valid : Bool
  dirty : Bool
  tag : Nat
  data : Nat

/-- The system: 4 cache lines `c` and the memory `m` behind them. -/
structure Sys where
  c : Fin 4 → Line
  m : Nat → Nat

/-- The line address `a` maps to, and the tag that names `a` among the addresses of that line. -/
def idx (a : Nat) : Fin 4 := ⟨a % 4, Nat.mod_lt a (by decide)⟩
def tag (a : Nat) : Nat := a / 4

/-- The address of the word that line `i` holds when its tag is `t`. -/
def addr (t : Nat) (i : Fin 4) : Nat := t * 4 + i

/-- `a` is in the cache. -/
abbrev Hit (s : Sys) (a : Nat) : Prop :=
  (s.c (idx a)).valid = true ∧ (s.c (idx a)).tag = tag a

/-- The abstraction function: the flat memory that the cache and `m` together stand for. -/
def view (s : Sys) (a : Nat) : Nat := if Hit s a then (s.c (idx a)).data else s.m a

/-- The invariant: a valid line that is not dirty equals the memory word it copies. -/
def Clean (s : Sys) : Prop :=
  ∀ i, (s.c i).valid = true → (s.c i).dirty = false → (s.c i).data = s.m (addr (s.c i).tag i)

/-- The memory after evicting line `i`: written back only if the line is valid and dirty. -/
def evict (s : Sys) (i : Fin 4) : Nat → Nat :=
  if (s.c i).valid = true ∧ (s.c i).dirty = true then
    Function.update s.m (addr (s.c i).tag i) (s.c i).data
  else s.m

/-- Make `a` a hit: on a miss, evict its line, then load `a` from memory as a clean line. -/
def fill (s : Sys) (a : Nat) : Sys :=
  if Hit s a then s
  else { c := Function.update s.c (idx a) ⟨true, false, tag a, evict s (idx a) a⟩, m := evict s (idx a) }

/-- Read `a`: the value returned and the new state. -/
def read (s : Sys) (a : Nat) : Nat × Sys := (((fill s a).c (idx a)).data, fill s a)

/-- Write `v` to `a`: load the line first (write-allocate), then store `v` in the line and mark it dirty. -/
def write (s : Sys) (a v : Nat) : Sys :=
  { c := Function.update (fill s a).c (idx a) ⟨true, true, tag a, v⟩, m := (fill s a).m }
-- END SPEC

/- SKELETON · eq_addr_iff
  An address is the same thing as a pair (tag, line).
  1. Turn the equation between line numbers into one between naturals:           R1
  2. Unfold `addr`, `tag` and `idx`:                                              R2
     Checkpoint: ⊢ a = t * 4 + ↑i ↔ a / 4 = t ∧ a % 4 = ↑i
  3. Only `+`, `*`, `/` and `%` with numerals are left:                           R3
-/
-- BEGIN SPEC
theorem eq_addr_iff (a t : Nat) (i : Fin 4) : a = addr t i ↔ tag a = t ∧ idx a = i :=
-- END SPEC
  by
    rw [Fin.ext_iff]
    simp only [addr, tag, idx]
    omega

/- Given: four consequences of `eq_addr_iff`, already proved. Use them below. -/
-- BEGIN SPEC
theorem addr_tag_idx (a : Nat) : addr (tag a) (idx a) = a := ((eq_addr_iff _ _ _).mpr ⟨rfl, rfl⟩).symm

theorem idx_addr (t : Nat) (i : Fin 4) : idx (addr t i) = i := ((eq_addr_iff _ _ _).mp rfl).2

theorem eq_of_tag_idx {a b : Nat} (ht : tag a = tag b) (hi : idx a = idx b) : a = b := by
  rw [← addr_tag_idx a, ht, hi, addr_tag_idx]

/-- Evicting line `i` does not change the memory words of the other lines. -/
theorem evict_other (s : Sys) (i : Fin 4) (a : Nat) (hi : idx a ≠ i) : evict s i a = s.m a := by
  have hne : a ≠ addr (s.c i).tag i := fun e => hi (e ▸ idx_addr _ i)
  unfold evict
  split
  · rw [Function.update_of_ne hne]
  · rfl
-- END SPEC

/- SKELETON · evict_same
  1. Unfold `evict` and `view`:                                                   R4
  2. Is `a` a hit? Split into two cases:                                          R5
  3. Case `hit : Hit s a`. Resolve the `if` of `view`; replace the line's tag by
     `tag a`, then its address by `a`:                    R6 → R8 → rw [addr_tag_idx]
     Checkpoint, with d = (s.c (idx a)).data:
       ⊢ (if (s.c (idx a)).valid = true ∧ (s.c (idx a)).dirty = true
          then Function.update s.m a d else s.m) a = d
     Split on the `if` that is left:                                              R7
       written back:  read the word just written                                 R9
       not written:   ⊢ s.m a = d. This is where the invariant is used: rewrite
                      `d` with `h (idx a) _ _`. Its two arguments are "valid"
                      (a part of `hit`) and "dirty = false":                 R8, R13
                      Then replace the tag and the address as before:
                                                               R8 → rw [addr_tag_idx]
  4. Case `hit : ¬Hit s a`. Resolve the `if` of `view`, split on the other one:   R6 → R7
       written back:  the word written is not at `a`, so drop the update:         R10
                      Side goal: ⊢ a ≠ addr (s.c (idx a)).tag (idx a)
                      Suppose they are equal; `eq_addr_iff` then gives the tag
                      of the line, and `a` would be a hit:                  R11 → R12
       not written:   both sides are the same: `rfl`
-/
-- BEGIN SPEC
/-- After line `idx a` is evicted, memory alone has the value the CPU should see at `a`. -/
theorem evict_same (s : Sys) (a : Nat) (h : Clean s) : evict s (idx a) a = view s a :=
-- END SPEC
  by
    unfold evict view
    by_cases hit : Hit s a
    · rw [if_pos hit, hit.2, addr_tag_idx]
      split
      next hd => rw [Function.update_self]
      next hd =>
        -- WHY: the one use of `Clean`: a clean line is dropped, so memory must already have its data.
        rw [h (idx a) hit.1 (by simpa [hit.1] using hd), hit.2, addr_tag_idx]
    · rw [if_neg hit]
      split
      next hd =>
        rw [Function.update_of_ne]
        intro ha
        exact hit ⟨hd.1, ((eq_addr_iff _ _ _).mp ha).1.symm⟩
      next hd => rfl

/- SKELETON · fill_ok
  1. Unfold `fill`, then split on hit or miss:                                    R4, R5
  2. Hit: `fill s a` is `s`. Resolve the `if`; the goal is what you have:         R6
  3. Miss: resolve the `if`, then prove the three parts one by one:               R6
     Below, S' is the new state { c := Function.update s.c (idx a) …, m := evict s (idx a) }.
  4. `Hit S' a`: the new line is valid and has the tag of `a`:                    simp [Hit]
  5. `view S' = view s`: compare at one address `b`:                              R14
     Is `b` in the line that was replaced (`hb : idx b = idx a`)?                 R5
       yes:  first replace `view s b`:                            rw [← evict_same s b h]
             then evaluate the left side:                             simp [view, Hit, hb]
             Checkpoint: ⊢ tag a = tag b → evict s (idx a) a = evict s (idx a) b
             Same tag and same line, so `a = b`:       intro, then rw with eq_of_tag_idx
       no:   evaluate both sides:                                     simp [view, Hit, hb]
             Checkpoint: the two `if`s differ only in evict s (idx a) b against s.m b.
             The eviction did not touch `b`:                         rw with evict_other
  6. `Clean S'`: take one line `i`, valid (`hv`) and not dirty (`hd`):             R15
     Is it the line that was replaced (`hi : i = idx a`)?                         R5
       yes:  put `idx a` for `i`; it was just loaded:         R16, simp [addr_tag_idx]
       no:   simplify `hv`, `hd` and the goal with `hi`:                          R17
             Checkpoint: hv and hd are about s.c i again, and
               ⊢ (s.c i).data = evict s (idx a) (addr (s.c i).tag i)
             That address is in line `i`, not line `idx a`:  rw with evict_other, idx_addr
             The old invariant `h` closes the goal.
-/
-- BEGIN SPEC
theorem fill_ok (s : Sys) (a : Nat) (h : Clean s) :
    Hit (fill s a) a ∧ view (fill s a) = view s ∧ Clean (fill s a) :=
-- END SPEC
  by
    unfold fill
    by_cases hit : Hit s a
    · rw [if_pos hit]
      exact ⟨hit, rfl, h⟩
    · rw [if_neg hit]
      refine ⟨by simp [Hit], ?_, ?_⟩
      · funext b
        by_cases hb : idx b = idx a
        · rw [← evict_same s b h]
          simp [view, Hit, hb]
          intro ht
          rw [eq_of_tag_idx ht hb.symm]
        · simp [view, Hit, hb]
          rw [evict_other s (idx a) b hb]
      · intro i hv hd
        by_cases hi : i = idx a
        · subst hi
          simp [addr_tag_idx]
        · simp [hi] at hv hd ⊢
          rw [evict_other s (idx a) _ (by rw [idx_addr]; exact hi)]
          exact h i hv hd

/- SKELETON · read_ok
  1. Take the three parts of `fill_ok s a h`:                                     R18
  2. The new state of a read is `fill s a`, so two of the three parts of the goal are
     hypotheses already. Give those, and leave the first:          refine ⟨?_, …, …⟩
  3. Replace `view s` by `view (fill s a)`, backwards with the hypothesis:       rw [← …]
  4. Unfold `read` and `view`; `a` is a hit in `fill s a`:                        R4, R6
-/
-- BEGIN SPEC
theorem read_ok (s : Sys) (a : Nat) (h : Clean s) :
    (read s a).1 = view s a ∧ view (read s a).2 = view s ∧ Clean (read s a).2 :=
-- END SPEC
  by
    obtain ⟨hit, hview, hclean⟩ := fill_ok s a h
    refine ⟨?_, hview, hclean⟩
    rw [← hview]
    unfold read view
    rw [if_pos hit]

/- SKELETON · write_ok
  1. Take the three parts of `fill_ok s a h`; call them hit, hview, hclean:       R18
  2. Replace `view s` by `view (fill s a)`: rw [← hview]. Then unfold `write`:     R4
     From here on `fill s a` is just a state that is `Clean` and hits at `a`:
     never unfold `fill`.
  3. The view: compare at one address `b`:                                        R14
     Is `b = a`?                                                                  R5
       yes:  put `b` for `a`; both sides are `v`:                R16, simp [view, Hit]
       no:   drop the update on the right:                                        R10
             Checkpoint: the right side is view (fill s a) b.
             Is `b` in the line that was written (`hi : idx b = idx a`)?          R5
               yes:  the tags must differ, or `b` would be `a`. State it first:
                       ht : ¬tag a = tag b          proof: eq_of_tag_idx
                     So both sides miss at `b`:       simp [view, Hit, hi, hit.2, ht]
               no:   both sides read the same line or the same word:
                                                              simp [view, Hit, hi]
  4. `Clean`: take one line `i`, valid (`hv`) and not dirty (`hd`):                R15
     Is it the line that was written (`hi : i = idx a`)?                          R5
       yes:  that line is dirty, so `hd` is false:                 R16, simp at hd
       no:   simplify `hv`, `hd` and the goal with `hi`:                          R17
             Checkpoint: what is left is `hclean` at line `i`.
-/
-- BEGIN SPEC
theorem write_ok (s : Sys) (a v : Nat) (h : Clean s) :
    view (write s a v) = Function.update (view s) a v ∧ Clean (write s a v) :=
-- END SPEC
  by
    obtain ⟨hit, hview, hclean⟩ := fill_ok s a h
    rw [← hview]
    unfold write
    refine ⟨?_, ?_⟩
    · funext b
      by_cases hb : b = a
      · subst hb
        simp [view, Hit]
      · rw [Function.update_of_ne hb]
        by_cases hi : idx b = idx a
        · have ht : ¬tag a = tag b := fun ht => hb (eq_of_tag_idx ht.symm hi)
          simp [view, Hit, hi, hit.2, ht]
        · simp [view, Hit, hi]
    · intro i hv hd
      by_cases hi : i = idx a
      · subst hi
        simp at hd
      · simp [hi] at hv hd ⊢
        exact hclean i hv hd

end M210

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two words collide in the cache only when they share a line, and then their tags differ. That is
    `eq_addr_iff`, and every "is it the same address?" question below comes down to it. In
    `evict_same`, ask for each case where the current value of `a` is: in the line, or in memory?
H2. evict_same: `by_cases hit : Hit s a` (R5), then R6, then `split` (R7). Three of the four cases need no
    invariant; the case "hit, not dirty" needs `h (idx a)`. fill_ok: on a miss, `funext b` and
    `by_cases hb : idx b = idx a`; the first case is `evict_same`, the second `evict_other`. write_ok:
    use only the three facts from `fill_ok`, and split on `b = a` before `idx b = idx a`.
H3. eq_addr_iff: `rw [Fin.ext_iff]; simp only [addr, tag, idx]; omega`.
    evict_same, hit but not written back: `rw [h (idx a) hit.1 (by simpa [hit.1] using hd), hit.2,
    addr_tag_idx]`; the side goal on a miss: `exact hit ⟨hd.1, ((eq_addr_iff _ _ _).mp ha).1.symm⟩`.
    fill_ok: after the first checkpoint, `intro ht; rw [eq_of_tag_idx ht hb.symm]`; after the last one,
    `rw [evict_other s (idx a) _ (by rw [idx_addr]; exact hi)]`.
    write_ok: `have ht : ¬tag a = tag b := fun ht => hb (eq_of_tag_idx ht.symm hi)`.
-/
