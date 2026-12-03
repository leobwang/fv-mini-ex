/- M262 | Merkle proof binding | 15-20 min | List, Prod, Bool, generalize, induction generalizing, obtain rfl, by_cases, explicit witnesses, Merkle tree, hash collision, crypto
GOAL
  `H : α → α → α` hashes two child digests into their parent and `Lf : β → α` hashes a leaf (both
  uninterpreted). A Merkle proof `p` lists, from the leaf up, steps `(isRight, sib)`: `isRight` says the
  current node is the right child, `sib` is the sibling's digest. `root H a p` climbs from digest `a` to
  the root. `Collision H`: two different input pairs with the same `H` output. Prove `merkle_binding`:
  two proofs `p`, `q` for different leaves `x ≠ y` at the same position (same `isRight` bits; the
  siblings may differ) that reach the same root yield an explicit collision of `H` or of `Lf`.
BANNED: grind, try?

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M262

-- BEGIN SPEC
def root {α : Type} (H : α → α → α) : α → List (Bool × α) → α
  | a, [] => a
  | a, (isRight, sib) :: path => root H (if isRight then H sib a else H a sib) path

def Collision {α : Type} (H : α → α → α) : Prop :=
  ∃ x₁ y₁ x₂ y₂, (x₁, y₁) ≠ (x₂, y₂) ∧ H x₁ y₁ = H x₂ y₂
-- END SPEC

/- SKELETON · merkle_binding
  1. Do the leaf hashes collide? Split on `Lf x = Lf y`, name it `hl`:                           R1
     yes: take the right disjunct; `x`, `y`, `hxy`, `hl` are the witnesses:                    R2, R3
     no:  take the left disjunct; the rest is about `H` only:                                  R2
  2. The induction must move BOTH digests up a level, but `Lf x`, `Lf y` are not variables.
     Replace them by fresh `a`, `b` in `hl` and `hroot` (one call each):                       R4
  3. Induct on `p`, generalizing `q` (its tail is needed in the IH) and `a`, `b`:                R5
  4. In each case split `q` too:                                                                 R7
     both `[]`: `hroot : root H a [] = root H b []` IS `a = b` by computation, so it
                contradicts `hl` as it stands:                                                   R10
     one `[]`, one `_ :: _`: `hpos` says the two lists of bits are equal; it simplifies
                to `False`, which closes the goal:                                               R8
  5. Both `_ :: _`: split each step into `(r, s)` and `(r', s')`:                                R6
     Simplify `hpos` into `r = r' ∧ …` and substitute `r'` away, keeping the tails' `hpos`:     R8 → R9
     Split `r` into `false` / `true`:                                                            R7
     `hroot` already IS `root H (parent of a) p = root H (parent of b) q` by computation
     (`false`: the parents are `H a s` and `H b s'`; `true`: the sibling comes FIRST).
     Do the two PARENTS collide? `by_cases h` on the parent equation:                          R1
       yes: the children pairs are the witnesses, in the order of `h`. The pairs differ
            because `a ≠ b`, whatever the siblings are:                                         R11, R12
       no:  the parents are new, different digests: feed the IH the tail `hpos`, `h`, `hroot`: R13
-/
-- BEGIN SPEC
theorem merkle_binding {α β : Type} (H : α → α → α) (Lf : β → α) (x y : β)
    (p q : List (Bool × α)) (hpos : p.map Prod.fst = q.map Prod.fst) (hxy : x ≠ y)
    (hroot : root H (Lf x) p = root H (Lf y) q) :
    Collision H ∨ ∃ u v, u ≠ v ∧ Lf u = Lf v :=
-- END SPEC
  by
    by_cases hl : Lf x = Lf y
    · right
      exact ⟨x, y, hxy, hl⟩
    · left
      -- WHY: `induction … generalizing` needs variables; `Lf x` is not one.
      generalize Lf x = a at hl hroot
      generalize Lf y = b at hl hroot
      induction p generalizing q a b with
      | nil =>
        cases q with
        | nil => exact absurd hroot hl
        | cons st' q => simp at hpos
      | cons st p ih =>
        cases q with
        | nil => simp at hpos
        | cons st' q =>
          obtain ⟨r, s⟩ := st
          obtain ⟨r', s'⟩ := st'
          simp at hpos
          obtain ⟨rfl, hpos⟩ := hpos
          cases r with
          | false =>
            by_cases h : H a s = H b s'
            · refine ⟨a, s, b, s', ?_, h⟩
              simp [hl]
            · exact ih _ hpos _ _ h hroot
          | true =>
            by_cases h : H s a = H s' b
            · refine ⟨s, a, s', b, ?_, h⟩
              simp [hl]
            · exact ih _ hpos _ _ h hroot

end M262

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two collisions are possible, so split first on whether the leaf hashes collide. Without a leaf
    collision, look at the two paths one level at a time: either the two parents are equal (and then the
    two different child pairs collide) or they differ (and the rest of the paths is the same problem, one
    level up, with new digests). That is an induction where both digests and the second path change
    (R1, R2, R5).
H2. `by_cases hl : Lf x = Lf y` (R1). In the `no` branch: `left`, then `generalize Lf x = a at hl hroot`
    and the same for `Lf y` (R4), then `induction p generalizing q a b with` (R5) and `cases q with` (R7)
    in both cases. Mismatched lengths: `simp at hpos` (R8). In `cons st p ih`, `cons st' q`:
    `obtain ⟨r, s⟩ := st` and the same for `st'` (R6), `simp at hpos` (R8), `obtain ⟨rfl, hpos⟩ := hpos`
    (R9), `cases r` (R7).
H3. The `false` case: `hroot` means `root H (H a s) p = root H (H b s') q`. Split with
    `by_cases h : H a s = H b s'`. Yes: `refine ⟨a, s, b, s', ?_, h⟩` (R11), and the pair `≠` follows
    from `simp [hl]` (R12). No: the IH at the parents, `ih _ hpos _ _ h hroot` (R13). The `true` case is
    the same with `H s a = H s' b` and witnesses `s, a, s', b`.
-/
