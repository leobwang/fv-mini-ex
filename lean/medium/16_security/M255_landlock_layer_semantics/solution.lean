/- M255 | Landlock layers only restrict | 15-20 min | structure, Bool reflection, List.all, List.any, List.Perm, List.IsPrefix, rcases, rintro, sandbox [R52]
GOAL
  Landlock, 4 of the 13 ABI v1 filesystem rights, on resolved paths: a layer allows `(p, a)` iff it does not handle
  `a` or a rule grants `a` on a prefix (`<+:`) of `p`; a stack allows iff all its layers do. Prove: a new layer adds no
  access; layer order is irrelevant; access extends below `p`; a new rule adds exactly its own grant, for every `a`.

BANNED: grind, try?, simp_all, aesop, exact?, Mathlib

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M255

-- BEGIN SPEC
inductive Access where
  | read_file | write_file | read_dir | make_reg
  deriving DecidableEq

-- one component of a resolved path: a plain name, never "", "." or ".."
structure Name where
  str : String
  plain : str ≠ "" ∧ str ≠ "." ∧ str ≠ ".."
  deriving DecidableEq

-- a resolved path (the kernel has already resolved ".", ".." and symlinks), as its components:
-- the names usr, bin, ls in this order are /usr/bin/ls
abbrev Path := List Name

-- a path-beneath rule: `rights` on `beneath` and everything below it
structure Rule where
  beneath : Path
  rights : List Access

-- one landlock_restrict_self call: the rights it handles, and its rules
structure Layer where
  handled : List Access
  rules : List Rule

def Rule.grants (r : Rule) (p : Path) (a : Access) : Bool :=
  r.beneath.isPrefixOf p && r.rights.contains a

def Layer.allows (L : Layer) (p : Path) (a : Access) : Bool :=
  !L.handled.contains a || L.rules.any (fun r => r.grants p a)

def allowed (ls : List Layer) (p : Path) (a : Access) : Bool :=
  ls.all (fun L => L.allows p a)

def Layer.addRule (L : Layer) (r : Rule) : Layer :=
  { L with rules := r :: L.rules }
-- END SPEC

/- SKELETON · restrict_only
  1. Compute `allowed` on the cons inside `h`: unfold it, split the `all` over `L :: ls`,
     and turn the Bool `&&` into `∧` (one `simp only […] at h`):                    R1 → R2
  2. The second half of `h` is the goal: `exact` sees through `allowed`:              R3
-/
-- BEGIN SPEC
theorem restrict_only (L : Layer) (ls : List Layer) (p : Path) (a : Access)
    (h : allowed (L :: ls) p a = true) : allowed ls p a = true :=
-- END SPEC
  by
    simp only [allowed, List.all_cons, Bool.and_eq_true] at h
    exact h.2

/- SKELETON · layer_perm
  1. `allowed ls p a` IS `ls.all (fun L => L.allows p a)`. Use the `List.Perm` lemma for `all`
     with `exact` (R3), not `rw`: `rw` cannot see through `allowed`:                  R4, R3
-/
-- BEGIN SPEC
theorem layer_perm (ls ls' : List Layer) (p : Path) (a : Access) (h : ls.Perm ls') :
    allowed ls p a = allowed ls' p a :=
-- END SPEC
  by
    exact h.all_eq

/- SKELETON · descend
  1. First the fact for one rule, as a `have`:
       `hg : ∀ r : Rule, r.grants p a = true → r.grants (p ++ q) a = true`
     proof: open it; in the hypothesis and the goal unfold `Rule.grants`, `&&` → `∧`,
     `isPrefixOf` → `<+:`; lengthen the prefix; rebuild the `∧`:              R7, R1, R2, R10, R11, R9
  2. In `h` and the goal at once: unfold `allowed` and `Layer.allows`, then
     `all` → `∀`, `||` → `∨`, `any` → `∃`:                                            R1, R5, R6
  3. Open the goal's `∀ x, x ∈ ls → …`:                                               R7
  4. Feed `h` that layer and split it: `a` unhandled, or a rule `r` granting on `p`:   R8
  5. Close each case with the matching side of the goal's `∨`; the rule case uses `hg`: R9
-/
-- BEGIN SPEC
theorem descend (ls : List Layer) (p q : Path) (a : Access) (h : allowed ls p a = true) :
    allowed ls (p ++ q) a = true :=
-- END SPEC
  by
    have hg : ∀ r : Rule, r.grants p a = true → r.grants (p ++ q) a = true := by
      intro r hr
      simp only [Rule.grants, Bool.and_eq_true, List.isPrefixOf_iff_prefix] at hr ⊢
      exact ⟨hr.1.trans (List.prefix_append p q), hr.2⟩
    simp only [allowed, List.all_eq_true, Layer.allows, Bool.or_eq_true, List.any_eq_true] at h ⊢
    intro L hL
    rcases h L hL with hx | ⟨r, hr, hp⟩
    · exact Or.inl hx
    · exact Or.inr ⟨r, hr, hg r hp⟩

/- SKELETON · add_rule
  1. Keep `allowed ls p a` folded. State how `allowed` computes on a cons, as a `have`
       `hc : ∀ (M : Layer) (ms : List Layer), allowed (M :: ms) p a = (M.allows p a && allowed ms p a)`
     proved by `rfl`:                                                                R12
  2. The new rule's Bool test as the Props of the statement, as a `have`:
       `hg : r.grants p a = true ↔ r.beneath <+: p ∧ a ∈ r.rights`       proof: R1, R2, R10, R13
  3. One `simp only` with `hc`, `Layer.allows`, `Layer.addRule`, the `any` over `r :: L.rules`,
     `&&`/`||` → `∧`/`∨`, and `hg`. Both sides are now built from the same pieces
     (`a` unhandled, `r`'s test, the old rules' `any`, `allowed ls p a`):           R12, R14, R2, R6
  4. Split the `↔`:                                                                  R15
  5. Each direction: take the hypothesis apart with ONE pattern (`∨` nests to the right,
     so `A ∨ B ∨ C` has three cases), then rebuild the other side:                    R16, R9
-/
-- BEGIN SPEC
theorem add_rule (L : Layer) (r : Rule) (ls : List Layer) (p : Path) (a : Access) :
    allowed (L.addRule r :: ls) p a = true ↔
      allowed (L :: ls) p a = true ∨ (r.beneath <+: p ∧ a ∈ r.rights ∧ allowed ls p a = true) :=
-- END SPEC
  by
    -- WHY: unfolding `allowed` everywhere would also unfold `ls`'s layers; `hc` keeps them folded
    have hc : ∀ (M : Layer) (ms : List Layer),
        allowed (M :: ms) p a = (M.allows p a && allowed ms p a) := fun _ _ => rfl
    have hg : r.grants p a = true ↔ r.beneath <+: p ∧ a ∈ r.rights := by
      simp only [Rule.grants, Bool.and_eq_true, List.isPrefixOf_iff_prefix, List.contains_iff_mem]
    simp only [hc, Layer.allows, Layer.addRule, List.any_cons, Bool.and_eq_true, Bool.or_eq_true, hg]
    constructor
    · rintro ⟨hx | hr | ho, hs⟩
      · exact Or.inl ⟨Or.inl hx, hs⟩
      · exact Or.inr ⟨hr.1, hr.2, hs⟩
      · exact Or.inl ⟨Or.inr ho, hs⟩
    · rintro (⟨hx | ho, hs⟩ | ⟨hb, hm, hs⟩)
      · exact ⟨Or.inl hx, hs⟩
      · exact ⟨Or.inr (Or.inr ho), hs⟩
      · exact ⟨Or.inr (Or.inl ⟨hb, hm⟩), hs⟩

end M255

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything is a `Bool`. Facts `… = true` about `&&`, `||`, `List.all`, `List.any` become `∧`, `∨`,
    `∀ x, x ∈ l → …`, `∃ x, x ∈ l ∧ …` (R2, R5, R6), and `isPrefixOf`, `contains` become `<+:`, `∈`
    (R10, R13). After that every proof is plain logic.
H2. `restrict_only` and `layer_perm` are one step each once the right names are unfolded (R1 → R2 → R3; R4 with
    R3). `descend`: prove the one-rule fact `hg` first, then turn `h` and the goal together into
    "every layer: `a` unhandled, or some rule grants" and reuse `h`'s case in each layer. `add_rule`: after
    the conversion it is pure logic, `(X ∨ G ∨ O) ∧ S ↔ (X ∨ O) ∧ S ∨ G ∧ S` (Part 4 of the cheatsheet).
H3. `descend`'s conversion is one call, `simp only [allowed, List.all_eq_true, Layer.allows, Bool.or_eq_true,
    List.any_eq_true] at h ⊢`, and `hg` ends with a prefix chain (R11). In `add_rule`, `mp` opens its
    hypothesis with `rintro ⟨hx | hr | ho, hs⟩`; `mpr`'s pattern is the mirror image (an `∨` of two `∧`s).
-/
