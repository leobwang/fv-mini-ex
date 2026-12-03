/- M257 | Jailed path resolution cannot escape | 15-20 min | inductive, List.foldl, induction generalizing, accumulator invariant, cases, omega, List.reverse, List.IsPrefix, decide, counterexample, sandbox [R50]
GOAL
  openat2 RESOLVE_IN_ROOT without symlinks. A path is a list of `Comp` (`name s`, `.`, `..`; names are
  already-split components), resolved on a reversed stack of names. `jailResolve root p` folds `stepJ`
  from `root.reverse`, and `stepJ` pops on `..` only while the stack is above the root. `normalize p`
  folds `stepN` from `[]` (that is, `/`), and `stepN` pops on `..` whenever it can. Prove `jail_eq`: the
  jailed result is `root ++ normalize p`; `in_jail`: `root <+: jailResolve root p` (`<+:` is "is a
  prefix of"); and `naive_escapes`: normalizing `root ++ p` as one path can leave the root (CWE-22 path
  traversal).

BANNED: grind, try?

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M257

-- BEGIN SPEC
-- one path component: a name, `.` or `..`
inductive Comp where
  | name (s : String)
  | dot
  | dotdot
  deriving DecidableEq

-- one RESOLVE_IN_ROOT step on a reversed stack `st` (innermost name first); `k` is the
-- root's length, and `..` pops only while the stack is longer than the root
def stepJ (k : Nat) (st : List String) : Comp → List String
  | .name s => s :: st
  | .dot => st
  | .dotdot => if st.length > k then st.tail else st

def jailResolve (root : List String) (p : List Comp) : List String :=
  (p.foldl (stepJ root.length) root.reverse).reverse

-- one plain normalization step: `..` pops whenever the stack is nonempty
def stepN (st : List String) : Comp → List String
  | .name s => s :: st
  | .dot => st
  | .dotdot => st.tail

def normalize (p : List Comp) : List String :=
  (p.foldl stepN []).reverse
-- END SPEC

-- step 1 of the skeleton: one step keeps `root.reverse` untouched at the bottom
theorem step_jail (root st : List String) (c : Comp) :
    stepJ root.length (st ++ root.reverse) c = stepN st c ++ root.reverse := by
  cases c with
  | name s => rfl
  | dot => rfl
  | dotdot =>
    cases st with
    | nil => simp [stepJ, stepN]
    | cons s st =>
      simp [stepJ, stepN]
      omega

-- step 2: WHY: generalize the start stack, or the IH is about `root.reverse` only
theorem fold_jail (root st : List String) (p : List Comp) :
    p.foldl (stepJ root.length) (st ++ root.reverse) = p.foldl stepN st ++ root.reverse := by
  induction p generalizing st with
  | nil => rfl
  | cons c p ih =>
    simp only [List.foldl]
    rw [step_jail, ih]

/- SKELETON · jail_eq
  Write two helper lemmas above `jail_eq` first (outside the spec).
  1. One step: on a stack `st ++ root.reverse`, `stepJ root.length` does what `stepN` does
     on `st`, with `root.reverse` still appended below. State it for every `st` and `c`.
       split the component:                                                       R3
       name, dot: both sides compute to the same list:                            rfl
       dotdot: split the stack; compute (lengths included); for a cons stack,
         finish the length arithmetic:                                           R4, R5 → R6
  2. The whole fold: the same statement with `foldl` over a path `p`, for EVERY `st`.
     Starting at `st = []` only (as `jailResolve` does) gives an IH that no longer
     matches after one step.
       induct on `p`, generalizing `st`:                                          R1
       nil: both sides compute to the same list:                                  rfl
       cons: one `foldl` step on both sides, then rw with step 1 and the IH:      R2, rw [step 1, ih]
  3. jail_eq: instantiate step 2 at `st = []` and clean up `[] ++ _`:             R7 → R8
     unfold the two definitions, rewrite with that fact, reverse the append:     R9, rw [h], R10, R11
-/
-- BEGIN SPEC
theorem jail_eq (root : List String) (p : List Comp) : jailResolve root p = root ++ normalize p :=
-- END SPEC
  by
    have h := fold_jail root [] p
    simp only [List.nil_append] at h
    simp only [jailResolve, normalize]
    rw [h, List.reverse_append, List.reverse_reverse]

/- SKELETON · in_jail
  1. Replace `jailResolve root p` by its value from jail_eq:                      rw [jail_eq]
  2. A list is a prefix of itself followed by anything:                           R12
-/
-- BEGIN SPEC
theorem in_jail (root : List String) (p : List Comp) : root <+: jailResolve root p :=
-- END SPEC
  by
    rw [jail_eq]
    exact List.prefix_append root (normalize p)

/- SKELETON · naive_escapes
  1. Give the two witnesses: a one-name root, and a path that climbs out with `..`:   R13
  2. The rest is a closed statement about concrete lists: evaluate it:               R14
-/
-- BEGIN SPEC
theorem naive_escapes :
    ∃ (root : List String) (p : List Comp), ¬ root <+: normalize (root.map .name ++ p) :=
-- END SPEC
  ⟨["jail"], [.dotdot, .name "etc"], by decide⟩

end M257

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `jailResolve` starts its fold at `root.reverse`, but after one step the stack is something else, so an
    induction on `p` with that start fixed gets stuck. Prove a statement about EVERY stack of the form
    `st ++ root.reverse`: `root.reverse` sits untouched at the bottom, and only `st` above it moves.
H2. The one-step lemma is `cases c` (`rfl` for `name` and `dot`), and for `dotdot` `cases st` then
    `simp [stepJ, stepN]` (plus `omega` when `st` is a cons). The fold lemma is
    `induction p generalizing st`, `simp only [List.foldl]`, `rw [step lemma, ih]`. Then `jail_eq` is
    the fold lemma at `st = []`, followed by `List.reverse_append` and `List.reverse_reverse`.
H3. The fold lemma:
      `theorem fold_jail (root st : List String) (p : List Comp) :
          p.foldl (stepJ root.length) (st ++ root.reverse) = p.foldl stepN st ++ root.reverse`
    `in_jail`: `rw [jail_eq]; exact List.prefix_append _ _`.
    `naive_escapes`: `⟨["jail"], [.dotdot, .name "etc"], by decide⟩`.
-/
