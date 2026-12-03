/- H152 | Symlink jail resolution | 1-1.5 h | inductive, well-founded recursion, termination_by, fun_induction, induction, List.IsSuffix, List.IsPrefix, Option, cases, split, omega, sandbox [R51]
GOAL
  `resolve` (below) is openat2 RESOLVE_IN_ROOT with a symlink table `links`. Prove `in_root`: every
  result starts with `root` (`root <+: r`); `no_links_agrees`: with no links it is M257's `jailResolve`;
  `cycle_eloop`: two links `a → b → a` fail (ELOOP) at every `fuel`.

BANNED: grind, try?

GUIDE
  Entries R1–R22: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace H152

-- BEGIN SPEC
-- one path component: `name s`, `.` or `..`. A `name` is one already-parsed component: it is never
-- "", "." or ".." and contains no '/' (`.` and `..` arrive as `.dot` and `.dotdot`)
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

-- the symlink table, keyed by full path: `some (abs, target)` for a link, `none` otherwise
abbrev Links := List String → Option (Bool × List Comp)

-- where a link's target starts: at the root if it is absolute, else in the link's directory
def restart (root st : List String) (abs : Bool) : List String :=
  if abs then root.reverse else st

-- RESOLVE_IN_ROOT with symlinks, on a reversed stack that starts at `root.reverse`. At a link the
-- target goes in front of the rest of the path; each hop costs 1 `fuel`, and a link met at fuel 0
-- gives `none` (ELOOP; Linux allows 40 hops). Between hops `comps` shrinks, so it terminates.
def resolve (links : Links) (root : List String) :
    Nat → List String → List Comp → Option (List String)
  | _, st, [] => some st.reverse
  | fuel, st, .dot :: cs => resolve links root fuel st cs
  | fuel, st, .dotdot :: cs => resolve links root fuel (stepJ root.length st .dotdot) cs
  | fuel, st, .name s :: cs =>
    match links (s :: st).reverse with
    | none => resolve links root fuel (s :: st) cs
    | some (abs, tgt) =>
      match fuel with
      | 0 => none
      | fuel + 1 => resolve links root fuel (restart root st abs) (tgt ++ cs)
termination_by fuel _ comps => (fuel, comps.length)
-- END SPEC

/- SKELETON · step_inv   (MILESTONE: one step keeps the root at the bottom; used in in_root_gen)
  `l₁ <:+ l₂` is "`l₂` ends with `l₁`". On a reversed stack, the root at the bottom is the suffix
  `root.reverse`.
  1. Split the component:                                                         R8
  2. name: `st` ends with the root, and `s :: st` ends with `st`; chain the two:   R2
  3. dot: the stack is unchanged:                                                 exact h
  4. dotdot: unfold `stepJ`, then split its `if`, naming the condition:           R9, R10
     else: the stack is unchanged:                                                exact h
     then (it pops): split the stack. `[].tail` computes to `[]`:                 R8, exact h
       for `x :: t`, turn `h` into "equal, or `t` ends with the root":            R3 → R4
         equal: then the root is exactly as long as the stack, but the `if`
                said the stack is longer. Lengths of both sides, compute, finish: R11 → R12 → R13
         `t` ends with the root: `(x :: t).tail` computes to `t`:                 exact h
-/
-- MILESTONE (optional: change or delete)
theorem step_inv (root st : List String) (c : Comp) (h : root.reverse <:+ st) :
    root.reverse <:+ stepJ root.length st c := by
  cases c with
  | name s => exact h.trans (List.suffix_cons s st)
  | dot => exact h
  | dotdot =>
    simp only [stepJ]
    split
    next hlen =>
      cases st with
      | nil => exact h
      | cons x t =>
        rw [List.suffix_cons_iff] at h
        rcases h with h | h
        · -- WHY: the root cannot be the whole stack, since the stack is longer than the root
          have := congrArg List.length h
          simp at this hlen
          omega
        · exact h
    next => exact h

/- SKELETON · restart_inv   (MILESTONE: a link hop keeps the invariant; used in in_root_gen)
  1. Split the flag `abs`:                                                        R8
  2. false: `restart` computes to `st`:                                           R20
     true: it computes to `root.reverse`:                                         R1
-/
-- MILESTONE (optional: change or delete)
theorem restart_inv (root st : List String) (abs : Bool) (h : root.reverse <:+ st) :
    root.reverse <:+ restart root st abs := by
  cases abs with
  | false => exact h
  | true => exact List.suffix_refl root.reverse

/- SKELETON · in_root_gen   (MILESTONE: in_root for EVERY stack that ends with the root)
  Starting at `root.reverse` only (as in_root does) gives an IH that no longer applies after one
  step: state it for any `st` with the invariant `hst`.
  Prove step_inv and restart_inv first.
  1. Induct along `resolve` itself, one goal per branch of its definition. In each goal `h`
     already shows that branch's recursive call (or result), and each IH asks for the invariant
     and for `h` at the recursive call's stack:                                   R17
  2. end of path: `h` fixes `r`. Turn the prefix goal into a suffix goal and
     cancel the double reverse:                                                   R14, R5 → R6
  3. dot: the IH with the same invariant:                                         exact ih …
     dotdot, name without a link: the IH, with the invariant from step_inv:       exact ih …
  4. link at fuel 0: `h` says `none = some r`:                                    R14
  5. link hop: the IH, with the invariant from restart_inv:                       exact ih …
-/
-- MILESTONE (optional: change or delete)
theorem in_root_gen (links : Links) (root : List String) (fuel : Nat) (st : List String)
    (comps : List Comp) (r : List String) (hst : root.reverse <:+ st)
    (h : resolve links root fuel st comps = some r) : root <+: r := by
  fun_induction resolve links root fuel st comps with
  | case1 fuel st =>
    cases h
    rw [← List.reverse_suffix, List.reverse_reverse]
    exact hst
  | case2 fuel st cs ih => exact ih hst h
  | case3 fuel st cs ih => exact ih (step_inv root st .dotdot hst) h
  | case4 fuel st s cs hl ih => exact ih (step_inv root st (.name s) hst) h
  | case5 => cases h
  | case6 st s cs abs tgt hl fuel ih => exact ih (restart_inv root st abs hst) h

/- SKELETON · in_root
  1. in_root_gen at `st := root.reverse`; the invariant is a list ending with itself:   R1
-/
-- BEGIN SPEC
theorem in_root (links : Links) (root : List String) (fuel : Nat) (comps : List Comp)
    (r : List String) (h : resolve links root fuel root.reverse comps = some r) : root <+: r :=
-- END SPEC
  in_root_gen links root fuel root.reverse comps r (List.suffix_refl _) h

/- SKELETON · no_links_gen   (MILESTONE: with no links, `resolve` is the fold, from EVERY stack)
  1. Induct on the path, generalizing `st`:                                       R15
  2. nil: unfold one step of `resolve` and of `List.foldl`; both sides agree:     R18
  3. cons: split the component:                                                   R8
     in each case unfold one step of `resolve` (with the empty table, its `match`
     computes to the `none` branch), then the IH at the new stack. The fold's
     step on the right computes by itself:                                        R18, exact ih …
-/
-- MILESTONE (optional: change or delete)
theorem no_links_gen (root : List String) (fuel : Nat) (st : List String) (p : List Comp) :
    resolve (fun _ => none) root fuel st p = some (p.foldl (stepJ root.length) st).reverse := by
  -- WHY: generalize the stack, or the IH is about `st` only and the first step changes it
  induction p generalizing st with
  | nil => simp only [resolve, List.foldl]
  | cons c cs ih =>
    cases c with
    | name s =>
      simp only [resolve]
      exact ih (s :: st)
    | dot =>
      simp only [resolve]
      exact ih st
    | dotdot =>
      simp only [resolve]
      exact ih (stepJ root.length st .dotdot)

/- SKELETON · no_links_agrees
  1. no_links_gen at `st := root.reverse`; it is the goal once `jailResolve` is unfolded,
     which `exact` does by itself:                                                R20
-/
-- BEGIN SPEC
theorem no_links_agrees (root : List String) (fuel : Nat) (p : List Comp) :
    resolve (fun _ => none) root fuel root.reverse p = some (jailResolve root p) :=
-- END SPEC
  no_links_gen root fuel root.reverse p

/- SKELETON · cycle_both   (MILESTONE: both names fail together; cycle_eloop is its first half)
  `resolve` is defined by well-founded recursion, so its calls do not compute by themselves:
  unfold them with its equations. One hop from `a` lands on `b` at one less fuel, so an IH about
  `a` alone does not apply: prove both names at once.
  1. Induct on `fuel`; the IH is both halves at one less fuel:                    R16
  2. In each goal split the `∧`:                                                  R21
  3. In each half unfold the one `resolve` call. The table lookup's `match` shows:   R19
  4. Bring the looked-up path to the form of `ha` (or `hb`), `root ++ [_]`, then
     rewrite with it:                                                             R7 → R6, rw [ha]
  5. zero: the `match`es now compute to `none = none`, and `rw` closes it itself.
     succ: they compute to the call at fuel `n` on the OTHER name, which is the
     other half of the IH (note which half is which):                             R22, R20
-/
-- MILESTONE (optional: change or delete)
theorem cycle_both (links : Links) (root : List String) (fuel : Nat) (a b : String)
    (ha : links (root ++ [a]) = some (false, [.name b]))
    (hb : links (root ++ [b]) = some (false, [.name a])) :
    resolve links root fuel root.reverse [.name a] = none ∧
      resolve links root fuel root.reverse [.name b] = none := by
  -- WHY: one hop from `a` lands on `b`, so an IH about `a` alone does not apply
  induction fuel with
  | zero =>
    constructor
    · rw [resolve, List.reverse_cons, List.reverse_reverse, ha]
    · rw [resolve, List.reverse_cons, List.reverse_reverse, hb]
  | succ n ih =>
    constructor
    · rw [resolve, List.reverse_cons, List.reverse_reverse, ha]
      exact ih.2
    · rw [resolve, List.reverse_cons, List.reverse_reverse, hb]
      exact ih.1

/- SKELETON · cycle_eloop
  1. The first half of cycle_both:                                                R22
-/
-- BEGIN SPEC
-- two relative links in the root that point at each other (`a = b` is a link to itself)
theorem cycle_eloop (links : Links) (root : List String) (fuel : Nat) (a b : String)
    (ha : links (root ++ [a]) = some (false, [.name b]))
    (hb : links (root ++ [b]) = some (false, [.name a])) :
    resolve links root fuel root.reverse [.name a] = none :=
-- END SPEC
  (cycle_both links root fuel a b ha hb).1

end H152

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `in_root` is about the start stack `root.reverse`, but after one step the stack is something
    else, and after an absolute link it is `root.reverse` again. Find what every stack the resolver
    reaches has in common (`root.reverse` at its bottom: `root.reverse <:+ st`), prove each kind of
    step keeps it (step_inv, restart_inv), and carry it through the recursion of `resolve`.
H2. in_root_gen: `fun_induction resolve links root fuel st comps` gives six goals (end of path, dot,
    dotdot, name without a link, link at fuel 0, link hop). no_links_gen: `induction p generalizing st`
    and `cases c`, then `simp only [resolve]` (plus `List.foldl` for nil). cycle_eloop: a hop from `a`
    lands on `b`, so `induction fuel` on the `a` statement alone gets stuck. Prove the `∧` of both
    (cycle_both) by `induction fuel` and `constructor`, then `rw [resolve]` and the lookup key
    `(a :: root.reverse).reverse`.
H3. step_inv, dotdot after `split` and `cases st`: `rw [List.suffix_cons_iff] at h; rcases h with h | h`;
    the equal case is `have := congrArg List.length h; simp at this hlen; omega`.
    in_root_gen, end of path: `cases h; rw [← List.reverse_suffix, List.reverse_reverse]; exact hst`;
    the dotdot case is `exact ih (step_inv root st .dotdot hst) h`.
    cycle_both, each half: `rw [resolve, List.reverse_cons, List.reverse_reverse, ha]` (or `hb`); in
    `succ` the `a` half then ends with `exact ih.2` and the `b` half with `exact ih.1`.
-/
