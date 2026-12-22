/- M201 | A recursive-descent parser for prefix notation | 15-20 min | parser, Option, do-notation, fuel, structural induction, induction on fuel, List.append, match, split
GOAL
  In prefix notation the operator comes first: `1 + 2 * 3` is `+ 1 * 2 3`. `print` writes an expression tree
  as its list of tokens (symbols) in that order; `parse` reads such a list back, or returns `none` (failure).
  Prove that `parse` recovers every printed tree (completeness) and accepts nothing else (soundness).

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M201

-- BEGIN SPEC
/-- An expression tree: a number, a sum or a product. -/
inductive Expr
  | num (n : Nat)
  | plus (a b : Expr)
  | times (a b : Expr)
  deriving DecidableEq, Repr

/-- A token: a number, the symbol `+` or the symbol `*`. -/
inductive Tok
  | num (n : Nat)
  | plus
  | times
  deriving DecidableEq, Repr

/-- The tokens of a tree in prefix order: operator, left operand, right operand. -/
def print : Expr → List Tok
  | .num n => [.num n]
  | .plus a b => .plus :: (print a ++ print b)
  | .times a b => .times :: (print a ++ print b)

/-- Read one expression from the front of the input. Returns the tree and the unused tokens.
The first argument is fuel: it drops by one at each nested call, so the recursion ends. -/
def parseF : Nat → List Tok → Option (Expr × List Tok)
  | 0, _ => none                                -- out of fuel
  | _ + 1, [] => none                           -- an expression was expected
  | _ + 1, .num n :: ts => some (.num n, ts)
  | f + 1, .plus :: ts => do
      let (a, ts₁) ← parseF f ts                -- the left operand
      let (b, ts₂) ← parseF f ts₁               -- the right operand, from what is left
      return (.plus a b, ts₂)
  | f + 1, .times :: ts => do
      let (a, ts₁) ← parseF f ts
      let (b, ts₂) ← parseF f ts₁
      return (.times a b, ts₂)

/-- Read the whole input as one expression, with one unit of fuel per token. -/
def parse (ts : List Tok) : Option Expr :=
  match parseF ts.length ts with
  | some (e, []) => some e
  | _ => none
-- END SPEC

/- SKELETON · parse_print
  1. Induction on `e` fails on the statement as it stands. In `.plus a b` the first call of `parseF`
     runs on `print a ++ print b`, with more fuel than `print a` has tokens. So first prove, with
     `have`, a fact about `parseF` that is general enough for that call:
       key : what `parseF` returns for a tree `e`. On which inputs? With which amounts of fuel?
     Keep everything except `e` under a `∀`, and do induction on `e`:                R1
       every case      introduce the variables; case split on the fuel:              R3, R4
                       zero fuel is impossible, because a printed tree has a token:  R6
       num             both sides compute to the same value:                         rfl
       plus, times     turn the fuel bound into a sum of lengths:                    R7 with R8
                       bring the goal into the shape of the first call:              R7 with R9
                       first call:  the hypothesis for `a`, then remove the `some`:  R10 → R11
                       second call: the hypothesis for `b`; the rest computes:       R10 → rfl
                       (`omega` proves the fuel bound of each call:                  R12)
     The proof for `times` is the one for `plus`, unchanged. Write it once for both:   R5
  2. Use `key` on the call that `parse` makes. Which leftover does `parse` want?     R13 → R14
     Unfold `parse` and rewrite with that fact:                                      R15 → rw
-/
-- BEGIN SPEC
theorem parse_print (e : Expr) : parse (print e) = some e :=
-- END SPEC
  by
    have key : ∀ (e : Expr) (f : Nat) (r : List Tok),
        (print e).length ≤ f → parseF f (print e ++ r) = some (e, r) := by
      intro e
      induction e with
      | num n =>
        intro f r hf
        cases f with
        | zero => simp [print] at hf
        | succ f => rfl
      | plus a b iha ihb | times a b iha ihb =>
        intro f r hf
        cases f with
        | zero => simp [print] at hf
        | succ f =>
          simp only [print, List.length_cons, List.length_append] at hf
          simp only [print, List.cons_append, List.append_assoc, parseF]
          rw [iha f _ (by omega)]
          simp only [Option.bind_eq_bind, Option.bind_some]
          rw [ihb f _ (by omega)]
          rfl
    have h := key e (print e).length [] (Nat.le_refl _)
    rw [List.append_nil] at h
    unfold parse
    rw [h]

/- SKELETON · parse_sound
  1. The recursion of `parseF` is on the fuel, and now the tree is an output. First prove, with `have`:
       key : if `parseF` succeeds, what was its input, in terms of the two outputs?
     Keep everything except the fuel under a `∀`, and do induction on the fuel:      R2
       zero            `parseF` returned `none`, so the hypothesis is absurd:        R3, R6
       succ            case split on the input list, then on its first token:        R5
         no token      absurd again:                                                 R6
         number        read the two outputs off the hypothesis:                      R16
                       (R7 at `h` first only makes it readable)
         plus, times   success of the `do` block means success of both calls:        R7, R17 → R18
                       one induction hypothesis per call:                            R19, twice
                       then unfold `print` and compare the two lists:                R7 with R9
     Again one proof serves both `plus` and `times`:                                 R5
  2. Unfold `parse` in `h` and split its `match`:                                    R15, R20
       first branch    `key` for that call; the leftover is `[]`:                    R16, R19 → R14
       second branch   `none` is not `some e`:                                       R16
-/
-- BEGIN SPEC
theorem parse_sound (ts : List Tok) (e : Expr) (h : parse ts = some e) : ts = print e :=
-- END SPEC
  by
    have key : ∀ (f : Nat) (ts : List Tok) (e : Expr) (r : List Tok),
        parseF f ts = some (e, r) → ts = print e ++ r := by
      intro f
      induction f with
      | zero => intro ts e r h; simp [parseF] at h
      | succ f ih =>
        intro ts e r h
        cases ts with
        | nil => simp [parseF] at h
        | cons t ts =>
          cases t with
          | num n =>
            simp only [parseF] at h
            cases h
            rfl
          | plus | times =>
            simp [parseF, Option.bind_eq_some_iff] at h
            obtain ⟨a, ts₁, ha, b, hb, rfl⟩ := h
            rw [ih _ _ _ ha, ih _ _ _ hb]
            simp only [print, List.cons_append, List.append_assoc]
    unfold parse at h
    split at h
    · rename_i e' h'
      cases h
      rw [key _ _ _ _ h', List.append_nil]
    · cases h

end M201

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `parse` is only a wrapper. Both theorems are really about `parseF`, which returns leftover tokens,
    so both general facts must mention the leftover. For completeness, put arbitrary tokens `r` after
    the printed tree and allow any fuel that is large enough. For soundness, relate the input to the
    tree and the leftover.
H2. Completeness, by induction on `e` (R1):
      `key : ∀ (e : Expr) (f : Nat) (r : List Tok),`
      `        (print e).length ≤ f → parseF f (print e ++ r) = some (e, r)`
    Soundness, by induction on `f` (R2):
      `key : ∀ (f : Nat) (ts : List Tok) (e : Expr) (r : List Tok),`
      `        parseF f ts = some (e, r) → ts = print e ++ r`
    In `plus`, the first call leaves `print b ++ r`: associativity (R9) makes that visible.
H3. Both facts: `| plus a b iha ihb | times a b iha ihb => …` and `| plus | times => …` handle two cases at once.
    Completeness, `plus`, fuel `f + 1`: `simp only [print, List.length_cons, List.length_append] at hf`,
    `simp only [print, List.cons_append, List.append_assoc, parseF]`, `rw [iha f _ (by omega)]`,
    `simp only [Option.bind_eq_bind, Option.bind_some]`, `rw [ihb f _ (by omega)]`, `rfl`.
    Afterwards: `have h := key e (print e).length [] (Nat.le_refl _)`.
    Soundness, `plus`: `simp [parseF, Option.bind_eq_some_iff] at h`,
    `obtain ⟨a, ts₁, ha, b, hb, rfl⟩ := h`, `rw [ih _ _ _ ha, ih _ _ _ hb]`, `simp [print]`.
-/
