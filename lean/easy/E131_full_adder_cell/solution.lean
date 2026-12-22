/- E131 | Full adder cell | 2-3 min | Bool, ^^, Bool.toNat, Bool.atLeastTwo, cases, <;>, revert, decide, full adder, gate netlist
GOAL
  A wire carries a `Bool`; `b.toNat` is its value as a number (`false` is 0, `true` is 1). A full
  adder cell takes two input bits `a`, `b` and a carry-in `c`, and outputs the pair
  (sum bit, carry-out). `fa` is its netlist of gates: XOR `^^`, AND `&&`, OR `||`. Prove that it adds:
  sum + 2 · carry-out = a + b + c as numbers. Then prove that the carry-out is the library's
  majority function `Bool.atLeastTwo a b c`, which is `true` when at least two inputs are.
BANNED: bv_decide

GUIDE
  Entries R1–R3: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace E131

-- BEGIN SPEC
-- Inputs: bits `a`, `b` and carry-in `c`. Output: (sum bit, carry-out).
def fa (a b c : Bool) : Bool × Bool :=
  (a ^^ b ^^ c, (a && b) || (c && (a ^^ b)))
-- END SPEC

/- SKELETON · fa_value
  1. Split on the value of every input, one goal per row of the truth table:   R1 (three times, with `<;>`)
  2. Each of the 8 goals has no variables left, so both sides compute:         rfl
-/
-- BEGIN SPEC
theorem fa_value (a b c : Bool) :
    (fa a b c).1.toNat + 2 * (fa a b c).2.toNat = a.toNat + b.toNat + c.toNat :=
-- END SPEC
  by
    cases a <;> cases b <;> cases c <;> rfl

/- SKELETON · fa_carry_majority
  The route of `fa_value` works again. The shorter one lets Lean go through the table:
  1. Move the three inputs out of the context into the goal:                   R2
  2. Check all 8 rows at once:                                                 R3
-/
-- BEGIN SPEC
theorem fa_carry_majority (a b c : Bool) : (fa a b c).2 = Bool.atLeastTwo a b c :=
-- END SPEC
  by
    revert a b c
    decide

end E131

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three bits have only 8 combinations: no algebra is needed, just the whole truth table.
H2. `cases a` splits on one input (R1). Chain the three splits with `<;>` so that each one runs on
    every goal so far. For the second theorem, `decide` checks the table by itself, but only when
    the inputs are bound by `∀` in the goal (R2, R3).
H3. `cases a <;> cases b <;> cases c <;> rfl`, and `revert a b c` followed by `decide`.
-/
