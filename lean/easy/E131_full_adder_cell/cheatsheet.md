# E131 · Full adder cell: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** the bit-level vocabulary of the hardware
topic. A wire is a `Bool`, a circuit is a function on `Bool`s built from gates, `Bool.toNat` gives a bit
its value as a number, and `Bool.atLeastTwo` is the carry function of Lean's bit-vector library.

## How to read an entry

Each entry is one tactic. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal", a statement about the bits it is applied to.
- Placeholders are written as Lean binders, such as `(P : Bool → Prop)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `a ^^ b` | XOR: `true` when exactly one of `a`, `b` is `true` |
| `a ^^ b ^^ c` | `(a ^^ b) ^^ c`: `true` when an odd number of the three are `true` |
| `a && b`, `a \|\| b`, `!a` | AND, OR, NOT. `&&` binds tightest, then `^^`, then `\|\|` |
| `(fa a b c).fst`, `(fa a b c).snd` | the sum bit and the carry-out. The infoview prints `.1` as `.fst` and `.2` as `.snd` |
| `b.toNat` | `Bool.toNat b`, the bit as a number: `false.toNat` is 0, `true.toNat` is 1 |
| `a.atLeastTwo b c` | `Bool.atLeastTwo a b c`, defined as `a && b \|\| a && c \|\| b && c`: the majority of three bits |
| `case true.false` | the goal where the first input split is `true` and the second is `false` |

---

## Part 1 · `fa_value`

Statement: `(fa a b c).1.toNat + 2 * (fa a b c).2.toNat = a.toNat + b.toNat + c.toNat`. The two output bits,
read as a 2-bit number with the carry-out as the high bit, are the sum of the three input bits. Three bits have
only 8 combinations, so the proof is the truth table: one goal per row, and each row is a computation.

**R1 · `cases b`** changes the **goal list and the context**: `b` leaves the context, and there is one goal for
each value, `false` first. Placeholders: `(P : Bool → Prop)`. Chain splits with `<;>` (TACTIC_STATES,
"Structure"), so that the next one runs on every goal.

| Before | After |
|---|---|
| `b : Bool ⊢ P b` | `⊢ P false`, `⊢ P true` |

Once no variable is left, `rfl` (TACTIC_STATES, "Closing") closes the goal: both sides compute to the same number.

**W1: a half adder.** `ha x y = (x ^^ y, x && y)` adds two bits, with no carry-in. The statement, the first goal
after `cases x`, and the last goal after both splits (its two sides are both 2):

```lean-goal
⊢ (ha x y).fst.toNat + 2 * (ha x y).snd.toNat = x.toNat + y.toNat
⊢ (ha false y).fst.toNat + 2 * (ha false y).snd.toNat = false.toNat + y.toNat
⊢ (ha true true).fst.toNat + 2 * (ha true true).snd.toNat = true.toNat + true.toNat
```

---

## Part 2 · `fa_carry_majority`

Statement: `(fa a b c).2 = Bool.atLeastTwo a b c`. The netlist computes the carry-out as
`(a && b) || (c && (a ^^ b))`, which reuses the gate `a ^^ b` of the sum. The library writes it as a majority of
three bits. They are different circuits for the same function. The library's form matters later: its lemma
`BitVec.carry_succ` says that each carry of a bit-vector addition is `Bool.atLeastTwo` of the two bits and the
previous carry.

Part 1's proof works here too. The entries below hand the whole truth table to Lean.

**R2 · `revert a b`** changes the **context and the goal**: `a` and `b` leave the context, and the goal becomes a
statement about all of their values. It is the inverse of `intro a b`. Placeholders:
`(P : Bool → Bool → Prop) (a b : Bool)`.

| Before | After |
|---|---|
| `a b : Bool ⊢ P a b` | `⊢ ∀ (a b : Bool), P a b` |

**R3 · `decide`** **closes** a statement `∀ (a b : Bool), …` whose body Lean can compute, such as an equation
between circuits: it evaluates the body on every combination of bits and checks that all are true. The guide's
example closes `⊢ ∀ (a b : Bool), (a && b) = (b && a)`. `decide +revert` does R2 and R3 in one step.

**W2: XOR built from OR, AND and NOT.** R2 turns the first goal into the second, and R3 closes it:

```lean-goal
⊢ ((x || y) && !(x && y)) = (x ^^ y)
⊢ ∀ (x y : Bool), ((x || y) && !(x && y)) = (x ^^ y)
```

---

## Traps

- **`rfl` before the split fails.** With a variable input, the gates cannot compute, and Lean reports that the two
  sides are "not definitionally equal". Every input must be split: after only `a` and `b`, `rfl` still fails.
- **`cases a; cases b; cases c` is not the truth table.** After `;` the next tactic runs on the first goal only.
  Use `<;>`.
- **`decide` refuses a variable in the context**: "Expected type must not contain free variables". Use `revert`
  first (R2), or `decide +revert`.
- **Unfolding is not enough.** `simp [fa]` replaces `fa` by its gates (and prints `^^` as `!=`), then stops with an
  unsolved goal: it does not go through the table.
- **`bv_decide` is banned** in this whole topic: it hands bit-level goals to an external SAT solver, which would
  hide the circuit arguments that the later problems teach.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| split on one bit | `cases a` | R1 |
| split on every bit | `cases a <;> cases b <;> cases c` | R1 |
| close a goal with only concrete bits | `rfl` | TACTIC_STATES |
| move the bits from the context into the goal | `revert a b c` | R2 |
| check a statement for all bits | `decide` | R3 |
| R2 and R3 in one step | `decide +revert` | R3 |
| see the state | infoview | |
