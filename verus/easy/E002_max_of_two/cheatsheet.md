# E002 · Max of two: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R2 has two:
`r2_pick`, which holds the step, and its caller `r2_caller`). Toggle its step, save, and watch the
same errors appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: exec `fn` with `requires`/`ensures`, `u8`/`i64`, `assert`. E001
(*Absolute value*): an exec `-` or `+` must stay in its type's range. **New here:** `if … else` as
an expression and what the verifier knows in each branch; several `ensures` clauses, and `||` in a
clause.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E002` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | in at least one branch, the value returned does not satisfy that clause | fix the branch, or the condition that selects it (R1) |
| possible arithmetic underflow/overflow | an exec `+ -` may leave its type's range | do it only in a branch whose condition rules that out (R1) |
| assertion failed (in a caller) | the callee's `ensures` do not give the fact: a caller knows nothing else about the result | add the missing clause to the callee's `ensures` (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes a parameter `a` as `old(a)` (its value at the start of the function), and
a clause `A \|\| B` as `!(A) ==> B`: "if the first side fails, the second must hold".

---

## Part 1 · `max2`

Statement: for `a, b: i64`, return `r` with `r >= a`, `r >= b`, and `r` equal to one of them. The
last clause rules out a value that is merely large enough, such as `i64::MAX`.

### Choosing a value

**R1 · `if c { e1 } else { e2 }`** is an expression: it has a value, and both branches must have the
same type, so it can stand on the right of `=` or be the whole function body. It changes the
**context**: each branch is checked with `c` (resp. `!c`) added to the context. In the guide that is
what makes the `r - 1` inside the else branch safe: there `r` is odd, so `r >= 1`; the same
subtraction outside any branch may underflow. After the `if` the verifier does not know which
branch ran, only that the result is one of the two branch values. Placeholders: `x: u8`, the result
`r: u8`, rounded down to an even number.

| Experiment | Verifier |
|---|---|
| probe `let bad: u8 = x - 1;` | ✗ overflow `let bad: u8 = x - 1;` · ✘ `0 <= x - 1` |
| off R1 `r = if r % 2 == 0 { r } else { r - 1 };` | ✗ postcondition `r % 2 == 0,` · ✘ `r % 2 == 0` |
| probe `assert(r == x \|\| r == x - 1);` | ✓ known |

Without the `if`, `r` is still `x`, which may be odd. The probe after the step shows what the `if`
leaves known: one of its two branch values, either one.

### Several clauses, and `||`

**R2 · `ensures A, B || C`** changes the **goal list**: the comma-separated clauses are and-ed, so
each is its own goal, and a clause `B || C` holds when either side holds, so each branch of an `if`
may prove a different side. For a **caller** the `ensures` is all it knows about the result. From
`r == x || r == y` it learns "`r` is `x` or `y`" without knowing which one, and that is still enough
when `x` and `y` share a property. Placeholders: `r2_pick(c, x, y)` returns `x` if `c` holds and
`y` otherwise; the R2 step is in its `ensures`. Its caller `r2_caller` knows `x` and `y` are even, and
the error appears there.

| Experiment | Verifier |
|---|---|
| off R2 `r == x \|\| r == y,` | ✗ assertion `assert(r % 2 == 0);` |
| probe `assert(r == y);` | ✗ unknown |

Without the `||` clause the caller knows only `c ==> r == x`, and here `c` is `x < y`, which may be
false. The probe shows the other half: the disjunction does not say which side holds.

### Worked combinations

**W1 · R1 + R2:** return an even one of `x` and `y`, given that at least one is even. The `||` sits
in `requires` this time. In the else branch the verifier knows `x` is odd (R1), so the `requires`
leaves only `y` even, and that branch proves the `y` side of `r == x || r == y` (R2).

| Experiment | Verifier |
|---|---|
| off W1 `x % 2 == 0 \|\| y % 2 == 0,` | ✗ postcondition `r % 2 == 0,` · ✘ `r % 2 == 0` |

The exercise is the same shape with an order test instead of a parity test: in the else branch of
`a >= b` the verifier knows `a < b`.

## Traps

- **Every branch must satisfy every clause.** The verifier checks the three `ensures` clauses
  separately for each branch of the `if`; a branch that satisfies two of them still fails.
- **`r == a || r == b` is not decoration.** Without it `i64::MAX` would be a valid "maximum"; with it,
  each branch must return one of the arguments.
- **`if` without `else` has no value** (its type is `()`), so it cannot be the function's result.
  Both branches must give an `i64`.
- **Compare once.** `if a >= b { a } else { … }` needs no second test (no `else if`): the else
  branch is checked with `a < b` in the context (R1), so it simply returns the other argument.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a value chosen by a condition | `if c { e1 } else { e2 }` (both branches the same type) | R1 |
| a step that is safe only under a condition | do it inside the branch: `if r % 2 == 0 { r } else { r - 1 }` | R1 |
| several postconditions | `ensures A, B, C` (and-ed, one goal each) | R2 |
| "the result is one of these" | `ensures r == x \|\| r == y` | R2 |
| a caller needs a fact about a result | put it in the callee's `ensures`: the caller knows nothing else | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
