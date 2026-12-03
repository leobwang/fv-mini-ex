# E045 · Strip factors of two: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants (after the
loop the verifier knows only the invariants and the negated guard), `nat`, and `%` / `/` on
naturals (`m % 2` is the remainder, `m / 2` rounds down). **New here:** a termination measure
(`decreases`) for a loop whose guard is an `==` test, an invariant that the termination proof
needs, and a conserved-quantity invariant that rebuilds the input from the loop's variables.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E045` checks that. A termination error
points at the `while` of the loop whose measure fails.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| cannot prove termination; try supplying a decreases clause for the loop | there is no `decreases` clause, and Dafny could not guess a measure from the guard (it guesses only from `<`, `<=`, `>`, `>=`, `!=` guards such as `i < n`, never from `==`) | `decreases e` with an `e` that shrinks on every pass (R1) |
| decreases expression might not decrease | the measure (written or guessed) is not shown to shrink on every pass | an invariant that supplies the missing fact, often positivity (R2) |
| a postcondition could not be proved on this return path (at the method's `{`; related location: the `ensures` clause that failed) | the invariants and the negated guard, which are all the verifier knows after the loop, do not imply that `ensures` | a missing invariant, often the conserved quantity (R3) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | strengthen the invariants, or fix the body |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `StripTwos`

Statement: given `n > 0`, halve `m` (starting at `n`) while it is even, counting the halvings in
`k`. At the end `m` is odd and `n == m * Pow2(k)`, where `Pow2(k)` is `2` to the power `k`. The
loop is written; the invariants and the termination measure are missing.

### The termination measure

**R1 · `decreases e`** changes the **goal list**: every pass must make `e` smaller, and `e` must
stay `>= 0` (automatic for a `nat`). That proves the loop ends. Dafny guesses `e` only from a guard
built with `<`, `<=`, `>`, `>=` or `!=` (`i < n` gives `n - i`). An `==` guard such as `x % 10 == 9`
gives it nothing to guess from, so the loop needs the clause. The measure is the variable that shrinks on every pass.
Placeholders: `x0: nat`, the result `x` that loses its last decimal digit while that digit is 9.

| Experiment | Verifier |
|---|---|
| off R1 `decreases x` | ✗ termination `while x % 10 == 9` |
| probe `assert x > 0;` | ✓ known |
| probe `assert x / 10 < x;` | ✓ known |

The probes are the two facts the measure needs: inside the body the guard gives `x != 0` (since
`0 % 10` is `0`), and so dropping a digit makes `x` smaller.

### The fact the measure needs

**R2 · an invariant for termination** changes the **goal list**: the measure must shrink on every
pass, and that is often true only under a fact about the loop's variables. In the guide `x + y`
shrinks only if the number taken away is positive: subtracting `0` changes nothing. `requires a > 0
&& b > 0` holds at the start, but facts about variables the loop changes are forgotten inside the
loop unless they are invariants. Placeholders: `a b: nat`, both positive, locals `x, y` that start
as `a, b`; the body subtracts the smaller from the larger, with `decreases x + y`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant x > 0` | ✗ termination `while x != y` |
| off R2 `invariant y > 0` | ✗ termination `while x != y` |
| probe `assert x > 0 && y > 0;` | ✓ known |
| probe `assert x > y;` | ✗ unknown |

Each invariant is needed: with `y == 0` the pass `x := x - y` leaves `x + y` unchanged. The last
probe fails: either branch can run, so the proof must cover both `x - y` and `y - x`, and each needs
its own positivity fact. In the exercise `0` is even and `0 / 2` is `0`, so halving shrinks `m`
only when `m != 0`.

### What every pass keeps

**R3 · a conserved-quantity invariant `invariant n == F(vars)`** changes the **goal list**: it says
how the input `n` can be rebuilt from the loop's current variables. Each pass changes the variables
but not that value, so the invariant is kept. After the loop it, with the negated guard, gives the
postcondition. Placeholders: `n: nat`, the quotient `q` and the remainder `r` of dividing `n` by 3
by repeated subtraction.

| Experiment | Verifier |
|---|---|
| off R3 `invariant n == 3 * q + r` | ✗ postcondition `ensures n == 3 * q + r && r < 3` |
| probe `assert n == 3 * q + r;` | ✓ known |
| probe `assert r < 3;` | ✓ known |

The first probe is at the end of the body: one pass keeps the value `3 * q + r`. The second is after
the loop: the negated guard `!(r >= 3)` is `r < 3`.

The exercise uses all three: a conserved quantity that rebuilds `n` from `m` and `k` (R3), and
`decreases m` (R1) because the guard `m % 2 == 0` is an `==` test. The fact `m != 0` that the
measure needs (R2) is already a consequence of the R3 invariant and `n > 0` (`n == 0 * Pow2(k)`
would be `0`), so an explicit `invariant m > 0` is optional there. Drop both invariants and you see
R2's error: "decreases expression might not decrease" at the `while`.

## Traps

- **Dafny guesses `decreases` only from a `<`, `<=`, `>`, `>=` or `!=` guard** (`i < n`, `x > 0`,
  `x != y`), never from `==`. The guard `m % 2 == 0` gives it nothing, so the stub fails with "cannot prove termination; try supplying a
  decreases clause for the loop". A `!=` guard gets the guess `|A - B|`, which can succeed by
  accident: `while x % 5 != 0 { x := x - 1; }` verifies without a clause, because `x % 5` itself
  goes down.
- **0 is even.** A loop "halve while even" never stops at `m = 0`, so `decreases m` needs `m != 0`
  (R2). Here `n > 0` and the conserved quantity already rule out `m == 0`, so an explicit
  `invariant m > 0` is optional; without both invariants the verifier reports "decreases expression
  might not decrease".
- **After the loop only the invariants and the negated guard are known.** `!(m % 2 == 0)` gives
  `m % 2 == 1` (for a `nat`); the rest of the postcondition must come from an invariant (R3).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove a loop ends when the guard is an `==` test | `decreases x` (`x` shrinks every pass, stays `>= 0`) | R1 |
| see "cannot prove termination" | no clause and no `<`/`<=`/`>`/`>=`/`!=` guard: write `decreases` | R1 |
| the measure shrinks only under a fact | `invariant x > 0` (kept by every pass) | R2 |
| see "decreases expression might not decrease" | the measure is there; the fact it needs is missing | R2 |
| relate the input to the loop's variables | `invariant n == F(vars)`, e.g. `n == 3 * q + r` | R3 |
| finish the postcondition after the loop | invariants + the negated guard | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
