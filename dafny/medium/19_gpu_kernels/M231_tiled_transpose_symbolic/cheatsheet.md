# M231 · Tiled shared-memory transpose for any multiple-of-32 size: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, `if`, tuples, sets and set
comprehensions, `forall` statements, helper lemmas called from a proof; `opaque`/`reveal` and the
witness for a set comprehension as in M223 and E134. **New here:** nonlinear index arithmetic with
a symbolic row length, kept in small helper lemmas (a monotonicity helper, a bound, injectivity
by a case split), what a constant tile size gives for free, and a witness for a set of
(index, value) pairs named through an opaque function without revealing it.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M231` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (related location: one half of a chained `0 <= X < Y`, or one conjunct of `A && B`) | each half or conjunct of an `ensures` is a separate goal, reported on its own | the fact for that half |
| a postcondition could not be proved on this return path (related location: your helper's `ensures`) | with an opaque function, usually a missing `reveal`; or a nonlinear fact the verifier does not find | `reveal Flat();` (R1), or a monotonicity call (R2) |
| Verification out of resource | the verifier gave up, here on nonlinear arithmetic (products such as `r * R` of two variables) | a small helper lemma for the nonlinear fact (R2, W2), called from where it is needed |
| possible violation of postcondition of forall statement | the body of the `forall` statement does not prove its `ensures` for an arbitrary pair; for a membership, no witness term is in the proof | assert the comprehension's own function at the witness (R4) |
| assertion might not hold | the asserted fact is not known there; on a witness assert, the witness is the wrong one | the right witness (swap check: which coordinate is which) |

---

## Part 1 · `OutInRange`

Statement: thread `(tx, ty)` of block `(bx, bY)` (`bY`, not `by`: `by` is a Dafny keyword) writes
the output index
`OutIdx(GR, bx, bY, tx, ty) = Flat(R, bx * TILE + ty, bY * TILE + tx)`, where `R = TILE * GR` is
the number of input rows (the length of an output row), `TILE = 32`, and
`Flat(R, r, c) = r * R + c` is the index of element `(r, c)` in a row-major matrix with rows of
length `R`. Prove `0 <= OutIdx(...) < C * R` with `C = TILE * GC`: the output has `C` rows of
length `R`. `Flat` is `opaque`, and `GR`, `GC` are symbolic, so `r * R` is a product of two
variables.

### Opaque index function

**R1 · `reveal Spot();`** changes the **context**. An `opaque function` is a black box: the
verifier knows its signature but not its body, not even on literals. After `reveal Spot();` the
body is known on every path below it. In the exercise `Flat` is opaque, so every spec lemma sees
indices as unknown numbers: you reveal `Flat` only inside your own helper lemmas, where the
arithmetic is. That a product of two nonnegative numbers is nonnegative the verifier then knows by
itself. Placeholders: the garage ticket `Spot(S, f, k) = f * S + k` for spot `k` on floor `f`, with
`S` spots per floor.

| Experiment | Verifier |
|---|---|
| probe `assert Spot(S, 0, 3) == 3;` | ✗ unknown |
| off R1 `reveal Spot();` | ✗ postcondition `ensures 0 <= Spot(S, f, k)` |
| probe `assert Spot(S, f, k) == f * S + k;` | ✓ known |

### Nonlinear arithmetic in a helper

**R2 · `MulLe(a, b, n);` (a call of a small nonlinear helper)** changes the **context**: the
helper's `ensures a * n <= b * n` becomes known at these arguments. With `S` symbolic, `f * S` is
nonlinear arithmetic: the verifier has no complete method for it and does not compare `f * S`
with `F * S` by itself, even though distributing `(f + 1) * S` is known (the probe). Proved alone,
in a lemma with nothing else in it, the order fact is easy (`MulLe` has an empty body). Called at
`a = f + 1`, it closes the goal. Placeholders: `0 <= f < F`, `S >= 0`; the helper
`lemma MulLe(a, b, n) requires a <= b && n >= 0 ensures a * n <= b * n`.

| Experiment | Verifier |
|---|---|
| probe `assert (f + 1) * S == f * S + S;` | ✓ known |
| off R2 `MulLe(f + 1, F, S);` | ✗ postcondition `ensures f * S + S <= F * S` |

### Worked combination

**W1 · R1 + R2:** every ticket of an `F`-floor garage is below `F * S`. Reveal `Spot`, then the
helper at the next floor: `f * S + k < (f + 1) * S <= F * S`. The exercise's bound for `Flat` is
the same argument with rows for floors; OutInRange then calls it at the row and column that
`OutIdx` passes to `Flat`.

| Experiment | Verifier |
|---|---|
| off W1 `reveal Spot();` | ✗ postcondition `ensures Spot(S, f, k) < F * S` |
| off W1 `MulLe(f + 1, F, S);` | ✗ postcondition `ensures Spot(S, f, k) < F * S` |

## Part 2 · `OutInjective`

Statement: two threads `(bx, bY, tx, ty)` and `(bx2, bY2, tx2, ty2)` of the grid that write the
same output index are the same thread. So no output element is written twice, and the global
writes of phase 2 are race-free.

### What a constant tile size gives for free

**R3 · linear facts about a constant size** change nothing you must prove. With a literal size
(`BAY = 4` here, `TILE = 32` and `PITCH = 33` in the exercise) `b * BAY + j` is linear, and the
verifier knows by itself that bay and position are unique (`0 <= j < BAY`), that `k / BAY` and
`k % BAY` are in range, and that they recombine to `k`. So once the output rows
`bx * TILE + ty` are known equal, `bx` and `ty` follow, and `LoadTile`'s slot arithmetic is free.
The same uniqueness with the symbolic `S` is nonlinear, and the verifier runs out of resource on
it: that is the part you prove about `Flat`. No step: probes only. Placeholders: `0 <= j, j2 < BAY`,
`0 <= k < 10 * BAY`, `S` symbolic.

| Experiment | Verifier |
|---|---|
| probe `assert b * BAY + j == b2 * BAY + j2 ==> b == b2 && j == j2;` | ✓ known |
| probe `assert 0 <= k / BAY < 10 && 0 <= k % BAY < BAY;` | ✓ known |
| probe `assert k / BAY * BAY + k % BAY == k;` | ✓ known |
| probe `assert 0 <= j < S && 0 <= j2 < S && b * S + j == b2 * S + j2 ==> b == b2;` | ✗ out of resource `lemma R3_constant(S: int, b: int, j: int, b2: int, j2: int, k: int)` |

### Worked combination

**W2 · R1 + R2:** a spot on a higher floor has a larger ticket. The floors differ by `f - g >= 1`,
so the tickets differ by at least `(f - g) * S >= 1 * S`, which beats the difference of the
positions (less than `S`). The helper is called at `a = 1`, on the floor difference. Without the
call the verifier does not fail cleanly: it runs out of resource, the usual sign of a missing
nonlinear fact.

| Experiment | Verifier |
|---|---|
| off W2 `reveal Spot();` | ✗ postcondition `ensures Spot(S, g, m) < Spot(S, f, k)` |
| off W2 `MulLe(1, f - g, S);` | ✗ out of resource `lemma W2_higher_floor(S: int, g: int, m: int, f: int, k: int)` |

The exercise needs injectivity: equal flat indices give equal rows and columns. W2 rules out
`r < r2`; called with the roles exchanged it rules out `r2 < r`; and with `r == r2` the columns
follow once `Flat` is revealed.

## Part 3 · `OutCovers`

Statement: for every output element `(r, c)` (`0 <= r < C`, `0 <= c < R`), the pair
`(Flat(R, r, c), inp[c][r])` is in `OutWrites`: some thread writes index `Flat(R, r, c)`, and the
value it writes is input element `(c, r)`. `OutWrites` is the set of `(OutIdx, OutVal)` pairs over
all threads of the grid, built by one set comprehension over `bx, bY, tx, ty`. With Part 2 this
says that the output is exactly the transpose.

### A witness for a set of pairs

**R4 · `assert Park(B, f, b, j) == v;` (a witness through the comprehension's own function)**
changes the **context**. A pair `(v, w)` is in `set f, b, j | R(f, b, j) :: (Park(B, f, b, j), j)`
exactly when ONE triple with `R` gives both components. The verifier never searches for the
triple: it tries only terms `Park(...)` already in the proof. For spot `k` the triple is
`(f, k / BAY, k % BAY)` (R3), and `Park` of it equals `Spot(BAY * B, f, k)` without a reveal: the
arguments `k / BAY * BAY + k % BAY` and `k` are equal, and an opaque function gives equal results
on equal arguments. Naming the same value through `Spot` instead of `Park` does not help: it is
`Park` that the comprehension matches on. Placeholders: `BAY = 4` spots per bay, `B` bays per
floor, `Park(B, f, b, j) = Spot(BAY * B, f, b * BAY + j)`, and `Valet(B, F)`, the pairs
(ticket, position in the bay) over all floors, bays and positions.

| Experiment | Verifier |
|---|---|
| probe `assert Spot(BAY * B, f, k / BAY * BAY + k % BAY) == Spot(BAY * B, f, k);` | ✓ known |
| probe `assert (Spot(BAY * B, f, k), 0) in Valet(B, F);` | ✗ unknown |
| off R4 `assert Park(B, f, k / BAY, k % BAY) == Spot(BAY * B, f, k);` | ✗ postcondition `ensures (Spot(BAY * B, f, k), k % BAY) in Valet(B, F)` |

### Worked combination

**W3 · R4 for every spot:** a `forall` statement over the pairs `(f, k)` runs R4's step for an
arbitrary pair; afterwards every spot of every floor is known to be in `Valet`.

| Experiment | Verifier |
|---|---|
| off W3 `assert Park(B, f, k / BAY, k % BAY) == Spot(BAY * B, f, k);` | ✗ forall postcondition `ensures (Spot(BAY * B, f, k), k % BAY) in Valet(B, F)` |

The exercise is W3 with a four-coordinate witness taken from two `/`, `%` pairs: output row
`r = bx * TILE + ty` and output column `c = bY * TILE + tx`. The second component, the value, needs
no step of its own (R3: `Slot` and `LoadTile` use only the constants `TILE` and `PITCH`).

## Traps

- **A reveal alone runs out of resource.** With only `reveal Flat();` in `OutInRange` or
  `OutInjective`, the verifier faces the nonlinear goal with all the thread arithmetic around it
  and gives up. Reveal inside small helpers whose only content is the `Flat` fact.
- **Call the monotonicity helper on the row difference.** In "a later row is larger", the call
  `MulMono(1, r2 - r, R)` works; the call at the next row, `MulMono(r + 1, r2, R)`, leaves a
  postcondition error (and, written straight into the injectivity helper, runs out of resource).
  W1 (the bound) is the place for the next-row form. The row-difference call may also go straight
  into the injectivity helper, after `reveal Flat();`, as `MulMono(1, r2 - r, R)` when `r < r2`
  and `MulMono(1, r - r2, R)` when `r2 < r`: that verifies too. The separate lemma (W2) only
  writes the step once for both orders.
- **Both orders.** `r < r2` and `r2 < r` are separate cases: with one call missing, the verifier
  runs out of resource on the other.
- **The equal-row case needs the reveal.** After the two calls, `r == r2` is known, but
  `Flat(R, r, c) == Flat(R, r, c2)` gives `c == c2` only with `Flat` revealed.
- **No reveal in OutCovers.** The witness equation `OutIdx(...) == Flat(TILE * GR, r, c)` holds
  because the arguments are equal (R3, R4); a `reveal Flat();` there is harmless but not needed.
- **Name the witness through `OutIdx`.** The comprehension matches on `OutIdx(...)` (or
  `OutVal(...)`). The same equation written with `Flat` on both sides,
  `Flat(TILE * GR, r / TILE * TILE + r % TILE, …) == Flat(TILE * GR, r, c)`, is true but leaves
  the forall error.
- **Which coordinate is which.** The output row is `bx * TILE + ty` and the column
  `bY * TILE + tx`: phase 2 swaps `tx` and `ty`. A witness with `tx = r % TILE` fails ("assertion
  might not hold" on the assert, and the forall error).
- **Symbolic sizes are the point.** `GR` and `GC` are parameters, so `r * R` is a product of two
  variables. With a fixed grid every index would be linear, and R3 would do all the work.
- **Synchronous phases.** `LoadTile` writes every slot at once, and phase 2 reads the finished
  tile; the barrier is what makes this the meaning of the kernel. The padding slots are never
  written by a thread nor read by phase 2 (the model puts 0 there).
- **Phase 1 is given as its result.** Only phase 2 is a per-thread set of writes (`OutWrites`).
  `LoadTile` is defined slot by slot, through the inverse map `ty = k / PITCH`, `tx = k % PITCH`,
  so "each thread writes its own slot, and no two threads write the same slot" is part of the
  model, not a theorem here (with the constant pitch it is linear and automatic, R3).
- **The padding is not what is proved.** `PITCH = 33` (instead of 32) only spreads a column of
  the tile over the 32 shared-memory banks, so phase 2's column reads do not conflict: a speed
  matter. The three theorems hold with `PITCH = 32` as well; bank conflicts are not modeled.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact: a `reveal`, a
  monotonicity call, or a witness term.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use the body of an opaque function | `reveal Flat();`, inside a small helper lemma | R1 |
| `a * n <= b * n` for `a <= b`, `n >= 0` | a helper `lemma MulMono(a: int, b: int, n: int)` with an empty body, then `MulMono(a, b, n);` | R2 |
| a bound `Flat(R, r, c) < C * R` | reveal, then the monotonicity call at the next row `r + 1` | W1 |
| a later row has a larger flat index | reveal, then the monotonicity call at `1` and the row difference | W2 |
| injectivity from a strict order | `if r < r2 { L(…); }` and `if r2 < r { L(…); }` (roles exchanged), then reveal for equal rows | W2 |
| facts about `b * 32 + j`, `k / 32`, `k % 32` | nothing: a constant size is linear | R3 |
| a pair `(v, w)` is in a comprehension of pairs | `assert F(witness) == v;` with `F` the comprehension's own function | R4 |
| every pair `(r, c)` | `forall r, c \| R(r, c) ensures … { assert F(…) == …; }` | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
