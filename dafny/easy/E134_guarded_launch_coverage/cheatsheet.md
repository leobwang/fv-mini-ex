# E134 · A guarded launch covers exactly 0..N: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** E016 (asserting a witness), E024 (forall statements), E058 (set comprehensions with
two bound variables) and Dafny basics: lemmas, `requires`/`ensures`, `/` and `%`.
**New here:** proving membership in a two-variable set comprehension by naming the witness pair,
computing that pair with `/` and `%`, the two directions of a membership `<==>`, and ceiling
division. Domain: the GPU topic's thread model, a 1-D launch of `Grid(n)` blocks of `BLOCK = 128`
threads, where thread `t` of block `b` has global index `Gid(b, t) = b * BLOCK + t`. The later
GPU problems reuse `BLOCK` and `Gid`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E134` checks that. To try a step of the
SKELETON on the exercise itself, copy `problem.dfy` to a scratch file and run
`tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the lemma the context does not imply the `ensures`. For a lemma with an empty body it is reported at the opening `{` | a forall statement that supplies the missing direction (R3) |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` for an arbitrary bound variable | the step that would prove it; for `i in S`, name the witness term (R1, R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it, or the fact is false (floor division in R4) |
| Warning: Could not find a trigger for this quantifier | a comprehension or quantifier whose terms are bare arithmetic (`set h, m \| … :: h * HOUR + m`); warnings fail the checker | name the term as a function (`Mins(h, m)`, `Gid(b, t)`) |

---

## Part 1 · `Cover`

Statement: `Covered(n)` is the set of global indices `Gid(b, t)` over every block `b` of the grid
(`0 <= b < Grid(n)`) and every lane `t` of a block (`0 <= t < BLOCK`) that pass the guard
`Gid(b, t) < n`. Prove that it is exactly `0 .. n - 1`: every element gets a thread (no index is
skipped), and no thread writes past the end. `Grid(n) = (n + BLOCK - 1) / BLOCK` is `n / BLOCK`
rounded up: the last block may be partial, and the guard switches off its spare threads. The
lemma has no induction, so there is no `{:induction false}`: an empty body fails because nobody
names a thread for an arbitrary `i`.

### Proving one value is a member

**R1 · `assert Mins(2, 5) == 125;` (naming a witness pair)** changes the **context**. A value `v`
is in `set h, m | R(h, m) :: Mins(h, m)` exactly when `v == Mins(h, m)` for some pair `(h, m)` with
`R(h, m)`. The verifier never searches for that pair, not even for literal numbers: it tries only
terms `Mins(a, b)` already in the proof. The assert puts the term in and membership follows. It
helps for that one value only: `126` needs the pair `(2, 6)`. Placeholders: the clock `Mins(h, m) =
h * HOUR + m` with `HOUR = 60`, and `Day()`, the minutes `Mins(h, m)` with `0 <= h < 24`,
`0 <= m < HOUR`.

| Experiment | Verifier |
|---|---|
| probe `assert 126 in Day();` | ✗ unknown |
| off R1 `assert Mins(2, 5) == 125;` | ✗ postcondition `ensures 125 in Day()` |

**R2 · `/` and `%` by a constant** give the witness pair for a symbolic `k`, and change the
**context** with no step: for `0 <= k` the verifier knows `0 <= k % HOUR < HOUR`,
`k == k / HOUR * HOUR + k % HOUR`, and a bound on `k / HOUR` from a bound on `k`. What it still
lacks is the term: the pair `(k / HOUR, k % HOUR)` serves as a witness only once
`Mins(k / HOUR, k % HOUR)` is mentioned. In the exercise the pair is (block `i / BLOCK`, lane
`i % BLOCK`). Placeholders: `k` with `0 <= k < 24 * HOUR`.

| Experiment | Verifier |
|---|---|
| probe `assert k in Day();` | ✗ unknown |
| probe `assert 0 <= k % HOUR < HOUR && 0 <= k / HOUR < 24;` | ✓ known |
| probe `assert k == k / HOUR * HOUR + k % HOUR;` | ✓ known |
| off R2 `assert Mins(k / HOUR, k % HOUR) == k;` | ✗ postcondition `ensures k in Day()` |

### Every value, both directions

**R3 · `forall k | R(k) ensures k in S { … }`** changes the **context**: it proves `k in S` for
an arbitrary `k` in the range, by running the body (the R2 step) for that `k`, and afterwards
`forall k :: R(k) ==> k in S` is known. Of a membership `<==>`, this `<==` direction is the one
that needs a witness. The `==>` direction (`v in S ==> …`) needs no step: membership hands the
verifier a pair `(h, m)` with `v == Mins(h, m)`, and the bounds on `v` follow from those on `h`,
`m`. Placeholders: `Day()` and the range `0 <= k < 24 * HOUR`.

| Experiment | Verifier |
|---|---|
| probe `assert forall v :: v in Day() ==> 0 <= v < 24 * HOUR;` | ✓ known |
| off R3 `forall k \| 0 <= k < 24 * HOUR ensures k in Day() { assert Mins(k / HOUR, k % HOUR) == k; }` | ✗ postcondition `ensures forall v :: v in Day() <==> 0 <= v < 24 * HOUR` |

### The grid size

**R4 · ceiling division `(n + HOUR - 1) / HOUR`** changes nothing you must prove. It counts the
hours that `n` minutes start, a partial last hour included, and the verifier knows by itself that
every minute `k < n` lies in one of them (`k / HOUR` is below it). Floor division `n / HOUR` drops
the partial last hour, and then the bound is false (`k = 60`, `n = 61`). In the exercise this is
"block `i / BLOCK` is inside the grid": no step. No step here either; probes only. Placeholders:
`0 <= k < n`.

| Experiment | Verifier |
|---|---|
| probe `assert k / HOUR < n / HOUR;` | ✗ unknown |
| probe `assert n <= (n + HOUR - 1) / HOUR * HOUR;` | ✓ known |

### Worked combinations

**W1 · R1 + R2 + R3:** the members of `Evens(n) = set j | 0 <= j < n :: Twice(j)` (with
`Twice(j) = 2 * j`) are exactly the even numbers below `2 * n`. The `<==` direction is a forall
statement over the even `v` below `2 * n` (R3). Its body names the witness `j = v / 2` through the
term `Twice(v / 2)` (R1, R2). The `==>` direction needs no step.

| Experiment | Verifier |
|---|---|
| probe `assert v / 2 < n;` | ✓ known |
| off W1 `assert Twice(v / 2) == v;` | ✗ forall postcondition `ensures v in Evens(n)` |

The exercise is W1 with a pair for the witness, as in R3: a forall statement over `0 <= i < n`
whose body names the thread `(i / BLOCK, i % BLOCK)`.

## Traps

- **No witness, no membership.** Asserting that the pair is in range (`0 <= i / BLOCK < Grid(n)
  && 0 <= i % BLOCK < BLOCK`) is true and verifies, but the forall statement still fails: the
  verifier uses the pair only once the term `Gid(i / BLOCK, i % BLOCK)` appears (R1, R2).
- **A probe can pass because of a later line.** The verifier sees a lemma's whole body as one
  problem, so a term mentioned *after* a probe can still make it pass (`assert 125 in Day();` just
  above the R1 step does). That is why R1 probes `126`, whose pair is never named.
- **Name the terms of a comprehension.** `set b, t | … :: b * BLOCK + t` gives "Could not find a
  trigger", which the checker counts as an error. The spec names it `Gid(b, t)`, and your witness
  must be written with `Gid` too.
- **Do not state the set equation.** `Covered(n) == set i | 0 <= i < n` has the same trigger
  problem, which is why the spec says it member by member: `forall i :: i in Covered(n) <==> …`.
- **`by` is a keyword** (it parses as `assert … by`). Never name a block index `by`; the spec uses
  `b`.
- **No `{:induction false}` here.** The lemma has nothing to induct on; its empty body fails only
  because the witness is missing.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| show `v in set x, y \| R(x, y) :: F(x, y)` | `assert F(a, b) == v;` for a pair with `R(a, b)` | R1 |
| the pair for a flat index `k` | `(k / D, k % D)` for a constant `D`; bounds and `k == k / D * D + k % D` are known | R2 |
| prove membership for every `k` in a range | `forall k \| R(k) ensures k in S { assert F(…) == k; }` | R3 |
| the `==>` direction of `v in S <==> P(v)` | nothing: membership supplies the pair | R3 |
| number of blocks for `n` elements | `(n + BLOCK - 1) / BLOCK`; `i / BLOCK` below it for `i < n` is known | R4 |
| a CUDA global index | `Gid(b, t) = b * BLOCK + t`, `0 <= t < BLOCK` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
