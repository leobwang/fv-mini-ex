# M230 · Triton grouped tile ordering covers a ragged output once: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with `returns`, `requires`/`ensures`, lemmas and lemma calls,
`/` and `%` on `int`, `if … then … else` expressions. **New here:** the Triton grouped program
ordering and its masked store, `opaque` functions and `reveal`, a lemma call that runs a division
backwards when the divisor is not a constant, a divisor picked by a `min` (the ragged last group),
the `forall` statement that lifts a per-pair lemma, and what a caller knows after a method call.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M230` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (related location: `PidM(pid) == m` or `PidN(pid) == n`) | with PidM and PidN still opaque, the verifier knows nothing about them; after the reveal, the pid you return computes another tile | `reveal PidM(), PidN();` (R1); otherwise check the formula on a literal tile |
| Verification out of resource (on TileToPid, or the guide's R2_key) | the verifier gave up on a division whose divisor is not a constant (or on a nonlinear bound such as `n * gs < …`) | a DivModUnique call for that division (R2) |
| a precondition for this call could not be proved (related location: `0 <= r < d` of DivModUnique, `0 <= b < w` of Unpack) | a remainder you passed is not known to be below the divisor, or the divisor is not known to be positive | the range fact it follows from, e.g. `m < PM` for the short group (R3) |
| a precondition for this call could not be proved (related location: TileToPid's `requires`) | the arguments are not a tile: pass `r / TILE`, not `r` | divide by TILE first |
| a postcondition could not be proved on this return path (related location: the `forall … ==> p == pid …`) | the verifier cannot compare an arbitrary other writer with yours | a forall statement around OneProgramPerTile (R4, W1) |

---

## Part 1 · `TileToPid`

Statement: return the program `pid` that computes tile `(m, n)`, where `0 <= m < PM` and
`0 <= n < PN`: `0 <= pid < PM * PN`, `PidM(pid) == m` and `PidN(pid) == n`.

The Triton matmul tutorial deals programs out in **groups** of `GM = 4` tile rows (its
`GROUP_SIZE_M`), so that programs running at the same time reuse the same rows of A in the L2
cache. A group holds `GM * PN = 28` programs. Group `GroupId(pid) = pid / (GM * PN)` starts at tile
row `FirstM(pid) = 4 * GroupId(pid)` and has `GSize(pid) = min(PM - FirstM(pid), GM)` rows. With
`PM = 10` the groups have 4, 4 and 2 rows: the last group is **ragged**. Inside a group, program
offset `j = pid % 28` computes tile row `FirstM(pid) + j % GSize(pid)` and tile column
`j / GSize(pid)`: consecutive programs go down a tile column of the group, then on to the next
column. For example pid 56 computes tile (8, 0), 57 computes (9, 0), 58 computes (8, 1).

### Opaque functions

**R1 · `reveal Floor();`** changes the **context**. An `opaque function` is a black box: the
verifier knows its signature and nothing about its body, not even on literals. After
`reveal Floor();` the body is known on every path below it, and the verifier computes `Floor` on
numbers. Each opaque function needs its own reveal. In the exercise `PidM` and `PidN` are opaque
because they divide by `GSize(pid)`, which is not a constant: the automatic search on them is
slow and unpredictable, so you reveal them where you do the arithmetic. Revealing them is also how
you probe the ordering on literal pids (`assert PidM(57) == 9;`). Placeholders: the hotel's
`Floor(k, w) = k / w` and `Door(k, w) = k % w` (w rooms per floor).

| Experiment | Verifier |
|---|---|
| probe `assert Floor(19, 8) == 2;` | ✗ unknown |
| off R1 `reveal Floor();` | ✗ postcondition `ensures Floor(19, 8) == 2` |
| probe `assert Floor(27, 8) == 3;` | ✓ known |
| probe `assert Door(19, 8) == 3;` | ✗ unknown |

### Running a division backwards

**R2 · `Unpack(k, w, a, b);` (a round-trip lemma call)** changes the **context**: it adds
`k / w == a` and `k % w == b`. The inverse of `k ↦ (k / w, k % w)` is `(a, b) ↦ a * w + b`. With a
constant divisor the verifier checks that round trip by itself. With a divisor that is not a
constant it searches until it runs out of resource. The lemma states the fact once, for any
positive divisor; the call instantiates it. Its `requires` become goals at the call: the divisor
is positive and the remainder is below it. In the exercise `DivModUnique(x, d, q, r)` is the same
lemma, and `PidM`/`PidN` divide twice, by `GM * PN` and then by `GSize(pid)`. Call it for each
division: quotient `g` and remainder `j` for the first, quotient `n` and remainder "m's row in the
group" for the second. In the exercise `gs` is only ever 4 or 2, so without the calls the
verifier sometimes inverts the divisions by itself, depending on how `pid` is written and on the
solver's random choices; a split on the group (`m < 4`, `m < 8`, else) makes every divisor a
literal and also verifies, with the same caveat. The calls make it pass reliably. Placeholders:
`f d w: int` with `0 < w`, `0 <= d < w`.

| Experiment | Verifier |
|---|---|
| probe `assert k / w == f;` | ✗ unknown |
| off R2 `Unpack(k, w, f, d);` | ✗ out of resource `method R2_key(f: int, d: int, w: int) returns (k: int)` |
| probe `assert k % w == d;` | ✓ known |

The first probe sits before the call. It does not fail quickly: the verifier runs out of resource
on it, the same failure as the missing step.

### A ragged last group

**R3 · a divisor picked by a `min` (`Height(z)`)** changes the **goal** of the round-trip call:
`0 <= b < w` must hold with `w` the band's own height, not the full one. On the guide's locker wall
(6 high, bands of 4) band 1 has only 2 levels. The level inside a band is always below `BAND`
(second probe), but in the short band that is not enough: what keeps it below `Height(z) = 2` is
the end of the wall, `lv < TALL`. Without that bound the call's `requires` fails. In the exercise
the same holds for the last group: `m % GM` is below `gs = 2` only because `m < PM`, and
`TileToPid`'s `requires` gives you that. Write `gs` as an if-expression, the way `GSize` is
written. Placeholders: `TALL = 6`, `BAND = 4`, `Height(z) = min(TALL - z * BAND, BAND)`,
band `z`, level `lv`, column `col`.

| Experiment | Verifier |
|---|---|
| off R3 `requires lv < TALL` | ✗ precondition `Unpack(j, Height(z), col, lv - z * BAND);` · ✗ precondition `Unpack(j, Height(z), col, lv - z * BAND);` |
| probe `assert Height(1) == 2;` | ✓ known |
| probe `assert 0 <= lv - z * BAND < BAND;` | ✓ known |

The two errors are the two parts of Unpack's `requires`: without `lv < TALL`, band `z` could lie
above the wall (so `Height(z)` is not positive), and the level could be 2 or 3 in the short band.

## Part 2 · `WriterOf`

Statement: for `C[r][c]` inside `C` (`0 <= r < M`, `0 <= c < N`), return the program `pid` and
the tile element `(ty, tx)` whose masked store writes it, `Writes(pid, ty, tx, r, c)`, and show
that every store writing `C[r][c]` is that one. `OneProgramPerTile` is given: two programs that
compute the same tile are the same program. Element `(ty, tx)` is found by dividing by the
constant `TILE`, which needs no step.

### From one pair to all pairs

**R4 · `forall k1, k2 | P(k1, k2) ensures Q(k1, k2) { L(k1, k2); }`** changes the **context**. A
lemma call gives its fact for ONE pair of arguments. The `forall` statement proves `Q` for an
arbitrary pair (the body runs once, on fresh `k1` and `k2`), and afterwards
`forall k1, k2 :: P(k1, k2) ==> Q(k1, k2)` is known. "No other store writes `C[r][c]`" talks about
an arbitrary other writer `(p, y, x)`, which no single call can name, so the exercise needs this
form. Placeholders: `w: int` with `w > 0`, the given lemma `SameRoom` as `L`.

| Experiment | Verifier |
|---|---|
| off R4 `forall k1, k2 \| Floor(k1, w) == Floor(k2, w) && Door(k1, w) == Door(k2, w) ensures k1 == k2 { SameRoom(k1, k2, w); }` | ✗ postcondition `ensures forall k1, k2 :: Floor(k1, w) == Floor(k2, w) && Door(k1, w) == Door(k2, w) ==> k1 == k2` |

### Worked combination

**W1 · a method call + R4:** the key for door `d` on floor `f`, and no other key opens that door.
After `k := R2_key(f, d, w);` the verifier knows R2_key's `ensures` about `k` and nothing from its
body: the first probe is known, the second is not. Those `ensures` give the first postcondition.
The second needs every other key `k2`, so a forall statement over `k2` calls `SameRoom` (R4). The
exercise has the same shape: call `TileToPid` on the tile of `C[r][c]`, then a forall statement
over the other writers `(p, y, x)` that calls `OneProgramPerTile(p, pid)`. That `y` and `x` match
follows by itself.

| Experiment | Verifier |
|---|---|
| probe `assert Floor(k, w) == f;` | ✓ known |
| probe `assert k == f * w + d;` | ✗ unknown |
| off W1 `forall k2 \| Opens(k2, f, d, w) ensures k2 == k { SameRoom(k2, k, w); }` | ✗ postcondition `ensures forall k2 :: Opens(k2, f, d, w) ==> k2 == k` |

## Traps

- **The last group has 2 rows, not 4.** Dividing by `GM` everywhere is right for tile rows 0-7
  and wrong for rows 8 and 9: tile (9, 1) would get pid 61, and program 61 computes tile (9, 2).
  The verifier reports it on `pid < PM * PN` and `PidN(pid) == n`.
- **Down the columns, not across the rows.** Inside a group consecutive programs change the tile
  row first, so the offset is `n * gs + (m's row in the group)`, not `(m's row) * PN + n`.
  Probe a few literal pids after `reveal PidM(), PidN();` if unsure (pids 56, 57, 58 compute
  tiles (8, 0), (9, 0), (8, 1)).
- **A correct formula can still run out of resource.** Without DivModUnique the verifier must
  invert two divisions and bound the nonlinear `n * gs` on its own. On the solution's formula
  (with `var j`) it runs out of resource. Written as one expression, or split on the group so
  that every divisor is a literal, it passes or runs out of resource depending on the solver's
  random choices. The two calls (R2) make the proof pass reliably whichever way you write `pid`;
  either call alone is enough on the default settings.
- **Opaque means nothing is known.** Without `reveal PidM(), PidN();` the verifier cannot even
  evaluate `PidM(57)`. Reveal both where you need their bodies (in TileToPid). WriterOf needs no
  reveal: TileToPid's `ensures` and OneProgramPerTile speak about PidM and PidN as black boxes.
- **One call is one pair.** `OneProgramPerTile(0, pid);` in WriterOf leaves the "no other writer"
  postcondition unproved (and both parts of its own `requires` fail): the other writer is
  arbitrary, so the call goes inside a forall statement (R4).
- **The given lemmas are frozen.** `MulAtLeast`, `DivModUnique` and `OneProgramPerTile` sit in a
  spec region with their proofs. Call them; do not edit them.
- **Exactly once is what makes the order irrelevant.** The kernel has no shared memory and no
  barrier. Each element of C has one writer, so the programs can run in any order and C ends the
  same. This is background: the spec states only the single writer, not the order claim.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use the body of an opaque function | `reveal PidM(), PidN();` | R1 |
| see the ordering on numbers | after the reveal, `assert PidM(57) == 9;` | R1 |
| undo `x / d` and `x % d` when `d` is not a constant | `DivModUnique(x, d, q, r);` with `x == q * d + r`, `0 <= r < d` | R2 |
| a group size that is a min | `var gs := if PM - g * GM < GM then PM - g * GM else GM;` | R3 |
| the remainder bound in the short group | follows from `m < PM`; the call's `requires` checks it | R3 |
| tile and element of `C[r][c]` | `(r / TILE, c / TILE)` and `(r % TILE, c % TILE)`, no step | |
| use a method's result | `pid := TileToPid(…);` then its `ensures` are known, not its body | W1 |
| "no other writer" from a per-pair lemma | `forall p, y, x \| Writes(p, y, x, r, c) ensures … { OneProgramPerTile(p, pid); }` | R4, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
