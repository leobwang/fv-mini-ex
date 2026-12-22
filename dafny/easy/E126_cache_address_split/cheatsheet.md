# E126 · Cache address split: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method, function or lemma
**Rn** there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions and methods with `requires`/`ensures`, assignments, integer
arithmetic. **New here:** Dafny's `/` and `%` on `nat`, a field in the middle of a number
(`x / m % n`), a function with a named result and an `ensures`, and the address model that this
topic's cache problems share: a byte address is a `nat`, the cache geometry is fixed top-level
`const`s, and an address splits into **tag**, **index** and **offset**.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E126` checks that. To try a SKELETON
checkpoint, edit a copy of `problem.dfy` and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, pointing at a function body (+ related location: its `ensures`) | the body does not meet that `ensures` for every `a` | here: the body is not bounded; finish it with `% n` (R2, R3) |
| a postcondition could not be proved on this return path, pointing at `{}` of `Recompose` (+ related location: its `ensures`) | the three fields, put back together, do not give `a` for some `a` | find the field that is wrong; the probes of R1 and R2 show each field's formula |
| assertion might not hold | the asserted fact is not known there (or is false) | the step that would supply it |
| first argument to & must be of a bitvector type (instead got nat), type of >> must be a bitvector type (instead got int) | bit operations exist only on `bv` types, not on `nat` | `%` for a mask, `/` for a shift (Traps) |

---

## Part 1 · `Offset`

Statement: a cache stores memory in **lines** of `LINE = 64` consecutive bytes. Line `k` holds the
addresses `k * LINE .. k * LINE + LINE - 1`, so every byte address `a: nat` lies in exactly one
line. `Offset(a)` is the byte's position inside its line, `0 .. LINE - 1`. Later problems of this
topic declare the geometry `const`s again in the same style: one top-level `const` per hardware
parameter, typed `nat`.

### Division and remainder

**R1 · `x / m` and `x % m` with a constant `m > 0`** change the **context**: for every `x: nat`,
`0 <= x % m < m` and `x == x / m * m + x % m`, with no step. So `x % m` is the low part (the
seconds past the last whole minute, the byte inside its line) and `x / m` the rest (the whole
minutes, the line number). A `const`'s value is known everywhere, so `m > 0` needs no step either.
Placeholders: the guide's stopwatch reading `t: nat` in seconds, `const MIN: nat := 60` seconds
per minute and `const HOUR: nat := 60` minutes per hour (`t = 3725` shows as 1:02:05), in the
lemma `R1_divmod(t)`.

| Experiment | Verifier |
|---|---|
| probe `assert 3725 / MIN == 62 && 3725 % MIN == 5;` | ✓ known |
| probe `assert 0 <= t % MIN < MIN;` | ✓ known |
| probe `assert t == t / MIN * MIN + t % MIN;` | ✓ known |
| probe `assert t / MIN < HOUR;` | ✗ unknown |

The last probe is the gap R2 closes: the whole minutes are not bounded by anything (`t = 3725`
gives 62). `Offset` is R1's low part with `LINE` for `MIN`: one expression, and its `ensures`
holds with no step.

## Part 2 · `Index`

Statement: the cache has `SETS = 64` **sets**, and line `k` may live only in set `k % SETS`.
`Index(a)` is the set of `a`'s line, `0 .. SETS - 1`. Neighbouring lines go to neighbouring
sets, and lines `LINE * SETS` bytes apart share a set.

### A field in the middle

**R2 · `x / m % n`** changes the **context**: `x / m` drops the low part, and `% n` then keeps
the low part of what is left, so `0 <= x / m % n < n`. `/` and `%` have the same precedence and
group left to right, so `x / m % n` is `(x / m) % n`. Dividing twice is dividing once by the
product: `x / m / n == x / (m * n)`. Placeholders: `t: nat`, and `R2_shownMinutes(t)`, the minutes
the stopwatch shows (`0 .. 59`), computed in two assignments.

| Experiment | Verifier |
|---|---|
| probe `assert m < HOUR;` | ✗ unknown |
| off R2 `m := m % HOUR;` | ✗ postcondition `ensures m < HOUR` |
| probe `assert m == t / MIN % HOUR;` | ✓ known |
| probe `assert t / MIN / HOUR == t / (MIN * HOUR);` | ✓ known |
| probe `assert t / MIN / HOUR == t / 3600;` | ✓ known |

The first probe sits after `m := t / MIN;`: the whole minutes, still unbounded (R1's last probe).
The step keeps their low part. The last two probes are about the field above the minutes: the
whole hours, two ways.

### What a function's ensures asks

**R3 · a function with a named result and an `ensures`**,
`function F(x: nat): (r: nat) ensures P(r) { e }`, changes the **goal list**: the body `e` must
satisfy `P` for every `x` (the name `r` stands for `e`), and every use `F(t)` then knows `P`. The
body is also known at every use, so a fact about `F(t)` that follows from `e` needs no `ensures`.
Placeholders: `R3_wholeMinutes(t)`, the whole minutes `t / MIN`, with its `ensures` as a probe,
and the lemma `R3_use(t)`.

| Experiment | Verifier |
|---|---|
| probe `ensures w < HOUR` | ✗ postcondition `ensures w < HOUR` |
| probe `assert R3_wholeMinutes(t) * MIN <= t;` | ✓ known |
| probe `assert R3_wholeMinutes(t) < HOUR;` | ✗ unknown |

The first probe is the error `Index` gives when its body stops at the line number: "a
postcondition could not be proved on this return path", pointing at the body, with the
`ensures` as related location. The second shows the body known at a use with no `ensures`. The
third: a bound that the body does not give is not known at a use either.

## Part 3 · `Tag`

Statement: `Tag(a)` is everything above offset and index. Two addresses in the same set differ
in their line exactly when they differ in their tag, so the tag is what the cache stores beside
each line and compares on a lookup. It has no bound: addresses are unbounded `nat`s. `Recompose`
checks all three functions at once: `Tag(a) * (LINE * SETS) + Index(a) * LINE + Offset(a) == a`.
With the two range `ensures`, only one choice of the three bodies passes it.

### Worked combination

**W1 · R1 + R3:** a stopwatch reading as two fields, the whole minutes `W1_mins(t)` and the
seconds past them `W1_secs(t)`, with an `ensures` bounding the seconds only. Put back together,
they give `t` again, with no step: that is R1. The minutes, the top field, have no `%` and so no
bound of their own: they are below `HOUR` only when the reading is below one hour.

| Experiment | Verifier |
|---|---|
| off W1 `requires t < MIN * HOUR` | ✗ postcondition `ensures W1_mins(t) < HOUR` |
| probe `assert W1_mins(725) == 12 && W1_secs(725) == 5;` | ✓ known |

`Tag` is a top field like `W1_mins`: no `%`, and its signature has no range `ensures`. The
exercise has three fields where W1 has two, with `Index` in the middle (R2).

## Traps

- **The index is a field of the line number, not of the address.** `a % SETS` is below `SETS`, so
  `Index`'s `ensures` holds, but it takes the low bits of the address (here the offset again,
  as `SETS == LINE`): `Recompose` fails ("a postcondition could not be proved on this return
  path", related location its `ensures`).
- **The line number alone is not an index.** `Index(a) = a / LINE` gives "a postcondition could
  not be proved on this return path" on `ensures i < SETS`: the line number grows with `a`
  (R1's last probe, R3's first). Finish it with `% SETS` (R2).
- **The tag divides by both sizes.** `Tag(a) = a / SETS` (or `a / LINE`) leaves the index bits in
  the tag, and `Recompose` fails. `a / (LINE * SETS)` and `a / LINE / SETS` are equal (R2's
  probes); either passes.
- **No bit operations on `nat`.** Hardware takes the fields as bits: `a & 63`, `a >> 6`. In Dafny,
  `a & 63` is rejected before verification ("first argument to & must be of a bitvector type
  (instead got nat)"), and so is `a >> 12` ("type of >> must be a bitvector type (instead got
  int)"). With power-of-two sizes, `% 64` is the mask and `/ 64` the shift: the same fields.
- **`Recompose` is frozen with an empty body.** It is the test of your three bodies; there is
  nothing to write in it. If it fails, one of the bodies is wrong.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fixed hardware parameter | `const LINE: nat := 64` (its value is known everywhere) | R1 |
| the low part of `x`, `0 .. m - 1` | `x % m` | R1 |
| the rest of `x` above it | `x / m` (`x == x / m * m + x % m`) | R1 |
| a field in the middle, `0 .. n - 1` | `x / m % n`, which is `(x / m) % n` | R2 |
| divide by two sizes in a row | `x / m / n`, equal to `x / (m * n)` | R2 |
| a function whose result is bounded | `function F(x: nat): (r: nat) ensures r < n { … }` | R3 |
| a top field (unbounded) | `x / (m * n)`, with no `%` and no range `ensures` | W1 |
| offset, index, tag of address `a` | low digit base `LINE`, next digit base `SETS`, the rest | |
| a bit mask or shift on a `nat` | `% 2^k` for `& (2^k - 1)`, `/ 2^k` for `>> k` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
