# M262 · Differential-drive odometry from wrapping encoders: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u8`/`u16`/`i64`,
`Vec` and its view `v@`, `spec fn`, arithmetic in spec code on `int`. **New here:** a log of counter
readings modeled by a ghost sequence of true counts; a signed step from two wrapped readings (E147 is
the warm-up); a helper `fn` with ghost arguments; telescoping sums; two-sided bounds on a signed total.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M262` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the "last minus first" invariant (R4), or in the helper the window and the upper-half case (R2) |
| precondition not satisfied | a `requires` of the called `fn` is not known at the call | pass the matching ghost values (R3), or restate the model in the invariant (R6) |
| invariant not satisfied before loop | the invariant is false, or not known, at the first `i` | start the loop at 1 and know that the log is not empty (R4) |
| invariant not satisfied at end of loop body | invariant + body do not give the invariant for `i + 1` | the model restated (R6), so the step is known to be the true one |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave its type's range | a two-sided bound and the length bound in the invariant (R5); for two readings, `wrapping_sub` (R2) |
| note: while loop (or: function body check): not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus listed only the first failures of that loop (`while` also means a `for` loop) or function body, so the same mistake can show other errors when the body's lines are in another order | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes values it has no name for as `tmp%`, a cast as `clip(i64, …)`, and hex
literals in decimal: `65536` is `0x1_0000`, `32768` is `0x8000`.

---

## Part 1 · `integrate`

Statement: `samples[k]` holds the left and right wheel's 16-bit counter at control step `k`. Each
reading is the wheel's true count (`tl[k]`, `tr[k]`, ghost `int`s that never wrap) modulo
`0x1_0000`, and a wheel turns by less than `0x8000` ticks between two samples, in either direction
(the half-range window). Return the sum and the difference (right minus left) of the two wheels' net
counts `travel(t) = t.last() - t[0]`. The sum is twice the net distance of the robot's center
(forward positive, so driving back cancels it), and the difference is its heading change times the
wheel separation, both in ticks.

### The readings and the true counts

**R1 · a `forall` in `requires`, triggered by a reading `c[k]`** changes the **context**, but only at
the indices that appear. The guide's `meter(c, t)` says, for every `k`, that `c[k]` is `t[k]` modulo
`0x100` and that `t[k]` is close to `t[k - 1]`. The marked term `#[trigger] c[k]` decides when the
verifier uses it: reading `c[i]` in the code makes both facts known at `i`, the one about the ghost
`t` included. Placeholders: `c: &Vec<u8>`, `t: Seq<int>`, `1 <= i < c.len()`.

| Experiment | Verifier |
|---|---|
| off R1 `let x = c[i];` | ✗ postcondition `0 <= t[i as int] - t[i - 1] < 0x100` |
| probe `assert(x == t[i as int] % 0x100);` | ✓ known |
| probe `assert(x == t[i as int]);` | ✗ unknown |

**R2 · a signed step from two wrapped readings** changes the **context** in two moves.
`cur.wrapping_sub(prev)` has no overflow goal and gives the true difference modulo `0x100`, a value
in `0 .. 0x100`. Under the half-range window `-0x80 < tc - tp < 0x80`, a negative true difference
lands in the upper half `0x80 .. 0x100`, so subtracting `0x100` there gives the exact difference.
Placeholders: readings `prev, cur: u8` of true counts `tp, tc: int`.

| Experiment | Verifier |
|---|---|
| off R2 `-0x80 < tc - tp < 0x80,` | ✗ postcondition `d == tc - tp` |
| probe `let bad: u8 = cur - prev;` | ✗ overflow `let bad: u8 = cur - prev;` · ✘ `0 <= cur - prev` |
| probe `assert(cur as int - prev as int == tc - tp);` | ✗ unknown |
| probe `assert(u == (tc - tp) % 0x100);` | ✓ known |
| off R2 `d = d - 0x100;` | ✗ postcondition `d == tc - tp` |

At 16 bits the modulus is `0x1_0000` and the half range is `0x8000`.

### A helper with ghost arguments

**R3 · a call `f(x, Ghost(e))`** changes the **goal list**, then the **context**. First `f`'s
`requires`, with `e` for its ghost parameter, are goals at the call. Afterwards `f`'s `ensures` are
known, and nothing else from its body. A ghost argument is any spec expression, such as `t + 1` or
`s[i - 1]`, and costs nothing at run time. In the parameter list it is written
`Ghost(t): Ghost<int>`. Placeholders: `c: u32`, `t: int` with `c == 2 * t`.

| Experiment | Verifier |
|---|---|
| off R3 `ensures h == t,` | ✗ postcondition `r == t + 1` |
| probe `let bad = r3_halve(c + 2, Ghost(t));` | ✗ precondition `c == 2 * t` |

The failure for `off R3` is in the caller `r3_call`, not in the helper: without the `ensures`, the
caller knows nothing about the returned value.

### The loop

**R4 · a telescoping sum** changes the **goal list**. The loop adds the differences
`h[i] - h[i - 1]`, and their sum is the last entry seen minus the first. That is a closed form, so
the invariant needs no recursive sum. The loop starts at `i = 1`, so that `i - 1` is an index; the
last entry seen at the top of a pass is `h[i - 1]`. At `i = 1` the invariant reads `0 == h[0] - h[0]`,
and after the loop, at `i = h.len()`, it is the postcondition. Placeholders: `h: &Vec<u16>`, the
total `acc: i64`.

| Experiment | Verifier |
|---|---|
| off R4 `1 <= h.len(),` | ✗ invariant on entry `acc == h[i - 1] - h[0]` · ✗ postcondition `acc == h[h.len() - 1] - h[0]` |
| off R4 `acc == h[i - 1] - h[0],` | ✗ overflow `acc = acc + (h[i] as i64 - h[i - 1] as i64);` · ✗ postcondition `acc == h[h.len() - 1] - h[0]` |
| probe `assert(acc == h[i as int] - h[0]);` | ✓ known |

The probe stands after the addition: it is the invariant for the next `i`. Here the invariant also
bounds `acc`, because `h[i - 1]` and `h[0]` are `u16`. A ghost `int` has no such range (R5).

**R5 · a two-sided bound on a signed total** changes the **goal list**: it adds "the bound holds and
is kept", and in exchange the next `+` is safe. A signed total can leave `i64` at either end, so both
sides are needed. A literal times `i` is linear, so the verifier proves it without help. Take the
literal as the largest step, and restate the length bound, which caps `i`. Placeholders: `v: &Vec<i8>`
(steps in `-0x80 .. 0x80`) with `v.len() <= 1000`, the total `acc: i64`.

| Experiment | Verifier |
|---|---|
| off R5 `v.len() <= 1000,` | ✗ overflow `acc = acc + v[i] as i64;` |
| off R5 `-0x80 * i <= acc,` | ✗ overflow `acc = acc + v[i] as i64;` · ✗ postcondition `-0x80 * v.len() <= acc <= 0x80 * v.len()` |
| off R5 `acc <= 0x80 * i,` | ✗ overflow `acc = acc + v[i] as i64;` · ✗ postcondition `-0x80 * v.len() <= acc <= 0x80 * v.len()` |

**R6 · the model restated in the invariant** changes the **context** inside the loop. The function's
`requires` are not known there (loop isolation), so without this line the readings have no link to
the true counts. The predicate mentions nothing the loop changes, so it is kept with no work.
Placeholders: `c: &Vec<u8>`, `t: Seq<int>` with `meter(c@, t)`.

| Experiment | Verifier |
|---|---|
| off R6 `meter(c@, t),` | ✗ assertion `assert(x == t[i as int] % 0x100);` |

### Worked combination

**W1 · R1 + R4 + R5 + R6:** the total count of a meter that only counts up, over a log of 8-bit
readings. The step is one `wrapping_sub`, exact without a sign case because the true difference is in
`0 .. 0x100`. The total is a `u64`, so only an upper bound is needed. Placeholders: `c: &Vec<u8>`,
`t: Seq<int>`, the total `acc: u64`.

| Experiment | Verifier |
|---|---|
| off W1 `meter(c@, t),` | ✗ invariant maintained `acc == t[i - 1] - t[0]` |
| off W1 `acc == t[i - 1] - t[0],` | ✗ postcondition `acc == t.last() - t[0]` |
| off W1 `acc <= 0x100 * i,` | ✗ overflow `acc = acc + d as u64;` · ✘ `acc + clip(u64, d) < 18446744073709551616` |
| probe `assert(c[i as int] - c[i - 1] == t[i as int] - t[i - 1]);` | ✗ unknown |
| probe `assert(d == t[i as int] - t[i - 1]);` | ✓ known |
| probe `assert(acc == c[c.len() - 1] - c[0]);` | ✗ unknown |

The last probe is the exercise's point: the total is the difference of the true counts, not of the
last and first readings.

The exercise runs W1's loop for two wheels at once. Each wheel's step is signed (R2), so its total
needs a bound on both sides (R5), and a helper (R3) saves writing the signed step twice.

## Traps

- **Subtracting the first raw reading from the last is wrong** once a counter has wrapped (W1's last
  probe). `wrapping_sub` on those two readings does not help either: the window holds between
  neighbouring samples, not over the whole run, so the helper's `requires` fails there.
- **`cur - prev` on `u16` underflows** whenever the wheel turned backwards or the counter wrapped
  forwards. Use `wrapping_sub` (R2).
- **C code writes `(int16_t)(cur - prev)`.** In Verus `u as i16` of a `u >= 0x8000` has an unknown
  value. Test the upper half and subtract `0x1_0000` in `i64` (R2).
- **Start the loop at 1.** From 0, `samples[i - 1]` underflows its index and the "last minus first"
  invariant fails before the loop (R4).
- **`requires` are forgotten inside loops.** Both the model (R6) and the length bound (R5) must be
  restated.
- **"Last minus first" does not bound the total.** The true counts are unbounded `int`s, so the
  overflow checks need the bound of R5 as well.
- **A `Seq` index is an `int`.** `tl[i - 1]` is fine, since `i - 1` in spec code is an `int`, but a
  bare `i` is a `usize` (rustc error E0308): write `tl[i as int]`, also inside `Ghost(…)`.
- **Match each reading with its own true count:** `samples[i].1` goes with `tr[i as int]`. Every mix-up
  gives "precondition not satisfied" at the helper call, sometimes after another error. Readings of the
  wrong wheel give only that one. Both true counts from the wrong wheel also give "invariant not
  satisfied at end of loop body" on that total's "last minus first" invariant. One wrong true count
  also gives "possible arithmetic underflow/overflow" on the addition. Fix the call first.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a model `forall` at index `i` | read the element it is triggered by: `let x = c[i];` | R1 |
| a difference that wraps instead of underflowing | `let u = cur.wrapping_sub(prev);` | R2 |
| the signed step of a w-bit counter | window `-2^(w-1) < tc - tp < 2^(w-1)`; `u`, minus `2^w` when `u >= 2^(w-1)` | R2 |
| 2^16 / 2^15 | `0x1_0000` / `0x8000` | R2 |
| a ghost parameter, and its argument | `Ghost(t): Ghost<int>`, `f(x, Ghost(s[i - 1]))` | R3 |
| a sum of successive differences | `for i in 1..n invariant acc == h[i - 1] - h[0]` | R4 |
| a signed total cannot overflow | `invariant n <= N, -K * i <= acc <= K * i` | R5 |
| a `requires` fact inside the loop | restate it in the invariant | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
