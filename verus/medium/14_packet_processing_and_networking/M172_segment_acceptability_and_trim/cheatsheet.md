# M172 · Segment acceptability and trim: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u16`/`u32`, `spec fn`, `if` expressions,
tuples, spec `%` (always in `0 .. m` for a positive `m`, also for a negative left side).
**New here:** `wrapping_sub` as a distance around a circle, taken in both directions;
`wrapping_add` on a distance; a minimum written as an `if`; a `requires` bound that keeps a run
within one lap; a `forall` postcondition with `#[trigger]` that the verifier proves on its own.

**Terms.** TCP numbers every byte it sends with a 32-bit *sequence number* that wraps from
`0xFFFF_FFFF` to `0`, so numbers live on a circle of `2^32` (`0x1_0000_0000`) points. The receiver
expects byte `rcv_nxt` next (RFC 9293's RCV.NXT) and accepts `wnd` bytes from there, its *receive
window* (RCV.WND). An arriving *segment* carries `len` bytes (SEG.LEN) whose first is numbered `seq`
(SEG.SEQ). The *offset* of a byte numbered `s` is `(s - rn) mod 2^32`, its distance forward from
`rn`; the byte is in the window when its offset is below `w`, which is `in_wnd(rn, w, s)`.
RFC 9293 §3.10.7.4 accepts a segment by a four-case table on `len == 0` and `wnd == 0`, testing only
its first and last bytes: that is `acceptable`. *Trimming* keeps only the bytes inside the window:
the receiver skips `skip` bytes and keeps the next `keep`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M172` checks that.
To try a step of the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return, what the verifier knows does not imply that clause | in this exercise, usually wrong code: a missing case (W1) or a missing cap (R3) |
| possible arithmetic underflow/overflow | an exec `+ -` may leave its type's range | `wrapping_sub`/`wrapping_add` where wrapping is meant (R1, R2); a test before `len - x` (R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes a parameter `x` as `old(x)` (its value at the start), hex literals in
decimal (`65536` is `0x1_0000`, `4294967296` is `0x1_0000_0000`), a cast `x as u16` as `clip(u16, x)`
and an operand computed earlier as `tmp%`. A failed `forall` clause first binds each operand to a
`tmp%%` (`let tmp%% = r.1 in let tmp%% = k in …`), so `tmp%% <= tmp%% && tmp%% < tmp%%` is
`r.1 <= k < r.1 + r.2`. `==` between two `bool`s is `<==>`, and the tree splits it into its two
directions: the `✘` direction says whether a byte is kept that should not be, or the other way round.

---

## Part 1 · `check_segment`

Statement: return `(ok, skip, keep)`. `ok` is RFC 9293's four-case acceptability test; bytes
`skip .. skip + keep - 1` of the segment are exactly the ones in the receive window. `wnd` and `len`
are below `2^30`.

### Distances around the circle

**R1 · `x.wrapping_sub(y)`** changes the **context**: for `u16` the result is `(x - y) % 0x1_0000`,
the distance from `y` forward to `x` on the clock. Swapping the operands gives the distance the other
way round; the two add up to one lap, `0x1_0000`, except when `x == y`, where both are `0`. Neither
adds an overflow goal. The function returns a tuple `(f, g)`, and its `ensures` names the parts
`r.0`, `r.1`. In the exercise, `seq.wrapping_sub(rcv_nxt)` is how far the segment starts past
`rcv_nxt`, and `rcv_nxt.wrapping_sub(seq)` how far it starts before it. Placeholders: `a b: u16`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u16 = b - a;` | ✗ overflow `let bad: u16 = b - a;` · ✘ `0 <= b - a` |
| off R1 `f = b.wrapping_sub(a);` | ✗ postcondition `r.0 == (b - a) % 0x1_0000` · ✘ `r.0 == (old(b) - old(a)) % 65536` |
| off R1 `g = a.wrapping_sub(b);` | ✗ postcondition `r.1 == (a - b) % 0x1_0000` · ✘ `r.1 == (old(a) - old(b)) % 65536` |
| probe `assert(f + g == 0x1_0000);` | ✗ unknown |
| probe `assert(a != b ==> f + g == 0x1_0000);` | ✓ known |

The failing probe is the case `a == b`: there no distance is a full lap.

**R2 · `d.wrapping_add(m)`** changes the **context**: the result is `(d + m) % 0x1_0000`, with no
overflow goal. Applied to a distance `d == (b - a) % 0x1_0000` it is `(b + m - a) % 0x1_0000`; the
verifier merges the two reductions by itself. With `m = n - 1` it is the offset of the last of `n`
ticks, and the exec `n - 1` has its own underflow goal, so it needs `n > 0`. In the exercise this is
the last byte's offset, `d.wrapping_add(len - 1)`, inside the branch where `len == 0` is ruled out.
Placeholders: `a b n: u16`.

| Experiment | Verifier |
|---|---|
| off R2 `n > 0,` | ✗ overflow `e = d.wrapping_add(n - 1);` · ✘ `0 <= n - 1` |
| probe `e = d + (n - 1);` | ✗ overflow `e = d + (n - 1);` · ✘ `tmp% + clip(u16, n - 1) < 65536` |
| off R2 `e = d.wrapping_add(n - 1);` | ✗ postcondition `e == (b + n - 1 - a) % 0x1_0000` |

### Capping a count

**R3 · a minimum written as an `if`** changes the **context**: after
`let mut m = x; if y < m { m = y; }` the verifier knows, branch by branch, `m <= x`, `m <= y` and that
`m` is one of the two. In an expression the same is `if y < x { y } else { x }`. In the exercise both
trim cases end in one: keep at most `len` bytes (the segment's size) and at most what the window has
room for. Placeholders: `x y: u16`.

| Experiment | Verifier |
|---|---|
| off R3 `if y < m { m = y; }` | ✗ postcondition `m <= y` · ✘ `m <= old(y)` |

### One lap at most

**R4 · a bound in `requires`** changes the **context** of a mod-`2^16` fact. A run of `n` ticks that
starts at `x` reads `x + k` at tick `k`, unreduced, only while `x + k` stays below one lap;
`x + n <= 0x1_0000` says so for every `k < n` at once. The `ensures` is a `forall` over `k` with
`#[trigger]` on the spec fn call: the verifier proves it for an arbitrary `k` with no proof code, and
a caller gets the instance at each `k` where `tick(x, k)` appears. In the exercise the frozen
`wnd, len < 2^30` play this part: every offset `d + k` or `k - behind` that matters stays within one
lap, so each trim case wraps once at most and the `forall` postcondition needs no assert.
Placeholders: `x n: u16`, the guide's `tick(x, k) = (x + k) % 0x1_0000`.

| Experiment | Verifier |
|---|---|
| off R4 `x + n <= 0x1_0000,` | ✗ postcondition `forall\|k: int\| 0 <= k < n ==> #[trigger] tick(x as int, k) == x + k` |
| probe `assert(tick(x as int, n as int) == x + n);` | ✗ unknown |

The probe asks one tick past the run: `x + n` may be exactly one lap, where the clock reads `0`. The
boundary is part of the fact (`k < n`, not `k <= n`).

### Worked combination

**W1 · R1 + R3:** the clock reads `x`; over the next `n` ticks, from which tick on has it passed zero
(reads less than `x`)? It reaches `0` after `0x1_0000 - x` ticks, the wrapping distance
`0u16.wrapping_sub(x)` (R1), capped at `n` when zero comes later (R3). The guard `x > 0` matters:
for `x == 0` the wrapping distance is `0`, not a full lap, and the clock never reads less than `0`.

| Experiment | Verifier |
|---|---|
| off W1 `if x > 0 && t < n { r = t; }` | ✗ postcondition `forall\|k: int\| 0 <= k < n ==> (r <= k <==> #[trigger] tick(x as int, k) < x)` · ✘ `(r <= k) == (tick(old(x), k) < old(x))` · ✘ `r <= k` |
| probe `if t < n { r = t; }` | ✗ postcondition `forall\|k: int\| 0 <= k < n ==> (r <= k <==> #[trigger] tick(x as int, k) < x)` · ✘ `tick(old(x), k) < old(x)` |

The two trees fail in opposite directions. Without the step `r` stays `n`, so ticks past zero are not
counted (`✘ r <= k`); the guard-less probe sets `r = 0` for `x == 0`, so ticks that never pass zero
are counted (`✘ tick(old(x), k) < old(x)`).

The exercise's second trim case is W1 with `rcv_nxt` for zero: `behind`, the distance from `seq`
forward to `rcv_nxt`, is where the window's bytes begin. W1's guard `x > 0` has no twin there: the
case `d < wnd` comes first, so a segment starting exactly at `rcv_nxt` (distance `0`) reaches the
second case only when `wnd == 0`, and then the cap at `wnd` keeps nothing anyway.

## Traps

- **`seq < rcv_nxt` says nothing on a circle.** Across the wrap, `0xFFFF_FFF0` is 16 bytes *before*
  `0`. Compare offsets: `seq.wrapping_sub(rcv_nxt) < wnd` (R1).
- **A segment can start before `rcv_nxt`.** An old retransmission overlapping new data has
  `d >= wnd` and still carries window bytes from `behind` on (W1). Keeping nothing there fails the
  `forall` clause.
- **`len - behind` underflows** unless `behind < len` is tested first; the same for `len - 1` when
  `len == 0` is not ruled out (R2).
- **`d + (len - 1)` overflows `u32`:** `d` can be almost `2^32`. The last byte's offset wraps too:
  `d.wrapping_add(len - 1)` (R2).
- **Two caps, one per case.** Starting inside, keep at most `len`, or `r.1 + r.2 <= len` fails;
  starting before, keep at most `wnd`, or the `forall` clause fails (R3).
- **`ok` is not `keep > 0`.** RFC 9293 tests only the first and the last byte. A segment that starts
  before the window and ends after it has window bytes in the middle (`keep > 0`) and is still not
  acceptable, and the r.0 clause fails if `ok` is computed from `keep`. Follow the four cases of
  `acceptable` literally.
- **The zero window is its own case.** With `wnd == 0` nothing is in the window, yet a zero-length
  segment at exactly `rcv_nxt` (a pure ACK) is acceptable: only there is `seq == rcv_nxt` the test,
  and `d < wnd` would refuse it. For a segment with data the RFC row "zero window: not acceptable"
  needs no code of its own: `in_wnd(_, 0, _)` is always false, so the first/last-byte test already
  gives `false`. The solution keeps that `wnd == 0` branch only to mirror the RFC table.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| how far `s` is past `rn` on the 2^32 circle | `let d = s.wrapping_sub(rn);` | R1 |
| how far `s` is before `rn` | `let behind = rn.wrapping_sub(s);` | R1 |
| the last byte's offset, `len > 0` known | `d.wrapping_add(len - 1)` | R2 |
| byte in the window | `offset < wnd` | R1 |
| the smaller of two counts | `if y < x { y } else { x }` | R3 |
| return three values | `-> (r: (bool, u32, u32))`, body ends in `(ok, skip, keep)`, ensures use `r.0`, `r.1`, `r.2` | R1 |
| why no assert is needed for the `forall` | `requires` bounds keep each case within one lap | R4 |
| bytes in the window, starting before `rn` | skip `behind`, keep the smaller of `len - behind` and `wnd` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
