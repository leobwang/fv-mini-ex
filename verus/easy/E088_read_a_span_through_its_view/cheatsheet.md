# E088 · Read a struct through its view: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u16`/`u32`/`u64`, arithmetic in spec
code on `int`. E005 (*Saturating add*): comparing without forming a sum that may overflow. E030
(*Division with remainder*): tuples `(a, b)` and their components `.0`, `.1`. E036 (*Interval
intersection*): `impl` blocks and `&self` methods. **New here:** a struct's abstract value through
`impl View` (`type V`, `closed spec fn view`, `self@`), with a tuple as the view; guarding a
subtraction with the test before it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E088` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the value returned is not the one the clause describes, once the view is unfolded into the fields | compute what the view's body says (R1) |
| possible arithmetic underflow/overflow, ✘ `… < 18446744073709551616` | an exec `+` may exceed the type's maximum (here `u64::MAX`) | do not form the sum: move a term across the comparison (R2) |
| possible arithmetic underflow/overflow, ✘ `0 <= x - …` | an exec `-` on an unsigned type may go below 0 | test `… <= x` first, by `&&` or an early return (R3) |
| assertion failed | the asserted fact is not known at that point | the step that would supply it |
| error[E0308]: mismatched types, expected `u64`, found `int` (or "… 'int' can only be used in ghost code") | exec code used a spec value such as `self@.1` | compute from the fields instead (Traps) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed check split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `self@` as `self.view()` (and `old(self).view()` for the `self` a method
was called with), and writes hex and `u64::MAX + 1` in decimal: `18446744073709551616` is `2^64`,
`4294967296` is `2^32`.

---

## Part 1 · `contains`

Statement: a `Span { start, len }` with `u64` fields stands for the half-open range of integers
`[start, start + len)`. Its view `self@` is the pair `(start, start + len)` as `int`s: `self@.0` is
the first point and `self@.1` one past the last. `contains(x)` returns `true` exactly when
`self@.0 <= x < self@.1`. There is no precondition and no invariant, so `start + len` may be
larger than `u64::MAX` (`2^64 - 1`).

### The view

**R1 · `impl View for T { type V = …; closed spec fn view(&self) -> V { … } }`** changes the
**context**. `type V` is the type of the abstract value; `self@` is shorthand for `self.view()`. In
the module that declares the view, the body of a `closed` view is known (`closed` hides it only from
other modules), so a contract on `self@` is a fact about the fields. With a tuple view, `self@.0`
and `self@.1` are its components. The view is spec code: a sum in its body is a mathematical
integer and never overflows. Placeholders: `Score { hits: u16, misses: u16 }` with view
`(hits, hits + misses)` as `nat`s, the result `r: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(r == self@.0);` | ✓ known |
| probe `assert(r == self@.1);` | ✗ unknown |
| off R1 `r = r + self.misses as u32;` | ✗ postcondition `r == self@.1,` |

The two probes come before the step: `r` is `hits`, which is `self@.0` but not yet `self@.1`.

### Comparing without the sum

**R2 · moving a term across a comparison** changes the **goal list**. In exec code `a + b <= c` on
`u32` first computes `a + b`, which adds the goal that the sum fits in `u32`; the same comparison in
a contract is on `int` and adds nothing. For `a <= c`, `a + b <= c` is the same as `b <= c - a`,
which never forms the sum. The subtraction adds its own goal, `0 <= c - a`, so it needs `a <= c` to
be known (here from `requires`). Placeholders: `used, add, cap: u32` with `used <= cap`.

| Experiment | Verifier |
|---|---|
| probe `let bad: bool = used + add <= cap;` | ✗ overflow `let bad: bool = used + add <= cap;` · ✘ `used + add < 4294967296` |
| off R2 `used <= cap,` | ✗ overflow `add <= cap - used` · ✘ `0 <= cap - used` |

### The test before the subtraction

**R3 · a test before a subtraction** changes the **context**. After
`if x < lo { return false; }` the rest of the body knows `lo <= x`, so `x - lo` cannot underflow.
`A && B` does the same in one expression: `B` (and its overflow goals) is checked knowing `A`, so
the test goes on the left. Placeholders: `lo, x: u32`; the result says `x` is `lo` plus an even
number.

| Experiment | Verifier |
|---|---|
| probe `let good: bool = x >= lo && (x - lo) % 2 == 0;` | ✓ known |
| probe `let bad: bool = (x - lo) % 2 == 0 && x >= lo;` | ✗ overflow `let bad: bool = (x - lo) % 2 == 0 && x >= lo;` · ✘ `0 <= x - lo` |
| off R3 `if x < lo { return false; }` | ✗ overflow `(x - lo) % 2 == 0` · ✘ `0 <= x - lo` |

The exercise combines the three: the view (R1) turns the `ensures` into `start <= x` and
`x < start + len` over `int`; the second comparison is rewritten without the sum (R2), and the
first one guards the subtraction that rewrite introduces (R3).

## Traps

- **`self.start + self.len` overflows** in exec code: no precondition bounds it. The view's
  `self@.1` is the same sum as an `int`, so it is fine in the `ensures` but cannot be copied into
  the body (R2).
- **`&&` is ordered.** `x - self.start < self.len && x >= self.start` underflows, because the
  subtraction is checked before the test that would justify it (R3).
- **The body cannot compute with `self@`.** Its components are `int`s, which exist only in spec
  code: `x < self@.1` in the body is the compile error E0308 "expected `u64`, found `int`", and
  `(x as int) < self@.1` is "The Verus types 'nat' and 'int' can only be used in ghost code". The
  body works on the fields; the view's body says what they mean (R1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a struct's abstract value | `impl View for S { type V = (int, int); closed spec fn view(&self) -> (int, int) { … } }` | R1 |
| the abstract value in a contract | `self@`, `self@.0`, `self@.1` | R1 |
| `a + b <= c` in exec code, given `a <= c` | `b <= c - a` | R2 |
| `a + b > c` in exec code, given `a <= c` | `b > c - a` | R2 |
| a subtraction that needs `lo <= x` | `x >= lo && … x - lo …`, or `if x < lo { return …; }` first | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
