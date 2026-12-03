# E042 · ASCII upper case: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else` as an expression and early
`return`, `u8`, arithmetic in spec code on `int`. **New here:** byte literals (`b'a'`), chained
comparisons in spec code (`lo <= c <= hi`) and their exec form with `&&`, and the underflow goal of
an exec `u8` subtraction, discharged by the branch's test.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E042` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (on an exec `c - k`) | nothing in the context rules out `c < k`, so the `u8` result could go below 0 | subtract only where `c >= k` is known: a `requires` (R1) or inside a test (R2) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | some path returns a value that clause rules out | the branch or test that handles that case (R2) |
| cannot use `vstd::prelude::spec_chained_cmp` in executable context | a chained comparison `lo <= c <= hi` in exec code; it exists only in spec code | write `lo <= c && c <= hi` (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed check split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the ✔/✘ tree, `old(c)` is the parameter `c` as it was passed in, and byte literals appear as
numbers: `b'0'` is `48`, `b'A'` is `65`, `b'a'` is `97`, `b'z'` is `122`. A chained comparison is
shown expanded, as `let tmp%% = 97 in let tmp%% = old(c) in … tmp%% <= tmp%% && tmp%% <= tmp%%`.

---

## Part 1 · `to_upper`

Statement: for one byte `c: u8`, return its upper-case letter when `c` is an ASCII lower-case letter
(`b'a'` to `b'z'`, codes 97 to 122), and `c` itself otherwise. In ASCII each upper-case letter is
exactly 32 below its lower-case one (`b'a' - b'A' == 32`).

### Byte literals and chained comparisons

**R1 · `b'0'` and `lo <= c <= hi`** change the **context** when written in a `requires`. A byte
literal `b'0'` is a `u8` constant, the character's ASCII code (48), usable in exec code and in
specs. In spec code a chained comparison `lo <= c <= hi` means `lo <= c && c <= hi`. With it as a
`requires`, the body knows `c >= b'0'`, so the exec subtraction `c - b'0'`, which is
overflow-checked like any `u8` arithmetic, cannot go below 0. Placeholders: `c: u8` with
`requires b'0' <= c <= b'9'`; the result `d` is the digit's value.

| Experiment | Verifier |
|---|---|
| off R1 `b'0' <= c <= b'9',` | ✗ postcondition `d <= 9` · ✗ overflow `c - b'0'` · ✘ `d <= 9` |
| probe `assert(b'0' == 48);` | ✓ known |
| probe `assert(b'a' - b'A' == 32);` | ✓ known |

The second probe is the fact the exercise rests on: subtracting 32 from a lower-case letter gives
its upper-case letter.

### A test that gives each branch its range

**R2 · `if lo <= c && c <= hi { … }`** changes the **context** of each branch. Inside it the
verifier knows `lo <= c <= hi`, so `c - lo` cannot underflow. After it (execution gets there only
when the test was false) it knows `!(lo <= c <= hi)`. Exec code has no chained comparisons: write
the two halves joined by `&&`. Placeholders: `c: u8`; the result `r` is the value of a hex digit
`'0'..'9'` or `'A'..'F'`, and 16 for any other byte.

| Experiment | Verifier |
|---|---|
| probe `if c <= b'9' { return c - b'0'; }` | ✗ overflow `return c - b'0';` · ✘ `0 <= c - 48` |
| off R2 `if b'0' <= c && c <= b'9' { return c - b'0'; }` | ✗ postcondition `b'0' <= c <= b'9' ==> r == c - b'0'` · ✘ `r == old(c) - 48` |
| probe `assert(!(b'0' <= c <= b'9'));` | ✓ known |
| off R2 `if b'A' <= c && c <= b'F' { return c - b'A' + 10; }` | ✗ postcondition `b'A' <= c <= b'F' ==> r == c - b'A' + 10` · ✘ `r == old(c) - 65 + 10` |

The first probe tests only the upper bound: then `c` may be below `b'0'`, and the subtraction may
underflow. The third probe sits after the first test: the verifier knows that test was false. In
the exercise one test with an `else` does the same job: the `then` branch knows the letter range,
the `else` branch knows its negation.

## Traps

- **Chained comparisons are spec-only.** `b'a' <= c <= b'z'` is fine in the `ensures`, but in exec
  code it fails with "cannot use `vstd::prelude::spec_chained_cmp` in executable context". Write
  `b'a' <= c && c <= b'z'`.
- **`c - 32` on a `u8` is overflow-checked.** It is safe only where `c >= 32` is known; the test
  `b'a' <= c` gives `c >= 97` (R2). Testing only `c <= b'z'` leaves the subtraction unsafe.
- **Both bounds matter.** Testing only `b'a' <= c` verifies the subtraction but upper-cases bytes
  above `b'z'` too (`{`, `|`, bytes over 127), and the second `ensures` fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an ASCII character as a `u8` | `b'a'`, `b'z'`, `b'0'` (exec and spec) | R1 |
| "c is in a range" in a spec | `lo <= c <= hi` | R1 |
| a subtraction that cannot underflow | `c - k` where `c >= k` is known (a `requires`, a test) | R1, R2 |
| "c is in a range" in exec code | `lo <= c && c <= hi` | R2 |
| what the `then` branch knows | `lo <= c <= hi` | R2 |
| what the `else` branch (or the code after an early `return`) knows | `!(lo <= c <= hi)` | R2 |
| upper-case from lower-case | subtract 32 (`b'a' - b'A' == 32`) | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
