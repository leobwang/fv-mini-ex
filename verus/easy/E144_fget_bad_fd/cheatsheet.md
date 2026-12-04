# E144 · fget rejects bad descriptors: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `if` with an early `return`,
`i32`/`u32`/`usize`, `Vec` and its view `v@`, `Option`. **New here:** what the verifier knows
about a signed-to-unsigned cast (and why the sign test comes first), a `Result` with an error enum
specified by `ensures match r { … }`, reading and matching an `Option` slot of a `Vec`, and the
topic's `Errno` enum.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E144` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures`' `match`) | at that return, the arm for the returned variant is not known. The return is marked `at this exit` (or `at the end of the function body`) | the missing test before that return (R1, R2) |
| note: recommendation not met: value may be out of range of the target type | printed at a cast `x as usize` that took part in the failure: the cast's value is unknown because `x` may be negative | test `x < 0` before the cast (R1) |
| precondition not satisfied, pointing into `std_specs/vec.rs`, tree `i < fds.view().len()` | a read `v[i]` where `i < v.len()` is not known | a length test with an early return before the read (R3) |
| `tmp%% <= tmp%%` in the ✔/✘ tree | a chained comparison such as `0 <= fd < fds.len()`, with its operands stored in temporaries: the first `<=` is `0 <= fd`, the `<` is `fd < fds.len()` | read the clause it came from |

In the ✔/✘ tree `old(fd)` is the parameter `fd` as passed in, `spec_vec_len(v)` is `v.len()` and
`v.view().index(k)` is `v[k]`.

---

## Part 1 · `fget`

Statement: Linux's `fget(fd)` turns a file descriptor into an open file. The model: `fds` is the
process's descriptor table, with `fds[i] == Some(f)` when descriptor `i` refers to open file `f`
(an index into the system file table) and `None` when `i` is free; `fds.len()` plays the table
size `max_fds`. `fd` is the `i32` a user program passed, so it may be any value, negative ones
included: the kernel checks it and assumes nothing. Return `Ok(f)` when `0 <= fd < fds.len()` and
`fds[fd] == Some(f)`, and `Err(Errno::EBADF)` (errno 9, "bad file descriptor") otherwise.

`Errno` is the error enum of this whole topic: the Linux names, each with its number in a comment
(`EPERM` 1, `EIO` 5, `EBADF` 9, `ECHILD` 10, `EAGAIN` 11, `ENOMEM` 12, `EFAULT` 14, `EBUSY` 16,
`EEXIST` 17, `EINVAL` 22, `ENFILE` 23, `EMFILE` 24). It derives `Clone` and `Copy` so later problems
can store errors in tables. Exec `==` on it has no spec in Verus, so code tells variants apart
with `match`, and specs compare them with `==`.

### The sign test before the cast

**R1 · a signed-to-unsigned cast `x as usize`** changes the **context** only where `x` is known to
fit: with `x >= 0` known, `x as usize == x`. For a negative `x` the verifier does not know the
value at all. Compiled Rust wraps `-1` to `usize::MAX`, and Linux itself compares `fd` as an
unsigned number, but Verus does not model the wrap, so no proof can use it. The test of the sign
therefore comes **before** the cast: after `if x < 0 { return …; }` the code knows `x >= 0`.
Placeholders: `x: i32`, a bound `n: usize`.

| Experiment | Verifier |
|---|---|
| probe `assert((-1i32) as usize == usize::MAX);` | ✗ unknown |
| probe `return (x as usize) < n;` | ✗ postcondition `b <==> 0 <= x < n,` · ✘ `tmp%% <= tmp%%` |
| off R1 `return false;` | ✗ postcondition `b <==> 0 <= x < n,` · ✘ `tmp%% <= tmp%%` |
| probe `assert(x as usize == x);` | ✓ known |

The second probe is the cast-first version of the function. It is correct as compiled code, yet it
does not verify: the tree marks `0 <= x` ✘ because the cast of a negative `x` could be any value
below `n`. The last probe sits after the test, which is why it verifies.

### A Result specified by match

**R2 · a `Result<T, E>` with `ensures match r { Ok(v) => A, Err(e) => B }`** changes the **goal
list**: each return proves only the arm of the variant it returns. `return Ok(v)` proves `A` for
that `v`, and `return Err(e)` proves `B`. When `B` says both **which** error and **when** it is
allowed (`!(1 <= pid < 32768)` here), a body that always returns the error fails, and so does a
body that returns the wrong error. Placeholders: `pid: u32`, the guide's own enum `PidErr` with
`ESRCH` and `EINVAL`, and Linux's default `pid_max` 32768.

| Experiment | Verifier |
|---|---|
| probe `return Err(PidErr::ESRCH);` | ✗ postcondition `Err(e) => e == PidErr::EINVAL && !(1 <= pid < 32768),` · ✘ `e == EINVAL` |
| off R2 `r = Ok(pid);` | ✗ postcondition `Err(e) => e == PidErr::EINVAL && !(1 <= pid < 32768),` · ✘ `!(tmp%% < tmp%%)` |

Without the step the function always returns `Err(PidErr::EINVAL)`, and the tree marks the
"when" part `✘`: for a valid pid the error is not allowed.

### Reading an Option slot

**R3 · a read `v[i]` and `match v[i] { Some(x) => …, None => … }`** change the **goal**, then the
**context**: the read adds the goal `i < v.len()`, and in each arm the verifier knows which
variant the slot holds, with `v[i] == Some(x)` in the first. A length test with an early return
before the read supplies the goal. Placeholders: `v: &Vec<Option<u64>>`, `i: usize`; the function
returns the slot's value, or 0 for a free slot or an index past the end.

| Experiment | Verifier |
|---|---|
| off R3 `return 0;` | ✗ precondition `match v[i] {` · ✗ postcondition `r == if i < v.len() && v[i as int] is Some { v[i as int]->Some_0 } else { 0 },` |
| probe `assert(v[i as int] == Some(x));` | ✓ known |
| probe `assert(v[i as int] is None);` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3:** look up the parent of process `pid: i32` in a table `procs` indexed by pid
(`Some(parent)` for a live process, `None` for a free slot), with two errors in a fixed order:
`EINVAL` for a negative pid, then `ESRCH` for a pid past the table or a free slot. The sign test
comes before the cast (R1), the length test before the read (R3), and each `Err` arm of the
`ensures` says when that error is allowed (R2).

| Experiment | Verifier |
|---|---|
| off W1 `return Err(PidErr::EINVAL);` | ✗ postcondition `Err(e) => if pid < 0 { e == PidErr::EINVAL } else { e == PidErr::ESRCH` · ✘ `e == EINVAL` |
| off W1 `return Err(PidErr::ESRCH);` | ✗ precondition `match procs[i] {` · ✗ postcondition `Ok(pp) => 0 <= pid < procs.len() && procs[pid as int] == Some(pp),` |

Without the first step a negative pid reaches the later returns, which give `ESRCH` or read an
unknown slot. The exercise is W1 with a single error, `EBADF`, for all three kinds of bad
descriptor.

## Traps

- **Cast after the sign test** (R1). `let i = fd as usize;` first, then `i < fds.len()`, is correct
  compiled Rust (and is how Linux compares), but Verus does not know what `-1 as usize` is, so the
  `Ok` arm's `0 <= fd` is not provable. The postcondition fails with the note "value may be out of
  range of the target type".
- **An `i32` that passed `fd >= 0` always fits in `usize`**, which Verus takes to be 32 or 64
  bits. A wider signed index (`i64`) would not, and would also need a test against the table
  length before the cast.
- **The `Err` arm says when, not only which** (R2): always returning `Err(Errno::EBADF)`, the
  stub, fails for every good descriptor.
- **A free slot is also a bad descriptor.** `fds[i]` is `None` there, and `fget` returns `EBADF`,
  not some default file.
- **`fds[fd as int]` in the `ensures` is spec code**: it sits behind `0 <= fd < fds.len() &&`, so
  it never reads outside the table. In exec code the index must be a `usize`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a signed `x` as a `usize` index | `if x < 0 { return …; }` then `let i = x as usize;` | R1 |
| what the verifier knows about `x as usize` | `== x` where `x >= 0` is known; nothing for a negative `x` | R1 |
| return a value or an error | `-> (r: Result<T, E>)`, `Ok(v)`, `Err(E::Code)` | R2 |
| specify both outcomes | `ensures match r { Ok(v) => A, Err(e) => e == E::Code && !cond }` | R2 |
| a read `v[i]` | a length test first: `if i >= v.len() { return …; }` | R3 |
| use an `Option` slot | `match v[i] { Some(x) => …, None => … }`; the arm knows `v[i] == Some(x)` | R3 |
| several errors in a fixed order | one early return per test, in that order | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
