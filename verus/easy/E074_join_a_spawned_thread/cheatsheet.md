# E074 · Join a spawned thread: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `match`. E016 (*Square of
a u32*): `by (nonlinear_arith)` for `x * x`. E062 (*Result and errors*): `Result<T, E>`, `Ok`/`Err`,
`r is Ok`. **New here:** `vstd::thread::spawn` with a closure that has an `ensures`, the handle's
`predicate`, and `JoinHandle::join`, which returns a `Result`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E074` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `forall\|v\| h.predicate(v) ==> …` | the closure given to `spawn` does not promise that much about its result | an `ensures` on the closure (R1) |
| unable to prove post-condition of closure | the closure's body does not prove the closure's own `ensures` | fix the body, or weaken the closure's `ensures` |
| postcondition not satisfied, after `match h.join()` | one arm of the match does not give the function's `ensures`: usually the `Err` arm, where nothing is known (R2) | compute the value another way in that arm |
| assertion failed on `h.predicate(…)` | `predicate` is uninterpreted: only what it implies is known (R2) | use the implication on the `Ok` value instead |
| error[E0597]: `a` does not live long enough | the closure borrows a local, but the thread may outlive the function | write `move \|\|` so the closure takes its own copy |

`old(a)` in a ✔/✘ tree is the parameter `a` as it was passed in.

---

## Part 1 · `square_in_thread`

Statement: return a `JoinHandle<u64>` `h` such that every value `v` the thread can return
(`h.predicate(v)`) is `a * a`.

### Spawning a thread

**R1 · `spawn(move || -> (r: T) ensures P(r) { … })`** changes the **context**: `spawn` starts the
closure on a new thread and returns a handle `h` at once. What is then known about `h` is spawn's
ensures, `forall|v| h.predicate(v) ==> P(v)`: the closure's `ensures` is the only thing that will
be known about the thread's result. A closure with no `ensures` promises nothing, so nothing
follows from `h.predicate(v)`. The closure's `ensures` is itself a goal, proved from its body.
`-> (r: T)` names the result so the `ensures` can mention it, and `move` gives the closure its own
copy of `x` (the thread may outlive the function). Placeholders: `x: u32`, `triple(x) == 3 * x`.

| Experiment | Verifier |
|---|---|
| off R1 `ensures r == 3 * x,` | ✗ postcondition `forall\|v: u64\| handle.predicate(v) ==> v == 3 * x,` |
| probe `r == x,` | ✗ unknown |

The probe adds a second, false clause to the closure's `ensures`. Verus reports it as "unable to
prove post-condition of closure", pointing at `r == x`: the closure's body is checked against its
own `ensures`.

## Part 2 · `par_square`

Statement: return `(a * a, b * b)`, with `a * a` computed on the thread that `square_in_thread`
starts.

### Joining

**R2 · `match h.join() { Ok(v) => …, Err(_) => … }`** changes the **context** by a case split:
`join` waits for the thread and returns `Result<T, ()>`. In the `Ok(v)` arm `h.predicate(v)` is
known, and with what is known about `h` (R1) that gives the closure's `ensures` at `v`. In the
`Err(_)` arm (the thread failed) nothing is known, so that arm must produce its answer another way.
`h.predicate` is uninterpreted: you know what it implies, never that it holds. Placeholders:
`h: JoinHandle<u64>` passed in with what is known about it as a `requires`, `x: u32`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|v: u64\| h.predicate(v) ==> v == 3 * x,` | ✗ postcondition `r == 3 * x,` |
| probe `assert(h.predicate((3 * x) as u64));` | ✗ unknown |
| probe `assert(res is Ok);` | ✗ unknown |
| probe `assert(v == 3 * x);` | ✓ known |

Without the `requires`, `h` could belong to any thread at all, so the `Ok` value is an arbitrary
`u64`.

### Worked combinations

**W1 · R1 + R2:** start a thread for `3 * x`, compute `3 * y` meanwhile, then join and add. The
`Err` arm recomputes `3 * x` on the calling thread.

| Experiment | Verifier |
|---|---|
| off W1 `ensures r == 3 * x,` | ✗ overflow `Ok(a) => a + b,` · ✗ postcondition `r == 3 * x + 3 * y,` · ✘ `a + b < 18446744073709551616` |

Without the closure's `ensures` the `Ok` value `a` is an arbitrary `u64`: the sum is wrong and may
overflow.

The exercise splits W1 in two: `square_in_thread` is the spawn (R1), and `par_square` joins (R2).

## Traps

- **The closure needs its own `ensures`** (R1). spawn passes the closure's `ensures` on to
  `h.predicate`, and nothing else; a body that obviously returns `a * a` is not enough.
- **`ensures` on a closure needs a named result:** `move || -> (r: u64) ensures r == a * a { … }`.
- **Write `move ||`.** Without it the closure borrows `a`, and Rust rejects it: the thread may
  outlive the function (`a` does not live long enough).
- **`join` can return `Err`** (R2), and nothing is known in that arm. Returning `0` there fails the
  postcondition. Recompute the value on the calling thread.
- **The checker forces the thread only in `square_in_thread`.** A `JoinHandle` can come only from
  `spawn`, so that function must spawn. `par_square` on its own also verifies as
  `(square(a), square(b))`, with no thread at all: the exercise asks you to use
  `square_in_thread` and `join` there, but nothing checks it.
- **Import named items only:** `use vstd::thread::{spawn, JoinHandle};`. A glob
  (`vstd::thread::*`) would let a local fake `spawn` with a stronger spec shadow the real one.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| run a computation on a new thread | `let h = spawn(move \|\| -> (r: u64) ensures P(r) { … });` | R1 |
| what is known about the handle | `forall\|v\| h.predicate(v) ==> P(v)` (spawn's ensures) | R1 |
| state that in a function returning the handle | `ensures forall\|v: u64\| h.predicate(v) ==> P(v)` | R1 |
| wait for the thread | `match h.join() { Ok(v) => …, Err(_) => … }` | R2 |
| the `Ok` value | `v` satisfies `h.predicate(v)`, hence `P(v)` | R2 |
| the `Err` arm | nothing known: compute the value another way | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
