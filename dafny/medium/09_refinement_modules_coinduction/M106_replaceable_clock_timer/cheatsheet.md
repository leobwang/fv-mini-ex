# M106 · A timer over a replaceable clock: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is entry **Rn** there: a module with
its comment (R1, R2), a method, function or lemma (R1's lemma, R3, R4, R5, R6), and R1's and
R4's steps are `ensures` lines of `SwitchSpec`. Toggle its step and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** E101 (an `abstract module`, `refines`, bodiless functions with `ensures`, redeclaring
a function with the same parameter names), M105 (modules, `import X = A`) and Dafny basics:
functions, `while`/`for` loops with invariants, `requires`/`ensures`. **New here:** a
`replaceable module` used by a client, a module that `replaces` it, a loop over functions that
`require` an invariant, a loop that ends because of a contract, a ghost function that names the
state reached after n operations, and `bv8` registers converted to `int`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors a broken line gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M106` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (related location: an `ensures` in `Clock`, or in `Timer`) | in `Tcnt8`: a body does not meet the contract `Clock` gives that function; in `Timer`: the invariants do not give the `ensures` | in `Tcnt8`: fix the body the error points at (or `Read`, if the error is at `Tick`); in `Timer`: the missing invariant |
| function precondition could not be proved (related location: `requires Ok(d)` in `Clock`) | `Clock.Read` or `Clock.Tick` is applied to a state not known to be `Ok`: in the guard, in an invariant, or in the body | `invariant Clock.Ok(d')` above every invariant that applies `Read` (R3) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass, e.g. the bound when the count starts past `deadline` | handle that case before the loop |
| out-parameter 'd'', which is subject to definite-assignment rules, might be uninitialized at this return point | a path returns without assigning `d'` | `d' := d;` first |
| value does not satisfy the subset constraints of 'nat' | `Read`'s body may be negative: `Ok` is too weak to rule out a negative `wraps` | strengthen `Ok` (R2) |
| type of right argument to + (bv8) must agree with the result type (int) | a `bv8` and an `int` in one `+` (rejected before verification) | convert: `d.lo as int` (R5) |
| cannot prove termination; try supplying a decreases clause for the loop | the guessed measure is not shown to go down: nothing says the loop body moves the reading | a contract that moves it (R4); in the exercise `Tick`'s `ensures` does |
| there is a difference in name of parameter 0 ('x' versus 'd') of function Ok compared to corresponding function in the module it refines | a redeclaration in `Tcnt8` renamed a parameter (the message says "refines" for `replaces` too) | keep `Clock`'s names |
| a replaceable module may only be replaced once | a second module `replaces Clock` | one replacement per program |

---

## Part 1 · `WaitUntil` (in `Timer`)

Statement: `Timer` imports `Clock`, a placeholder for a cycle counter, and knows only its
contracts: `Boot()` is `Ok` and reads 0, `Read` needs `Ok`, and `Tick` keeps `Ok` and adds one to
the reading. `Timer`'s frozen ghost function `Ticks(d, n)` is `d` ticked `n` times.
`WaitUntil(d, deadline)` returns the state `d'` reached by ticking until the count is `deadline`:
the third `ensures` says it is `Ticks(d, deadline - Read(d))`. If the count is already at or past
`deadline`, it returns `d` itself, `Ticks(d, 0)`. This is how a driver busy-waits on a hardware
timer.

### A placeholder module and its client

**R1 · `replaceable module SwitchSpec { … }`, imported by name** changes the **context** of the
client. Like an `abstract module` (E101), it declares types, functions and contracts without
bodies, and a client knows the contracts and nothing else. Unlike an abstract module, a client
imports it directly (`import SW = SwitchSpec`, or `import Clock` in the exercise), and one other
module replaces it for the whole program (R2). The client is verified against the contracts only:
it never sees the replacement's bodies, even though the program runs them. Placeholders:
`SwitchSpec` (a relay with `Wired(s)`, `On(s)`, `Flips(s)`, `Off()`, `Flip(s)`), and the client
`Lamp`.

| Experiment | Verifier |
|---|---|
| off R1 `ensures !On(Off())` | ✗ postcondition `ensures SW.On(SW.Flip(SW.Off()))` |
| probe `assert SW.Flips(SW.Flip(SW.Off())) == 1;` | ✓ known |
| probe `assert SW.On(s) == (SW.Flips(s) % 2 == 1);` | ✗ unknown |

The second probe holds for `TallySwitch`, the module that replaces `SwitchSpec` (a switch is on
exactly when its flip count is odd), but no contract says so, and `Lamp` sees only contracts. In
the exercise `Timer` cannot know that `Read` is `wraps * 256 + lo`: only that `Tick` adds one.

### A loop over functions that require an invariant

**R3 · `invariant SW.Wired(s)`, above every invariant that applies `On` or `Flips` to `s`,**
changes the **goal list**. `On` and `Flips` require `Wired(s)`, and every application of them must
prove it: in the loop guard, in an invariant, and the call `SW.Flip(s)` too. Each invariant is
checked assuming only the invariants above it, so `Wired` must come first. Placeholders: a `for`
loop that flips `n` times, with `On` alternating.

| Experiment | Verifier |
|---|---|
| probe `invariant SW.On(s) \|\| !SW.On(s)` | ✗ precondition `invariant SW.On(s) \|\| !SW.On(s)` |
| off R3 `invariant SW.Wired(s)` | ✗ postcondition `ensures SW.Wired(s)` · ✗ precondition `invariant SW.On(s) == (if i % 2 == 0 then SW.On(s0) else !SW.On(s0))` · ✗ precondition `s := SW.Flip(s);` |

The probe adds an invariant above `Wired`: it says nothing, yet it fails, because `On(s)` is
applied before `Wired(s)` is known. The precondition errors come with the related location
`requires Wired(s)`.

### A loop that ends because of a contract

**R4 · a contract that moves a reading, `ensures Flips(Flip(s)) == Flips(s) + 1`,** changes the
**goal list** of a loop over it. From the guard `SW.Flips(s) < k`, Dafny guesses the measure
`k - SW.Flips(s)` by itself (no `decreases` clause), and each pass must make it smaller. The body
of `Flip` is hidden, so only that `ensures` shows that it does. The step is the `ensures` line in
`SwitchSpec`. Placeholders: `R4_reach`, which flips until the count is at least `k`.

| Experiment | Verifier |
|---|---|
| off R4 `ensures Flips(Flip(s)) == Flips(s) + 1` | ✗ termination `while SW.Flips(s) < k` · ✗ postcondition `ensures SW.Flips(Flipped(s, n)) == SW.Flips(s) + n` · ✗ termination `while SW.Flips(s) < k` · ✗ invariant maintained `invariant SW.Flips(s) <= k` · ✗ invariant maintained `invariant s == Flipped(s0, SW.Flips(s) - SW.Flips(s0))` |
| probe `assert SW.Flips(s0) <= SW.Flips(s);` | ✓ known |

The termination error appears twice, in `R4_reach` and in `W1`; `W1`'s invariants and the
`ensures` of `Flipped` (R6) also need the contract.

The probe sits at the top of `R4_reach`'s loop body, where the only invariant is `Wired(s)`, and
still the count is known not to have dropped below its start. Dafny adds this by itself: the
guessed measure `k - SW.Flips(s)` never exceeds its value on entry, `k - SW.Flips(s0)`. The same
probe fails in `R3_alternate`, whose `for` loop measures `n - i` instead. In the exercise this is
why `Clock.Read(d') - Clock.Read(d)` passes as a `nat` with no invariant of yours. In the exercise `Tick`'s `ensures Read(Tick(d)) == Read(d) + 1` plays this role, so
`WaitUntil` needs no `decreases` clause. A guard `Clock.Read(d') != deadline` works too: Dafny
guesses a measure from `!=` as well.

### Naming the state, not only the count

**R6 · a ghost function `Flipped(s, n)` that applies `Flip` `n` times, and the invariant
`s == Flipped(s0, i)`,** change the **goal list**. A contract on the count alone says nothing
about the state: `S` is a hidden type, and two states with the same `Flips` may differ (a
`WaitUntil` that restarts from `Boot()` and counts up reaches the right count from the wrong
state). The ghost function names the exact state "`s0` flipped `i` times", and the invariant keeps
`s` equal to it: on entry `Flipped(s0, 0)` unfolds to `s0`, and after a pass `Flipped(s0, i + 1)`
unfolds once to `Flip(Flipped(s0, i))`, which is `Flip(s)`. `Flip` and `Flips` require `Wired`,
so `Flipped` needs its own `ensures Wired(Flipped(s, n))`: a call `Flipped(s0, i)` is known only
through its `ensures`. In the exercise the frozen `Ticks(d, n)` is this function, with both
`ensures` already written. Placeholders: `Flipped`, and `R6_iterate`, which flips `n` times.

| Experiment | Verifier |
|---|---|
| off R6 `ensures SW.Wired(Flipped(s, n))` | ✗ precondition `ensures SW.Flips(Flipped(s, n)) == SW.Flips(s) + n` |
| off R6 `invariant s == Flipped(s0, i)` | ✗ postcondition `ensures s == Flipped(s0, n)` · ✗ precondition `s := SW.Flip(s);` |

Without its `ensures Wired`, `Flipped`'s second `ensures` applies `Flips` to a state not known to
be `Wired`; the recursive call in the body is not reported, because a failed check is assumed once
it is reported. Without the invariant, `R6_iterate` forgets `s` after the first pass: neither the
`ensures` nor the `Wired(s)` that `SW.Flip(s)` needs is known.

### Worked combination

**W1 · R3 + R4 + R6:** flip until the count is exactly `k`, starting from at most `k`, and say
which state that is. `Wired` comes first (R3), then the bound the target sets. After the loop the
negated guard gives `Flips(s) >= k` and the bound `Flips(s) <= k`. The loop ends because `Flip`
moves the count (R4). The last invariant names the state by the flips made so far,
`Flips(s) - Flips(s0)`, a `nat` by R4's probe (R6).

| Experiment | Verifier |
|---|---|
| off W1 `invariant SW.Wired(s)` | ✗ precondition `invariant SW.Flips(s) <= k` · ✗ precondition `invariant s == Flipped(s0, SW.Flips(s) - SW.Flips(s0))` |
| off W1 `invariant SW.Flips(s) <= k` | ✗ postcondition `ensures SW.Flips(s) == k` |
| off W1 `invariant s == Flipped(s0, SW.Flips(s) - SW.Flips(s0))` | ✗ postcondition `ensures s == Flipped(s0, k - SW.Flips(s0))` |

Without `Wired`, each invariant that applies `Flips` is reported once. The guard and the call
`SW.Flip(s)` are not reported: a failed check is assumed once it is reported.

`WaitUntil` is `W1` without the `requires Flips(s0) <= k`: a count already at or past `deadline`
must be handled before the loop, where `d' := d` meets the `ensures` at once. No `assert` is
needed anywhere. On the early-return path `d' == d`, so `Read(d') == Read(d)`, the `if`s in the
`ensures` take their first branch, and `Ticks(d, 0)` unfolds to `d`. After the loop,
`Clock.Ok(d')` is the first invariant, and `!(Clock.Read(d') < deadline)` with the bound gives
`Clock.Read(d') == deadline`; the path did not return early, so `Clock.Read(d) < deadline` and
the `if`s take their second branch, where the third invariant at `Read(d') == deadline` is the
third `ensures`. Each pass writes the term `Clock.Tick(d')`, and `Tick`'s `ensures` at that term
gives both `Ok` and the reading one higher; the new count minus `Read(d)` is one more than the
old, so `Ticks` at it unfolds once to `Clock.Tick(` the old `Ticks` term `)`, which the third
invariant says is `Clock.Tick(d')`.

## Part 2 · `Ok` (in `Tcnt8`)

Statement: `Tcnt8` replaces `Clock` with a real counter. `Dev(lo, wraps)` holds an 8-bit
hardware register `lo` and the number of times it has wrapped, `wraps`, which the driver keeps in
a signed `int`. `Ok(d)` is the device's invariant: it must hold at `Boot()`, be kept by `Tick`,
and be enough for `Read` to return a `nat`.

### The module that replaces the placeholder

**R2 · `module TallySwitch replaces SwitchSpec`** changes the **goal list**. As with `refines`
(E101), each declaration is repeated with the placeholder's signature and parameter names, and
each `ensures` it has in the placeholder becomes a goal for its body, checked in the replacing
module. Each `requires` it has there is known in its body. A bodiless `type S` may become any
type: `int` here, a `datatype` in the exercise. A program can replace a module only once.
Placeholders: `TallySwitch` stores only the flip count, `S = int`, with `Wired(s) = s >= 0`,
`On(s) = s % 2 == 1`, `Flips(s) = s`, `Off() = 0`, `Flip(s) = s + 1`.

| Experiment | Verifier |
|---|---|
| probe `assert s >= 0;` | ✓ known |
| probe `1 +` | ✗ postcondition `ensures On(Flip(s)) == !On(s)` |

The first probe is in the body of `Flips`: its `requires Wired(s)` from `SwitchSpec` is known
there, and that is why `Flips` may return `s` as a `nat`. In the exercise `Read`'s
`requires Ok(d)` does the same job, so `Ok` must say that `wraps` is not negative. The second
probe makes `Flip` add 2. The error is reported at the body in `TallySwitch`, with the related
location at the `ensures` in `SwitchSpec`.

## Part 3 · `Boot` (in `Tcnt8`)

Statement: the device at power-on has counted nothing. `Clock` asks `Ok(Boot())` and
`Read(Boot()) == 0`; `Bench.Registers` asks for the exact registers. Nothing new to learn here.

## Part 4 · `Read` (in `Tcnt8`)

Statement: `Read(d)` is the full count, `wraps * 256 + lo`. `Read` has no `ensures` of its own, so
it is checked only through `Boot`'s and `Tick`'s contracts, and through `Bench`.

### An 8-bit register

**R5 · `bv8` arithmetic and `b as int`** change the **context**. A `bv8` holds 0 to 255, and `+`
on it wraps modulo 256: `(255 as bv8) + 1 == 0`. `b as int` is the same number as an `int` (a
widening, so it adds no goal), and a `bv8` and an `int` cannot meet in one `+` without it. So
`(b + 1) as int == b as int + 1` holds only when `b < 255`; at 255 the left side is 0.
Placeholders: `b: bv8`.

| Experiment | Verifier |
|---|---|
| off R5 `requires b < 255` | ✗ postcondition `ensures (b + 1) as int == b as int + 1` |
| probe `assert (255 as bv8) + 1 == 0;` | ✓ known |
| probe `assert 0 <= b as int < 256;` | ✓ known |

## Part 5 · `Tick` (in `Tcnt8`)

Statement: one cycle later, `lo` is one higher, wrapping from 255 to 0, and `wraps` is one higher
exactly when `lo` wrapped. `Clock` asks `Ok(Tick(d))` and `Read(Tick(d)) == Read(d) + 1`. Nothing
new to learn here beyond R5: the `bv8` addition `d.lo + 1` already wraps, so only `wraps` needs an
`if`. No `assert` is needed. In the branch where `lo` is not 255, the verifier knows `lo < 255`,
and R5's fact gives the new count; at 255 the new `lo` is 0, and `(wraps + 1) * 256` is
`wraps * 256 + 255 + 1`.

## Traps

- **`Clock` and `Bench` are frozen, and `Bench`'s two lemmas (with `{}` bodies) are the test of
  your representation.** `Registers` checks a few states, `FullCount` the equation
  `Read(d) == d.wraps * 256 + d.lo as int` in every state that is `Ok`. `Clock`'s contracts alone
  would accept a `Read` that ignores `lo` and a `Tick` that only bumps `wraps`; `Bench` rules that
  out. If an error points into `Bench`, change the `Tcnt8` body it is about, not the lemma.
- **While a `Clock` contract fails, `Bench` can pass without meaning anything.** A function's
  `ensures` is assumed wherever the function is used. A false one (with `Boot` returning
  `Dev(1, 0)`, `Read(Boot()) == 0` says `0 * 256 + 1 == 0`) lets the verifier prove anything, so
  `Bench` is not reported. Fix the errors in `Tcnt8` first.
- **The error is reported where the body is checked, not where it is wrong.** With `Read` still
  `0`, the errors are at `Tick`'s body and at `Bench.FullCount`: `Read` has no contract of its own.
- **No new `requires`.** `Read`'s body may not add `requires d.wraps >= 0`: "a refining function
  is not allowed to add preconditions". The requirement belongs in `Ok`, which `Clock` already
  makes `Read` require.
- **The redeclared signatures in `Tcnt8` are frozen lines.** The next three traps are what Dafny
  says if you edit them anyway; `./check` also reports "spec region at line N was modified" (or,
  for a deleted region, the wrong number of regions).
- **Same parameter names.** Renaming `d` to `x` in a redeclaration is rejected before
  verification ("there is a difference in name of parameter 0 ('x' versus 'd') …" and
  "unresolved identifier: x").
- **Keep compiled functions compiled.** `ghost function Read` is rejected: "a compiled function
  cannot be changed into a ghost function in a refining module: Read".
- **Deleting a redeclaration is not a shortcut.** Without `Boot` in `Tcnt8`, Dafny keeps `Clock`'s
  bodiless `Boot` and warns ("This ensures clause is part of a bodyless function"); the checker
  treats warnings as errors.
- **One replacement per program.** A second `module Other replaces Clock` is rejected: "a
  replaceable module may only be replaced once". Contrast M110's sharding functor, where an
  abstract import (`import B : MapSpec`) can be instantiated many times.
- **`Timer` never sees `Tcnt8`.** `assert Clock.Read(d) == d.wraps * 256 + d.lo as int;` in
  `WaitUntil` is rejected before verification: `Clock.Dev` has no fields ("member 'wraps' does
  not exist in abstract type 'Dev'"). A fact that type-checks but holds only of `Tcnt8`, such as
  "`Read` is injective" (`forall a, b :: … Clock.Read(a) == Clock.Read(b) ==> a == b`), fails as
  R1's second probe does ("assertion might not hold"). Write the loop from the contracts.
- **The right count is not the right state.** A loop with only the first two invariants meets the
  first two `ensures` and fails the third: from the contracts, two states with the same count may
  differ. So does a body that restarts from `Clock.Boot()` and counts up to `deadline`. The third
  invariant ties `d'` to `d` (R6).
- **Variants that also verify.** `if d.lo == 255 then Dev(0, d.wraps + 1) else Dev(d.lo + 1, d.wraps)`
  for `Tick`, and `d.lo as nat` for the conversion in `Read`. In `WaitUntil`, a ghost counter
  (`ghost var k := 0;`, `invariant d' == Ticks(d, k)`, `invariant Clock.Read(d') <= deadline`,
  `k := k + 1;` after the `Tick`) verifies without the `Ok` invariant: `Ticks`'s `ensures` give
  `Ok(d')`, since `d'` is `Ticks(d, k)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a placeholder given only by contracts | `replaceable module Clock { type Dev  function Read(d: Dev): nat requires Ok(d) … }` | R1 |
| a client of the placeholder | `import Clock` (or `import SW = SwitchSpec`), then `Clock.Read(d)` | R1 |
| plug in the real module, once per program | `module Impl replaces Clock { datatype Dev = …  function Read(d: Dev): nat { … } }` | R2 |
| give a replaced function a body | repeat its signature, same parameter names, no `ensures`, no new `requires` | R2 |
| use the placeholder's `requires` in a body | nothing to write: it is known there (`Ok(d)` in `Read`) | R2 |
| a loop over functions that require an invariant | `invariant Ok(x)` first, then the invariants that apply `Read` | R3 |
| termination through a contract | a guard `Read(x) < k` and an `ensures Read(Tick(x)) == Read(x) + 1`: no `decreases` needed | R4 |
| a target that may already be passed | return before the loop, then `invariant Read(x) <= k` | W1 |
| the state after n operations | `ghost function Ticks(d, n) requires Ok(d) ensures Ok(Ticks(d, n)) … { if n == 0 then d else Tick(Ticks(d, n - 1)) }` | R6 |
| a loop that keeps the exact state | `invariant x == Ticks(x0, Read(x) - Read(x0))` (a `nat` by the guessed measure) | R6, R4 |
| an 8-bit register | `lo: bv8`; `lo + 1` wraps from 255 to 0 | R5 |
| a `bv8` in `int` arithmetic | `lo as int` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
