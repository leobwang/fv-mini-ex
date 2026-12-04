# M062 · Default method verified once: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). The guide's trait **Tank** holds the default methods of
Part R: **R1** is **fill_two**, **R2** is **fill_while_room**, **R3** is **fill_n**, **R5** is
**fill_to_limit**, and **W1** is **fill_toward**. **R4** is the free fn **r4_append_prefix**, **R6**
is **r6_two_more** (with **impl Tank for Cup**), and **W2** is **w2_fill_small**. Toggle a step,
save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `Vec` and its view `v@`, `spec fn`; and M061: a trait with `spec fn` members and
method contracts, `impl Trait for S`, a generic client, `old`/`final` of a `&mut self`. **New
here:** a default method (a trait method with a body), verified once for every impl; a loop guard
that calls exec methods; loop invariants about a `&mut self` that the loop changes; a
"prefix so far" invariant with `subrange`; calling an inherited default method on a concrete type.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M062` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, pointing at an `ensures` of a **default method** in the trait | the default body does not establish that clause for an unknown `Self`: from its own `requires`, the invariants and the ensures of its calls | an invariant that carries the missing fact to the exit (R3, R4, R5) |
| postcondition not satisfied, pointing at an `ensures` in the trait, `at the end of the function body` of an impl's fn | that impl's body does not establish the trait's ensures for its type | fix the body; the impl does not restate the contract |
| precondition not satisfied, pointing at a call `self.m()` and at the `requires` in the trait | at that call the trait's requires is not known for `self`'s current value | a test in the loop guard (R2), or an invariant about `self` (R3) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | the fact that one pass needs, usually from the guard (R2) |
| postcondition not satisfied on a client's own `ensures` | the ensures of the call made so far do not imply it | the missing call (R6) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees, `mut_ref_current(old(self))` is `old(self)` and `mut_ref_future(old(self))` is
`final(self)`. `clip(nat, e)` is `e` as a `nat`.

---

## Part 1 · `put_all`

Statement: a `Sink` has abstract `contents()` (the bytes it holds, a `Seq<u8>`) and `cap()` (its
capacity, a `nat`); `len_exec` and `cap_exec` read them in exec code, and `put(b)` appends `b` when
`contents().len() < cap()`. Write the body of the default method `put_all(xs)`: append `xs[0..k)`
for the largest `k` that fits and return `k`, so that either all of `xs` went in or the sink is
full. The body is verified once, here, for every type that implements `Sink`.

### A body in the trait

**R1 · a default method** (a trait method with a body) changes the **goal list** once for all
impls: its body is verified a single time, in the trait, for an unknown `Self`. `level()` and
`limit()` have no body there, so the **context** holds only the method's own `requires` and the
`ensures` of the calls it makes. Every impl then inherits the method with its contract, and nothing
about it is proved again for the impl. Placeholders: trait `Tank` with `spec fn level`,
`spec fn limit` and `fill_one` (requires `level() < limit()`, ensures level up by one and limit
unchanged); the default method `fill_two`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.limit() >= 2);` | ✓ known |
| probe `assert(self.limit() <= 0xffff_ffff);` | ✗ unknown |
| probe `assert(self.level() == old(self).level() + 1);` | ✓ known |
| off R1 `self.fill_one();` | ✗ postcondition `final(self).level() == old(self).level() + 2` · ✘ `(mut_ref_future(old(self))).level() == clip(nat, (mut_ref_current(old(self))).level() + 2)` |

The first probe comes from `fill_two`'s own `requires`, the third from the first call's
`ensures`: nothing else is known about `Self`. The second probe holds for every `Cup` (its limit is
a `u32` field, R6), but the default body is checked for any `Self`, so it is unknown there.

### The guard asks the sink

**R2 · a `while` guard that calls exec methods** changes the **context**: each call's `ensures`
turns the exec test into a spec fact. In the body, `self.level_exec() < self.limit_exec()` gives
`level() < limit()`, which is `fill_one`'s `requires`. After the loop the negated guard is known:
`k == n` or `level() >= limit()`. It is not "exactly full": that needs a bound (R5). Write the
guard on two lines and the room test is a step of its own. Placeholders: `n: u32`, a counter
`k: u32`.

| Experiment | Verifier |
|---|---|
| off R2 `&& self.level_exec() < self.limit_exec()` | ✗ precondition `self.fill_one();` |
| probe `assert(k == n \|\| self.level() >= self.limit());` | ✓ known |
| probe `assert(k == n \|\| self.level() == self.limit());` | ✗ unknown |

### What the loop keeps about `self`

**R3 · a loop that changes `self` through `&mut self`** changes the **context**: inside and after
the loop, only the invariant describes `self`. Even a value that no call changes (`limit()`, kept by
`fill_one`'s `ensures`) is forgotten unless the invariant ties it to `old(self)`, the value at entry.
`old(self)` does not change in the loop, so a `requires` about it is restated as it is.
Placeholders: `n: u32` with `requires level() + n <= limit()`.

| Experiment | Verifier |
|---|---|
| off R3 `self.limit() == old(self).limit(),` | ✗ precondition `self.fill_one();` |

Without the line, `old(self).level() + n <= old(self).limit()` says nothing about the current
limit, so the room for the next `fill_one` is unknown. In `put_all` the same invariant is needed
for the ensures `final(self).cap() == old(self).cap()`.

### The prefix so far

**R4 · `invariant w@ == old(w)@ + xs@.subrange(0, k as int)`** changes the **goal list**: "what was
there at entry, followed by the first `k` elements of `xs`". One pass pushes `xs[k]`, and the
verifier sees by itself that this is the invariant at `k + 1`: no `=~=` step is needed. At the exit
`k == m`, and the invariant is the ensures. Placeholders: `w: &mut Vec<u8>`, `xs: &Vec<u8>`,
`m <= xs.len()`.

| Experiment | Verifier |
|---|---|
| off R4 `w@ == old(w)@ + xs@.subrange(0, k as int),` | ✗ postcondition `final(w)@ == old(w)@ + xs@.subrange(0, m as int)` |
| probe `assert(w@ == old(w)@ + xs@.subrange(0, k + 1));` | ✓ known |

### Full means exactly full

**R5 · a bound in the invariant**, `level() <= limit()`, changes the **context** after the loop:
the negated guard says only `level() >= limit()`, and with the bound that is
`level() == limit()`. The bound holds at entry (the `requires`) and is kept, because the guard
gives `level() < limit()` before each `fill_one`. Placeholders: the default method
`fill_to_limit`, with `requires level() <= limit()`.

| Experiment | Verifier |
|---|---|
| off R5 `self.level() <= self.limit(),` | ✗ postcondition `final(self).level() == final(self).limit()` |

### Worked combination

**W1 · R1 + R2 + R3 + R5:** the default method `fill_toward(t)` fills toward a target `t` and stops
at `t` or at the limit. Guard: below `t` and room left, asked through `level_exec`/`limit_exec`
(R2). Invariant: the limit at entry (R3), the bound `level() <= limit()` (R5), and
`level() <= t`. After the loop, the negated guard and the bounds give "reached `t`, or full".

| Experiment | Verifier |
|---|---|
| off W1 `&& self.level_exec() < self.limit_exec()` | ✗ precondition `self.fill_one();` · ✗ invariant maintained `self.level() <= self.limit(),` |
| off W1 `self.limit() == old(self).limit(),` | ✗ postcondition `final(self).limit() == old(self).limit()` · ✘ `(mut_ref_future(old(self))).limit() == (mut_ref_current(old(self))).limit()` |
| off W1 `self.level() <= self.limit(),` | ✗ postcondition `final(self).level() <= final(self).limit()` · ✗ postcondition `final(self).level() == t \|\| final(self).level() == final(self).limit()` · ✘ `(mut_ref_future(old(self))).level() <= (mut_ref_future(old(self))).limit()` |

`put_all` is the same loop with a counter `k` and the bytes put so far (R4) in the invariant.

## Part 2 · `BoundedLog`'s `len_exec`, `cap_exec` and `put`

Statement: `BoundedLog { buf: Vec<u8>, cap: usize }` implements `Sink` with `contents() == buf@`
and `cap() == cap as nat` (frozen). Write `len_exec`, `cap_exec` and `put`, and not `put_all`.
`BoundedLog` needs no well-formedness predicate (`buf.len() <= cap`): `put_all` requires
`contents().len() <= cap()`, and `put` requires room. A second impl, for `Closed` (a sink with
`cap() == 0`), is frozen whole: it inherits `put_all` as well.

### Inheriting the default

**R6 · calling an inherited default method on a concrete type** changes the **context**:
`c.fill_two()` has the trait's contract, and since `Cup`'s spec fn bodies are known there,
`level()` and `limit()` unfold to its fields. `Cup` writes only `level_exec`, `limit_exec` and
`fill_one` (each with the trait's contract as its goal, as in M061); `fill_two` and the other
default methods are inherited, already verified. Placeholders: `Cup { ml: u32, max: u32 }` with
`level() == ml` and `limit() == max`.

| Experiment | Verifier |
|---|---|
| probe `assert(c.level() == 3);` | ✓ known |
| probe `assert(c.limit() <= 0xffff_ffff);` | ✓ known |
| off R6 `c.fill_two();` | ✗ postcondition `final(c).ml == 5` |

## Part 3 · `fill_four`

Statement: on an empty `BoundedLog` of capacity 4, with at least 4 bytes in `xs`, put bytes until
the log is full and return how many: exactly 4, the first 4 of `xs`.

### Worked combination

**W2 · R6 with a disjunction:** fill a `Cup` at 3 of 5 toward 10 with the inherited `fill_toward`.
Its last ensures says "reached 10, or full"; with `level() <= limit() == 5`, only "full" is
possible, so `ml == 5`. The verifier does the case split by itself.

| Experiment | Verifier |
|---|---|
| off W2 `c.fill_toward(10);` | ✗ postcondition `final(c).ml == 5` |
| probe `assert(c.ml == 10 \|\| c.ml == c.max);` | ✓ known |

`fill_four` has the same shape: `k == xs.len()` (then the room bound gives `k <= 4`, so `k == 4`)
or the log is full (so `k == 4`). The ensures `contents().len() <= cap()` of `put_all` is what rules
out the first case's `k > 4`.

## Traps

- **A default body knows nothing about any impl** (R1). `contents()` and `cap()` have no body in
  it; every fact comes from `requires`, the invariants, and the `ensures` of the calls it makes.
- **The capacity is forgotten in the loop** (R3). `put` keeps `cap()`, but the loop changes `self`,
  so without `self.cap() == old(self).cap()` in the invariant the ensures about `cap()` fails.
- **"No room" is not "full"** (R5). The negated guard gives `len >= cap`; the invariant
  `contents().len() <= cap()` (the `requires`, restated) makes it `len == cap`.
- **Test the room in the guard** (R2), through `len_exec()`/`cap_exec()`: `contents()` and `cap()`
  are spec fns and cannot appear in exec code. Without the test, `put`'s requires fails.
- **`subrange` takes `int`**: write `xs@.subrange(0, k as int)` with `k: usize`.
- **Don't add a method without a body to `Sink`** (say, one with `put_all`'s contract, for each impl
  to prove). The frozen `impl Sink for Closed` does not have it, so the file no longer compiles: at
  the pin Verus stops with a panic `no entry found for key`, and `verus --no-verify` shows
  `missing ... in implementation`. A helper with a body in the trait is fine: it too is verified
  once, for any `Self`.
- **Don't write `put_all` in the impl.** It is inherited, with its contract. (Overriding it is
  legal, but the trait's contract then has to be proved again for `BoundedLog`.)
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a method every impl gets | a body in the trait: `fn m(&mut self, …) requires … ensures … { … }` | R1 |
| what a default body may use | its `requires`, the invariants, the `ensures` of the methods it calls | R1 |
| test an abstract spec value in exec code | call the exec readers in the guard: `while k < n && self.level_exec() < self.limit_exec()` | R2 |
| a value of `self` that the loop must keep | `invariant self.f() == old(self).f()` | R3 |
| "what was there, followed by the first k of xs" | `invariant v == old_v + xs@.subrange(0, k as int)` | R4 |
| "no room" means "full" after the loop | `invariant self.level() <= self.limit()` | R5 |
| use the default on a concrete type | call it, `c.fill_two()`; the trait's ensures unfold to the fields | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
