# E090 · Write the type invariant: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** E064 and E089: `#[verifier::type_invariant]` with a given body, `use_type_invariant`,
`pub closed spec fn` observers over private fields. `u32`/`u64` overflow checks and widening with
`as u64`. **New here:** writing the invariant's body yourself, from both sides: strong enough for
every method that uses it, weak enough for every struct literal that must prove it. Also the
division-by-zero goal of exec `/`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E090` checks that.
Some probes fail with a message that is not a proof goal (a struct literal that breaks the
invariant, a division by zero); their rows read `✗ unknown` followed by Verus's message.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow on `x.a - x.b` or `x.a + x.b` | an exec `+`/`-` on fields may leave the type's range: nothing known about the fields bounds it | a line in the invariant that bounds it (R2), and `use_type_invariant(x)` before the operation (R1) |
| possible division by zero | the divisor of an exec unsigned `/` or `%` is not known to be nonzero | a fact `0 < d` from the `requires` or, for a field, from the invariant (R4, R2) |
| constructed value may fail to meet its declared type invariant (with `type invariant declared here` on `inv`) | a struct literal whose fields are not shown to satisfy `inv`; the ✔/✘ tree shows the failing line of `inv` with `tmp%` for the new value | a weaker invariant, if this literal is one the spec must allow (R3); otherwise a missing fact before the literal |
| assertion failed | the asserted fact is not known there | the step that would supply it (R1) |
| postcondition not satisfied | what is known at the end does not imply that `ensures` clause | the method body (the stub's placeholder returns a wrong value) |

After a failed check Verus assumes the fact it could not prove and goes on, so each missing fact
gives one error, not a cascade.

---

## Part 1 · `inv`

Statement: `Progress` has private fields `done total: u32` and the observers `done()` and
`total()`, the fields as `int`. You write the body of its `#[verifier::type_invariant]` spec fn
`inv`. The methods `new`, `remaining` and `percent` below must then verify with it.

### What the invariant gives a method

**R1 · `proof { use_type_invariant(self); }`** changes the **context**: from that line on, `inv`
of the value you are handed is known, and through `inv` every fact its body states. Before the
line nothing is known about the fields, although every value satisfies `inv`. For `&self`, pass
`self`. Placeholders: `Window` with private fields `start len: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.start + self.len <= u32::MAX);` | ✗ unknown |
| off R1 `proof { use_type_invariant(self); }` | ✗ overflow `self.start + self.len` · ✘ `self.start + self.len < 4294967296` |

The probe sits above the step: the fact is in `inv`, but not in the context yet.

### Writing the body

**R2 · the body of the `#[verifier::type_invariant]` spec fn** changes the **context** of every
method that calls R1: whatever the body says is all R1 adds. So write it from the methods' side.
List the exec goals in the methods that no `requires` covers (an overflow, an underflow, a
division), and write each fact that discharges one as a line `&&& F` (a conjunction, one conjunct
per line). A body that is too weak (`true`, or a missing line) leaves those goals unproved.
Placeholders: `Window`; `r2_last` returns `start + len - 1`, computed as
`self.start + (self.len - 1)`.

| Experiment | Verifier |
|---|---|
| off R2 `&&& 0 < self.len` | ✗ overflow `self.start + (self.len - 1)` · ✘ `0 <= self.len - 1` |
| off R2 `&&& self.start + self.len <= u32::MAX` | ✗ overflow `self.start + self.len` · ✗ overflow `self.start + (self.len - 1)` · ✘ `self.start + self.len < 4294967296` |

The second line serves two methods (`r1_end` and `r2_last`), so removing it breaks both: the
invariant is shared by every method of the type.

### What every literal must prove

**R3 · a struct literal** `Window { start: s, len: l }` adds a **goal**: `inv` of the new value,
proved from what is known at the literal, in a constructor its `requires`. So the body cannot be
too **strong** either: every line must follow from what each constructor knows. `false` is the
extreme: no value satisfies it, so every literal fails (that is the exercise's stub). The ✔/✘ tree
names the failing line, with `tmp%` for the new value. Placeholders: `r3_new(start, len)` with
`requires 0 < len, start + len <= u32::MAX`.

| Experiment | Verifier |
|---|---|
| probe `&&& self.len <= 100` | ✗ unknown: constructed value may fail to meet its declared type invariant |
| probe `&&& false` | ✗ unknown: constructed value may fail to meet its declared type invariant |
| probe `let bad = Window { start, len: 0 };` | ✗ unknown: constructed value may fail to meet its declared type invariant |

The first two probes are inside `inv`: one line too many, and the literal in `r3_new` fails. The
third builds a value the invariant rightly forbids.

### Division

**R4 · exec `a / b` on unsigned integers** adds a **goal**: `b != 0`, reported as "possible division
by zero". There is no overflow goal. For a parameter, a `requires` gives it; for a field, the
invariant must (R2). Placeholders: `total n: u32` with `requires 0 < n`.

| Experiment | Verifier |
|---|---|
| probe `let bad = total / (n - 1);` | ✗ unknown: possible division by zero |

## Part 2 · `new`

Statement: `new(done, total)` builds the `Progress` with these fields, for any `done <= total` with
`0 < total`.

One literal from the two arguments. Its `inv` goal (R3) is proved from the `requires` alone: there
is no old value to ask for an invariant. If `inv` asks for more than the `requires` give, this
literal is where it fails.

## Part 3 · `remaining`

Statement: `remaining()` returns `total - done`.

`use_type_invariant(self)` (R1), then the `u32` subtraction, which is safe only through the line of
`inv` that R2 made you write for it.

## Part 4 · `percent`

Statement: `percent()` returns `done * 100 / total`, rounded down, as a `u64`.

`use_type_invariant(self)` (R1), then widen to `u64` before multiplying, then divide; the divisor's
goal (R4) is discharged by the other line of `inv`.

The exercise: R2 and R3 decide `inv` (strong enough for Parts 3 and 4, weak enough for Part 2), R1
brings it into each method, R4 is the second goal it must cover.

## Traps

- **Too weak and too strong both fail, in different places.** A missing line shows up in a method
  (underflow, division by zero); an extra line shows up in `new` (the literal). Read the error's
  location to know which way to move.
- **`false` verifies every method.** With the stub, `remaining` and `percent` would be fine after
  R1: from `false` anything follows. Only `new` catches it. Never judge an invariant by the methods
  alone.
- **The invariant is fixed by the spec, not by taste.** `new` accepts every `done <= total` with
  `0 < total`, and the methods need exactly those two facts, so there is one right invariant up to
  rewording. A stronger one such as `done < total` fails in `new`.
- **Guarding the division does not help.** `if self.total == 0 { 0 } else { … }` still fails the
  `ensures`: spec `x / 0` is not known to be 0. The invariant must rule out `total == 0`.
- **`done * 100` overflows in `u32`.** Widen first: `self.done as u64 * 100`.
- **The invariant is not assumed by itself** (R1): write `use_type_invariant(self)` in every method
  that needs it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use the invariant of `&self` | `proof { use_type_invariant(self); }` | R1 |
| an invariant with several facts | `#[verifier::type_invariant] spec fn inv(self) -> bool { &&& F1 &&& F2 }`, one `&&&` per line | R2 |
| find the facts | one per exec goal (overflow, underflow, division) in a method that only the fields can discharge | R2 |
| check the invariant is not too strong | every line must follow from each constructor's `requires` | R3 |
| build a value | a literal `T { … }` whose fields satisfy `inv` | R3 |
| divide by a field | `inv` states `0 < field`; exec `a / b` needs `b != 0` | R4 |
| multiply a `u32` without overflow | widen first: `x as u64 * 100` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
