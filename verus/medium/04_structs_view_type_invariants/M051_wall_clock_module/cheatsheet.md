# M051 · Wall clock behind a module: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is the guide item marked **Rn** there:
the type invariant `inv` for R1, function **rn_…** for the others (R3 also marks `zero`). Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, structs, `u8`/`u16` and overflow checks,
`spec fn`, `proof { }` blocks, `&mut self` with `old(self)`/`final(self)`; Rust modules
(`mod m { pub … }`, private fields); `impl View` and `self@` (M049). **New here:** writing a
`#[verifier::type_invariant]` yourself, `use_type_invariant` on `&self` and on `&mut self`, field
assignments that re-check the invariant, and a client outside the module that sees only contracts.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M051` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| constructed value may fail to meet its declared type invariant | a struct literal (also `*self = S { .. }`) whose fields are not known to satisfy `inv` | change the fields, or weaken `inv` if it is false for a value you must build (R1) |
| value may fail to meet its declared type invariant after assignment | after this one field assignment `self.f = e`, `inv` of the whole struct is not known; the ✘ marks the conjunct | `use_type_invariant(&*self)` first, so the other fields' bounds are known (R4, R5), or bound `e` |
| this type is not a datatype | `use_type_invariant(self)` with `self: &mut S` | `use_type_invariant(&*self)` (R4) |
| type invariant function … is not visible to this program point | `use_type_invariant` outside the struct's module | work from the `ensures` of the module's pub fns (R3) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | a `use_type_invariant` line (R2), or a stronger `inv` (R1) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | widen first (`x as u16`), or get a bound from `inv` (R2) |
| precondition not satisfied | at a call, the callee's `requires` is not known | an `ensures` of an earlier call that gives it (R3) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes the value of `self` at the start of a `&mut self` method as
`mut_ref_current(self)`, and `x as u16` as `clip(u16, x)`.

---

## Part 1 · `inv`

Statement: `Clock` holds `h` and `m`, both `u8`, in private fields of `mod clock`. Its view `c@`
is the number of minutes since midnight, `60 * h + m`, as a `nat`. You write the body of the
type invariant `inv`, which must be true of every time of day from 00:00 to 23:59, and only of
those. The given `is_time_of_day` checks the second half: its `ensures` are `h < 24` and `m < 60`,
on the fields, and its body only asks for `inv` (R2). A bound on the view alone,
`60 * h + m < 1440`, is too weak for it: it allows `h = 0, m = 150`. `advance` checks the first
half, since it must be able to build every time of day.

### Writing the invariant

**R1 · the body of `#[verifier::type_invariant] spec fn inv(self) -> bool`** is a choice, and it
changes the **context** of every method that asks for it (R2, R4) and the **goal list** of every
place that builds or changes a value (literals, R5's assignments). Write one conjunct per line
with `&&&`, so each can be toggled on its own. Too weak, and a method that needs a bound fails;
too strong (the stub's `false`), and building a value fails. Placeholders: `Length` with private
fields `ft: u16` (feet) and `inch: u8`, view `12 * ft + inch` inches, `inv`: `inch < 12` and
`ft < 5000` (so every length is below 60000 inches and fits in `u16`).

| Experiment | Verifier |
|---|---|
| off R1 `&&& self.inch < 12` | ✗ postcondition `r < 60000` · ✗ overflow `let t = 59999 - (12 * self.ft + self.inch as u16);` · ✗ overflow `self.inch = self.inch + 1;` · ✘ `r < 60000` |
| off R1 `&&& self.ft < 5000` | ✗ postcondition `r < 60000` · ✗ overflow `12 * self.ft` · ✗ overflow `12 * self.ft + self.inch as u16` (both in `r2_total`) · ✗ overflow `59999 - (12 * self.ft + self.inch as u16)` · ✗ overflow `(12 * self.ft + self.inch as u16)` · ✗ overflow `12 * self.ft` (all three on `r4_complement`'s `let t` line) · ✘ `clip(u16, 12 * self.ft) + clip(u16, self.inch) < 65536` |
| probe `&&& false` | ✗ unknown: constructed value may fail to meet its declared type invariant, at `zero`'s literal |

Each toggle shows where that conjunct is used: `inch < 12` bounds the inches in `r2_total`,
`r4_complement` and `r5_add_inch`; `ft < 5000` keeps `12 * ft` inside `u16`. Verus checks each
`+ - *` on its own, so one line can give up to three overflow errors, each underlining a different
subexpression.

## Part 2 · `minutes`

Statement: `minutes(&self)` returns the view as a `u16`, and promises `r < 1440`. `midnight()` is
given: the literal `Clock { h: 0, m: 0 }`, whose view is `0`. So is `is_time_of_day`, whose body
is the proof line that `minutes` needs too.

### Using the invariant of `&self`

**R2 · `proof { use_type_invariant(self); }`** in a `&self` method changes the **context**: from
that line on, `inv` of `self` is known, and with it the bounds of the fields. Before it nothing
bounds them, although every value satisfies `inv`. Inside the module the closed view's body is
known, so `self@` is the fields' formula. Arithmetic on two `u8` fields stays in `u8`, so widen
each one first (`self.inch as u16`). Placeholders: `Length`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.inch < 12);` | ✗ unknown |
| off R2 `proof { use_type_invariant(self); }` | ✗ overflow `12 * self.ft` · ✗ overflow `12 * self.ft + self.inch as u16` · ✗ postcondition `r < 60000` · ✘ `clip(u16, 12 * self.ft) + clip(u16, self.inch) < 65536` |
| probe `let bad: u8 = 30 * self.inch;` | ✗ overflow `let bad: u8 = 30 * self.inch;` · ✘ `30 * self.inch < 256` |

The first probe sits above the step. The last one computes in `u8`: even with `inch < 12`,
`30 * inch` can reach 330.

### What a client knows

**R3 · the `ensures` of a pub fn** is everything a client outside the module learns. Outside
`mod ruler` the view's body is hidden, and so is `inv`: `use_type_invariant` is refused there. So
a fact the client needs, such as `zero()@ == 0` or `r < 60000` for `r2_total`, must be an
`ensures` clause; this changes the client's **context** after each call. The exercise's frozen
`client` relies on `minutes`' two clauses in the same way. Placeholders: `Length`, a client
`r3_client` below the module.

| Experiment | Verifier |
|---|---|
| off R3 `r@ == 0,` | ✗ assertion `assert(t == 1);` · ✗ precondition `a.r5_add_inch();` |
| probe `proof { use_type_invariant(&a); }` | ✗ unknown: type invariant function … is not visible to this program point |
| probe `assert(a@ == 1);` | ✓ known |

Without `zero`'s `ensures`, the client knows nothing about `a@`: not the `requires` of
`r5_add_inch` (`a@ + 1 < 60000`), and not the final value.

## Part 3 · `advance`

Statement: `advance(&mut self, k)` with `k < 1440` moves the clock forward `k` minutes, wrapping
past midnight: `final(self)@ == (old(self)@ + k) % 1440`, where `%` is the remainder.

### Using the invariant of `&mut self`

**R4 · `proof { use_type_invariant(&*self); }`** changes the **context** as R2 does, in a
`&mut self` method. There `self` is a mutable reference and `use_type_invariant` wants a shared one,
so reborrow it with `&*self`. Assigning the whole struct, `*self = Length { .. };`, is checked like
any literal: its own fields must satisfy `inv`. Placeholders: `Length`; `r4_complement` replaces a
length `x` by `59999 - x`.

| Experiment | Verifier |
|---|---|
| probe `proof { use_type_invariant(self); }` | ✗ unknown: this type is not a datatype (Verus stops before verifying) |
| off R4 `proof { use_type_invariant(&*self); }` | ✗ overflow `59999 - (12 * self.ft + self.inch as u16)` · ✗ overflow `(12 * self.ft + self.inch as u16)` · ✗ overflow `12 * self.ft` (all three on the `let t` line) · ✘ `clip(u16, 12 * (mut_ref_current(self)).ft) + clip(u16, (mut_ref_current(self)).inch) < 65536` |

### Assigning one field at a time

**R5 · a field assignment `self.f = e;`** in a `&mut self` method adds a **goal** right after that
line: `inv` of the whole struct as it now is, the other fields still holding their old values. So
the other fields' bounds must be known, which is what `use_type_invariant(&*self)` gives, and
every single assignment must leave a valid value, even if the next line would repair it. After the
assignments `inv` of the new value is known. Placeholders: `Length`; `r5_add_inch` adds one inch,
carrying into the feet at 11 inches, under `requires old(self)@ + 1 < 60000`.

| Experiment | Verifier |
|---|---|
| probe `self.ft = self.ft;` | ✗ unknown: value may fail to meet its declared type invariant after assignment, on the conjunct `inch < 12` |
| probe `self.inch = 12;` | ✗ unknown: value may fail to meet its declared type invariant after assignment |
| probe `assert(self.ft < 5000 && self.inch < 12);` | ✓ known |

The first probe sits above the `use_type_invariant` line: it writes back the same value, yet fails,
because nothing is known about `inch` there (`ft < 5000` does follow from the `requires`). The
second sits just before `self.inch = 0;`, which would make the value valid again one line later.

### Worked combination

**W1 · R2 + R4 + R5:** add `k` inches. Ask for `inv` (R4), compute the new total `t` in `u16`
with the fields widened (R2), split it into feet `t / 12` and inches `t % 12` (narrowed to `u8`;
`/` and `%` by a literal satisfy `t == 12 * (t / 12) + t % 12`), and assign both fields (R5).
Without the `use_type_invariant` line, the first assignment fails as in R5's first probe.

| Experiment | Verifier |
|---|---|
| probe `assert(t == 12 * (t / 12) + t % 12);` | ✓ known |
| off W1 `self.ft = t / 12;` | ✗ postcondition `final(self)@ == old(self)@ + k` |
| off W1 `self.inch = (t % 12) as u8;` | ✗ postcondition `final(self)@ == old(self)@ + k` |

The exercise is W1 with a wrap: take the new total `% 1440` before splitting it into hours and
minutes, so the hours stay below 24.

## Traps

- **The invariant is not assumed by itself** (R2, R4). Every `Clock` satisfies it, but Verus adds
  it to the context only at a `use_type_invariant` line.
- **`&mut self` needs `&*self`** (R4): `use_type_invariant(self)` there stops Verus with "this type
  is not a datatype".
- **Every field assignment is checked on its own** (R5). Right after `self.h = …`, `inv` must hold
  with the old `m`, so `m < 60` must be known: without `use_type_invariant(&*self)`, advance fails
  with "value may fail to meet its declared type invariant after assignment" even though the code
  is right. Assigning the whole struct, `*self = Clock { h: …, m: … };`, checks only the new fields.
- **How a type invariant constrains mutation** (pinned Verus): a plain field assignment is allowed and re-checks
  `inv` right after it, so the order of assignments matters when `inv` links two fields. A `&mut`
  call on a field (`self.v.push(x)`) is rejected outright.
- **Compute in `u16`.** `60 * self.h` on a `u8` overflows from `h = 5` on. Widen each field with
  `as u16` before the arithmetic, and narrow the results with `as u8`: `t / 60 < 24` and
  `t % 60 < 60` fit, so the cast keeps the value.
- **The stub's `false` hides the other holes.** With `inv` false, `use_type_invariant` gives
  anything, so only midnight's literal fails. Fill `inv` first.
- **The client sees only contracts** (R3). It cannot read `h` or `m`, cannot use `inv`, and cannot
  unfold the view: `client` verifies from the `ensures` of `midnight`, `advance` and `minutes`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| declare an invariant of every value of a struct | `#[verifier::type_invariant] spec fn inv(self) -> bool { &&& … &&& … }` | R1 |
| use the invariant of `&self` | `proof { use_type_invariant(self); }` | R2 |
| arithmetic on `u8` fields without overflow | `60 * (self.h as u16) + self.m as u16` | R2 |
| tell a client a fact about a value | an `ensures` on a pub fn inside the module | R3 |
| use the invariant of `&mut self` | `proof { use_type_invariant(&*self); }` | R4 |
| replace the whole value | `*self = S { f: …, g: … };` (only the new fields are checked) | R4 |
| change one field | `self.f = e;` (`inv` re-checked right after, other fields old) | R5 |
| split a total into two digits | `t / 60` and `t % 60`, each `as u8` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
