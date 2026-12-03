# E064 · Struct with a type invariant: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, structs, `u32`/`u64` and their overflow
checks, `spec fn`, `proof { }` blocks. Rust modules: `mod m { … }`, `pub` items, private fields.
**New here:** `#[verifier::type_invariant]` and `use_type_invariant` (for `&self` and for a `self`
taken by value), the invariant goal at every struct literal, and `pub closed spec fn` observers
that hide private fields outside their module.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E064` checks that.
Some probes fail with a message that is not a proof goal (a struct literal that breaks the
invariant, a Rust ownership error); their rows read `✗ unknown` followed by Verus's message.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow on `x.hi - x.lo` (✘ `0 <= x.hi - x.lo`) | the subtraction may go below 0: the invariant `lo <= hi` of `x` is not known here | `proof { use_type_invariant(x); }` before the subtraction (R1) |
| constructed value may fail to meet its declared type invariant (with `type invariant declared here` on `inv`) | a struct literal `T { … }` whose fields are not shown to satisfy `inv`; the ✔/✘ tree shows `tmp%.inv()` unfolded (`tmp%` is the new value) | order the fields so `inv` holds (R3), or get the old value's `inv` first (R4, W1) |
| error[E0382]: use of moved value: `self` | `use_type_invariant(self)` on a by-value `self` moved it into the proof block; this is a Rust error, so nothing was verified | `use_type_invariant(&self)` (R4) |
| type invariant function `…::inv` is not visible to this program point | `use_type_invariant` outside the module that declares the (private) `inv` | call it inside the module, and export what clients need through a pub fn's `ensures` (R2) |
| assertion failed on `t.level() …` outside the module | the observer is `closed`: outside its module its body is hidden | state the fact in the `ensures` of a pub fn inside the module (R2) |

After a failed check Verus assumes the fact it could not prove and goes on. So one missing
`use_type_invariant` gives one error (the overflow, or the literal), not also a postcondition error.

---

## Part 1 · `width`

Statement: `Interval` has private fields `lo hi: u64` inside `mod iv` and the type invariant
`inv`: `lo <= hi`. The spec fns `lo()` and `hi()` return the fields as `int`. `width(&self)` returns
`hi - lo`.

### Using the invariant

**R1 · `#[verifier::type_invariant]` and `use_type_invariant(self)`** change the **context**.
`#[verifier::type_invariant]` on a `spec fn inv(self) -> bool` inside the struct's `impl` declares
`inv` as a property of every value of the type that exec code can hold. Verus guarantees it by
checking every construction (R3), but it does **not** put `inv` into the context by itself: for a
value you are handed, `inv` is unknown until you write `proof { use_type_invariant(x); }`. From
that line on, `x.inv()` is known, and through it `level <= cap`, so the `u32` subtraction
`cap - level` cannot go below 0. For `&self`, pass `self` (it is already a reference).
Placeholders: `Tank` with private fields `level cap: u32` and `inv`: `level <= cap`; `want: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.level <= self.cap);` | ✗ unknown |
| off R1 `proof { use_type_invariant(self); }` | ✗ overflow `want <= self.cap - self.level` · ✘ `0 <= self.cap - self.level` |
| probe `assert(self.inv());` | ✓ known |

The first probe sits above the step: there the invariant is not known yet, although every `Tank`
satisfies it.

### Observers over private fields

**R2 · `pub closed spec fn` observers** change the **context** depending on where you are.
`pub` makes the spec fn usable in other modules' specs; `closed` keeps its body visible only
inside its own module. Inside `mod tank`, `level()` unfolds to `self.level as int`, so an `ensures`
about `level()` is a fact about the field. Outside, the body is hidden: a client knows only what
the `ensures` of the module's pub fns say, and cannot even ask for `inv`. This is what makes the
fields private for proofs as well as for code. Placeholders: `Tank`, a client `t: &tank::Tank`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.level() == self.level as int);` | ✓ known |
| probe `assert(t.level() >= 0);` | ✗ unknown |
| probe `assert(t.level() <= t.cap());` | ✗ unknown |
| probe `proof { use_type_invariant(t); }` | ✗ unknown: type invariant function inv is not visible to this program point |

The first probe is inside the module, the other three in `r2_outside`, outside it.

## Part 2 · `new`

Statement: `new(a, b)` returns the interval whose `lo()` is the smaller of `a, b` and whose `hi()`
is the larger.

### Building a value

**R3 · a struct literal** `Tank { level: l, cap: c }` adds a **goal**: `inv` for the new value,
here `l <= c`. This check at every construction is what lets R1 assume `inv` for any value later.
A failure reads "constructed value may fail to meet its declared type invariant". No
`use_type_invariant` is needed when the fields alone make `inv` true. Placeholders: `cap: u32`.

| Experiment | Verifier |
|---|---|
| probe `let bad = Tank { level: 1, cap: 0 };` | ✗ unknown: constructed value may fail to meet its declared type invariant |
| probe `let full = Tank { level: cap, cap };` | ✓ known |

## Part 3 · `extend`

Statement: `extend(self, d)` takes the interval by value and returns one with the same `lo()` and
`hi()` raised by `d`, given `hi() + d <= u64::MAX`.

### A `self` taken by value

**R4 · `use_type_invariant(&self)`** changes the **context** as R1 does, for a method that takes
`self` by value. `use_type_invariant` wants a reference. Passing `self` itself moves it into the
proof block, and Rust then rejects every later use of `self`: the file does not compile, so
nothing is verified. Placeholders: `Tank`.

| Experiment | Verifier |
|---|---|
| probe `proof { use_type_invariant(self); }` | ✗ unknown: Rust error E0382, use of moved value self |
| off R4 `proof { use_type_invariant(&self); }` | ✗ overflow `self.cap - self.level` · ✘ `0 <= self.cap - self.level` |

### Worked combinations

**W1 · R3 + R4:** a by-value method that builds a new value whose `inv` depends on the old one.
Draining `d <= level()` gives the literal `Tank { level: self.level - d, cap: self.cap }`, whose
`inv`, `level - d <= cap`, needs the old `level <= cap`: so `use_type_invariant(&self)` comes
first. The probe is that literal above the `use_type_invariant` line. (Commenting out the
`use_type_invariant` line itself gives the same error on the last literal.)

| Experiment | Verifier |
|---|---|
| probe `let early = Tank { level: self.level - d, cap: self.cap };` | ✗ unknown: constructed value may fail to meet its declared type invariant |

The exercise: R1 in `width`, R3 in `new`, and W1's pattern in `extend`.

## Traps

- **The invariant is not assumed by itself** (R1). Every value satisfies it, but Verus adds it to
  the context only at a `use_type_invariant` line.
- **By-value `self` needs `&self`** (R4): `use_type_invariant(self)` moves `self`, and the error is a
  Rust compile error, not a verification failure.
- **One error, not two.** Without `use_type_invariant` in `extend`, only the literal fails; Verus
  then assumes `inv` and the `ensures` pass. Fix the reported error first.
- **`new` cannot use the invariant**: there is no old value. The fields must make `inv` true on
  their own, so each branch of the split builds its own literal (R3).
- **Only a `u64` overflow is left for `requires`.** In `extend`, `hi + d` fits by the `requires`;
  `lo <= hi + d` comes from the old `inv`.
- **`&mut self` methods and type invariants.** Writing a field through `&mut self`, such as
  `self.v.push(x)`, is rejected ("this function should be marked no_unwind"). That is why
  `extend` takes `self` by value and returns a new value. Structs whose fields are mutated in
  place use a `wf()` predicate in `requires`/`ensures` instead.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| declare an invariant of every value of a struct | `#[verifier::type_invariant] spec fn inv(self) -> bool { … }` in its `impl` | R1 |
| use the invariant of `x` (a reference, or `&self`) | `proof { use_type_invariant(x); }` | R1 |
| spec fns over private fields that clients can mention | `pub closed spec fn f(self) -> int { self.field as int }` in the struct's module | R2 |
| tell clients a fact about a value | an `ensures` on a pub fn inside the module | R2 |
| build a value | a literal `T { … }` whose fields satisfy `inv` | R3 |
| use the invariant of a by-value `self` | `proof { use_type_invariant(&self); }` | R4 |
| build a new value from an old one | `use_type_invariant(&self)` first, then the literal | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
