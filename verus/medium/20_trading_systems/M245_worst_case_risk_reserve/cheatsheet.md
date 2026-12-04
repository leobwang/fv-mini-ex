# M245 · Worst-case exposure reserve: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else` and `match`, `i64`/`u64` and
their overflow checks, structs, `&mut` parameters with `old`/`final`, `spec fn`, `proof { }`
blocks; `Side` and the exec `match` on it from E140. **New here:** `#[verifier::type_invariant]` on
a struct changed through `&mut self`, `use_type_invariant(&*self)`, `pub closed spec fn` observers
in a pub fn's contract, the invariant check at every field assignment (so the order of two
field assignments matters), `i128` widening for a test that mixes `i64` and `u64`.

**The model (frozen):** all quantities are integer shares. `position` (`i64`) is what the trader
holds now: positive is long, negative is short. `open_buys` and `open_sells` (`u64`) are the shares
in resting orders that have not filled. Risk is **worst case**: every open order is counted as if
it fills.

| Quantity | Meaning | Kept by the invariant |
|---|---|---|
| `position + open_buys` | the position if every open buy fills | `<= max_long` |
| `position - open_sells` | the position if every open sell fills | `>= -max_short` |
| `max_long`, `max_short` | the limits, fixed for the gate's life | `<= 10^9` |

From the invariant: `-10^9 <= position <= 10^9` (since `open_buys, open_sells >= 0`), and each open
total is at most `2 * 10^9`. Nothing more is needed for any `u64` or `i64` step in the exercise.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M245` checks that.
Some probes fail with a message that is not a proof goal (a type invariant check, a rejected
contract); their rows read `✗ unknown` followed by Verus's message.
To try a step of the exercise on its own, copy the file and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| value may fail to meet its declared type invariant after assignment (on `self.f`, with `type invariant declared here` on `inv`) | right after this field assignment, the new value is not shown to satisfy `inv`; the tree marks the conjunct not proved | `use_type_invariant(&*self)` first (R1), a test that rules the bad case out (W1), or a different order of assignments (R3) |
| possible arithmetic underflow/overflow, ✘ `0 <= … max_long - … open_buys` | a `u64` difference that can go below 0 (a "room" computed in `u64`) | compare in `i128` instead (R4) |
| possible arithmetic underflow/overflow, ✘ `… open_buys + qty < 18446744073709551616` | the field is not known to be bounded | `use_type_invariant(&*self)` first (R1) |
| postcondition not satisfied, under `ok <==> match side { … }` | the test does not compute the spec's condition exactly (often `<` for `<=`) | write the test as the ensures formula, widened (R4) |
| postcondition not satisfied, on `final(self).f() == old(self).f() + …` | that field was not assigned, so it kept its old value | assign it (R3, W1) |
| disallowed: field expression for an opaque datatype | a pub fn's `requires`/`ensures` names a private field | use the observer: `old(self).f()` (R2) |
| this type is not a datatype | `use_type_invariant(self)` in a `&mut self` method: `self` is a mutable reference | `use_type_invariant(&*self)` (R1) |
| note: recommendation not met: value may be out of range of the target type (on `qty as i64`) | a note, not an error: the cast is not shown to fit, so its value is clipped (`clip(i64, qty)` in trees) | bound `qty` first: here `use_type_invariant(&*self)` (R1) gives `qty <=` the open total `<= 2 * 10^9` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees: `mut_ref_current(self)` is `self`'s current value in the body, and
`mut_ref_current(old(self))` / `mut_ref_future(old(self))` are `old(self)` / `final(self)` in an
`ensures`. `old(qty)` is the argument `qty` as passed. `(side matches Side::Buy)` prints as
`if old(side) is Buy { true } else { false }`, the spec `match` on `side` as
`if old(side) is Buy { … } else { … }`, a spec `<==>` as `==` (so `ok <==> match side { … }` reads
`ok == if old(side) is Buy { … } else { … }`), `-x` as `0 - x`, and `a as i64` as `clip(i64, a)`.

---

## Part 1 · `try_reserve`

Statement: a new order of `qty <= 10^9` shares on `side` asks for room. `ok` is true exactly when
the worst case after adding it stays within that side's limit: for a Buy
`position + open_buys + qty <= max_long`, for a Sell `position - open_sells - qty >= -max_short`.
If `ok`, `qty` joins that side's open total; otherwise nothing changes.

### Using the invariant

**R1 · `#[verifier::type_invariant]` and `proof { use_type_invariant(&*self); }`** change the
**context**. `#[verifier::type_invariant]` on `spec fn ok(self) -> bool` in the struct's `impl`
makes `ok` a property of every value exec code can hold. Verus does **not** put it into the context
by itself: for the value you are handed, `ok` is unknown until `use_type_invariant` asks for it. In
a `&mut self` method `self` is a mutable reference, and `use_type_invariant` wants a shared one:
`&*self`. Placeholders: `Window` with private fields `lo hi: u64` and `ok`: `lo <= hi`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.lo <= self.hi);` | ✗ unknown |
| probe `proof { use_type_invariant(self); }` | ✗ unknown: this type is not a datatype (Verus stops before verifying) |
| off R1 `proof { use_type_invariant(&*self); }` | ✗ overflow `let n = self.hi - self.lo;` · ✘ `0 <= (mut_ref_current(self)).hi - (mut_ref_current(self)).lo` |

The first probe sits above the step: there the invariant is not known yet, although every
`Window` satisfies it.

### Observers in a pub contract

**R2 · `pub closed spec fn` observers** change the **context**. A `pub fn`'s `requires` and
`ensures` must make sense wherever the function can be called, so they may not name a private
field; they name an observer such as `low()` instead. Inside the struct's own module (here the
whole file) the observer's body is known, so `low()` **is** `self.lo as int`: a `requires` about
`self.low()` is a fact about the field `lo` in the body, and an `ensures` about `final(self).low()`
is a goal about `lo` at the return. In the guide, `requires k <= self.low()` is what keeps
`self.lo - k` from going below 0. Placeholders: `Window`, `k: u64`.

| Experiment | Verifier |
|---|---|
| off R2 `k <= self.low(),` | ✗ overflow `self.lo - k` · ✘ `0 <= self.lo - k` |
| probe `k <= self.lo,` | ✗ unknown: disallowed: field expression for an opaque datatype (Verus stops before verifying) |
| probe `assert(self.low() == self.lo as int);` | ✓ known |

### Each assignment is an invariant check

**R3 · `self.f = e;`** adds a **goal** to the **goal list** at that line: the invariant of the new
value. The check happens at **every** field assignment, not once at the end of the method. When two
fields change one at a time, the state between the two assignments must satisfy the invariant too,
so the order matters: to slide a window right, raise `hi` before `lo` (the first probe raises `lo`
first). A whole-struct assignment `*self = Window { lo: …, hi: … };` changes both fields in one
step and is checked once, on the finished value, so with it the order does not arise (the second
probe). The first probe is this entry's main experiment: uncomment it and Verus reports the check
at that very line, although `hi` is raised two lines later. The step shows the other half of the
rule: a field you do not assign keeps its old value. Placeholders: `Window`, `d: u64` with
`high() + d <= u64::MAX`.

| Experiment | Verifier |
|---|---|
| probe `self.lo = new_lo;` | ✗ unknown: value may fail to meet its declared type invariant after assignment (the probe line raises `lo` while `hi` is still old) |
| probe `*self = Window { lo: new_lo, hi: new_hi };` | ✓ known (both fields change at once; one check, on the new value) |
| off R3 `self.lo = new_lo;` | ✗ postcondition `final(self).low() == old(self).low() + d` · ✘ `(mut_ref_future(old(self))).low() == (mut_ref_current(old(self))).low() + old(d)` |

### A test that mixes signed and unsigned

**R4 · widening to `i128`** changes the **goal**. Exec arithmetic needs both sides in one type. In
`i64`, `x + a as i64` can overflow, and in `u64` a "room" `lim - a` can go below 0. Every `i64` and
every `u64` fits in `i128`, and so does a sum or difference of a few of them, so
`(x as i128) + (a as i128) <= lim as i128` is the spec's `x + a <= lim` exactly, with no goal of its
own. A negative bound is `-(b as i128)`. Placeholders: `x: i64`, `a lim: u64`.

| Experiment | Verifier |
|---|---|
| probe `let bad = x + a as i64 <= lim as i64;` | ✗ overflow `let bad = x + a as i64 <= lim as i64;` · ✘ `-9223372036854775808 <= x + clip(i64, a)` · ✘ `x + clip(i64, a) < 9223372036854775808` |
| probe `let room = lim - a;` | ✗ overflow `let room = lim - a;` · ✘ `0 <= lim - a` |

### Worked combination

**W1 · R1 + R3 + R4:** a camera dolly on a rail with ends at `-half` and `+half` cm. `x: i64` is
where it stands, `queued: u64` the total length of queued moves to the right. The right end is a
hard bumper the dolly must never touch, so the invariant keeps the worst case **strictly** inside:
`x + queued < half` (with `x >= -half` and `half <= 10^9`). `w1_queue_right(d)` accepts one more
move of `d` cm exactly when the worst case after it still stops short of the bumper. R1 bounds
`queued` (`queued < half - x <= 2 * 10^9`): before the R1 line `queued + d` may overflow, after it
it cannot (the first two probes). R4 makes the test exact. R3 checks the invariant at the one
assignment; the test just passed gives the new `x + queued < half`, and R1 gives the other
conjuncts, which the move does not touch. In `u64`, a room `half - queued` underflows once the dolly
stands left of centre (the third probe). The step: an accepted move that is not recorded fails the
pinned `ok ==>` clause.

| Experiment | Verifier |
|---|---|
| probe `let early = self.queued + d;` | ✗ overflow `let early = self.queued + d;` · ✘ `(mut_ref_current(self)).queued + d < 18446744073709551616` |
| probe `let sum = self.queued + d;` | ✓ known |
| probe `let room = self.half - self.queued;` | ✗ overflow `let room = self.half - self.queued;` · ✘ `0 <= (mut_ref_current(self)).half - (mut_ref_current(self)).queued` |
| off W1 `self.queued = self.queued + d;` | ✗ postcondition `ok ==> final(self).queued_right() == old(self).queued_right() + d` · ✘ `(mut_ref_future(old(self))).queued_right() == (mut_ref_current(old(self))).queued_right() + old(d)` |

The exercise is W1 with two sides, and neither is W1's bound as written. The Buy arm is an upper
limit like W1's, but one the trader may reach (`position + open_buys + qty <= max_long`, not `<`).
The Sell arm is a lower limit, with a negative bound (`position - open_sells - qty >= -max_short`).
Take each comparison from the `ensures`, then widen it as R4 does.

## Part 2 · `on_fill`

Statement: `qty` shares of `side`'s open orders fill, with `qty` at most that side's open total. They
leave the open total and enter the position: a Buy adds `qty`, a Sell subtracts it. The limits
never change.

A fill leaves its own side's worst case unchanged and moves the other side's away from its
limit. For a Buy, `(position + qty) + (open_buys - qty)` is `position + open_buys`, while
`position - open_sells` rises by `qty`, away from `-max_short`; a Sell is the mirror image. So no
test is needed, only R1 first and R3's rule for the two assignments: of the two orders, pick the
one whose middle state is still a valid gate, checking both conjuncts of the invariant. R3 shows the rule on a
window that slides right; here work out which of the two fields must move first, in each arm.
`qty as i64` is exact, because R1 gives `qty <= ` the open total `<= 2 * 10^9`. The order question
comes from assigning the fields one at a time: a whole-struct assignment
`*self = RiskGate { position: …, open_buys: …, open_sells: …, max_long: …, max_short: … };` is
checked once, on the finished value, so it passes whichever field you think of first. Both are
correct solutions; the field-by-field one is the one that shows R3's rule.

## Part 3 · `on_cancel`

Statement: `qty` open shares of `side` are cancelled, with `qty` at most that side's open total.
They leave the open total; the position and the limits do not change.

A cancel only lowers the worst case. Each arm is one assignment, and its invariant check (R3)
follows from the old invariant, once R1 has asked for it.

## Traps

- **The invariant is not assumed by itself** (R1). Every method starts with
  `proof { use_type_invariant(&*self); }`; without it the first assignment fails its invariant
  check, and `open + qty` or `position + qty as i64` may overflow.
- **`use_type_invariant(self)` in a `&mut self` method** is rejected ("this type is not a
  datatype"). Write `&*self`.
- **The order of two field assignments is part of the proof** (R3). In `on_fill`, assigning the
  fields one at a time in the wrong order passes through a state that breaks a limit, and Verus
  reports it at that assignment, even though the final state is fine. A whole-struct assignment
  `*self = RiskGate { … };` is checked once, on the finished value, so it has no middle state and
  no order to get wrong.
- **Exec `-` can underflow.** A "room" such as `max_long - open_buys` in `u64` goes below 0 when the
  trader is short (open buys can exceed `max_long` then), and it ignores the position anyway. Compare
  the whole worst case in `i128` (R4).
- **A boundary is part of the spec.** Reaching a limit exactly is allowed: `<=` for Buy, `>=` for
  Sell. With `<`, an order that exactly fills the limit is rejected, and the `ok <==>` clause fails.
- **"Always reject" fails.** `ok <==> …` pins `ok` both ways, so returning `false` (the stub) fails
  whenever there is room.
- **An unassigned field keeps its old value** (R3). So does a field on the other side: a Buy
  changes only `open_buys` (and `position` in a fill), and the ensures say so.
- **Contracts use observers** (R2). In your own `assert`s inside the methods you may use either the
  fields or the observers: inside this file they are the same.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use the invariant of the gate in a `&mut self` method | `proof { use_type_invariant(&*self); }` | R1 |
| bound a field before `f + d` or `x as i64` | `use_type_invariant(&*self)` first, then the sum | R1 W1 |
| a pub contract about a private field | `old(self).f()` / `final(self).f()`, with `pub closed spec fn f(self) -> int { self.f as int }` | R2 |
| change two fields without breaking the invariant in between | assign first the field whose change keeps the invariant alone | R3 |
| change several fields with one invariant check | `*self = T { f: …, g: … };` (checked once, on the new value) | R3 |
| a field the spec says changes | assign it: an unassigned field keeps its old value | R3 |
| test `x + a <= lim` with `x: i64`, `a lim: u64` | `(x as i128) + (a as i128) <= lim as i128` | R4 |
| a negative bound in that test | `(x as i128) - (b as i128) >= -(lim as i128)` | R4 |
| reserve room: test, then one assignment | `if <exact i128 test> { self.f = self.f + d; true } else { false }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
