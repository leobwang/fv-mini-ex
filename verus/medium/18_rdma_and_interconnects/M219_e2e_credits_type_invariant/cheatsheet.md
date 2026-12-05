# M219 · End-to-end credits from lossy ACKs: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, structs, `&mut self` with
`old`/`final`, `u32`/`u64` and overflow checks, `spec fn`, `proof fn`, `proof { }` blocks, and
Rust modules (`mod m { pub ... }`, private fields). **Seen before, repeated here** so the sheet
stands alone: `#[verifier::type_invariant]` with `use_type_invariant` on a `&self` (E064, E090),
`use_type_invariant(&*self)` on a `&mut self` and the invariant re-checked after every field
assignment (E089), `pub closed spec fn` observers in a module (E064), and E135's
`Credits`/`try_consume`, a `bool` result specified with `==` and an early `return false`.
**New here:** two fields tied by the invariant, so the order of their two assignments matters; a
`Ghost<nat>` field set from a `Ghost(now)` parameter; a `proof fn` with a `tracked` parameter that
exports the invariant through closed observers; and a max over ACKs that arrive late.

**The model.** InfiniBand (IB) Architecture Vol 1, RC (reliable connected) transport only. A
**SEND** is a two-sided operation: the bytes land in a buffer that the responder's software
posted in advance, a **receive WQE** (work queue element). If a SEND arrives when no receive WQE
is posted, the responder answers with an **RNR NAK** (receiver not ready, a negative
acknowledgement) and the requester must wait and retransmit. **End-to-end flow control** avoids
that: the responder tells the requester, in the **AETH** (ACK extended transport header) of each
**ACK** (acknowledgement), how many receive WQEs it has, counted from the message that ACK
acknowledges. The message number plus that count is an absolute limit on how many SENDs the
requester may have sent, and the model keeps only that sum, `adv`. ACKs may be lost, sent twice
(a retransmitted request is ACKed again), or, in this model, reordered, so an ACK can carry an old,
smaller `adv`. The requester's state is `sent` (SENDs transmitted) and `limit` (the largest `adv`
seen). `posted` is the responder's true total of receive WQEs: no requester can read it, so it is
a `Ghost` field, seen only by the spec. The type invariant `sent <= limit <= posted` is the whole
argument: every SEND has a WQE waiting.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M219` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| value may fail to meet its declared type invariant after assignment | right after this field assignment, the struct's `inv` is not known to hold. The tree marks `✘` on the conjunct that fails, which may be about a field the line did not touch | ask for the old invariant first (R2), or assign the fields in another order (R4) |
| possible arithmetic underflow/overflow | an exec `-` may go below 0 or a `+` past the type's maximum (`total - taken`, `sent + 1`) | the invariant that bounds it (R1, R2), or a test before the operation |
| postcondition not satisfied | some path ends with a field that the `ensures` describes differently. The tree marks `✘` on the clause | the missing assignment (R3) or the guarded update (R5) |
| this type is not a datatype | `use_type_invariant(self)` on a `&mut self`: `self` is a mutable reference there | write `use_type_invariant(&*self)` (R2) |
| cannot access spec-mode place in executable context | exec code read a `Ghost` parameter | use it only in ghost code: `Ghost(t)` on the right of a ghost field assignment, `ensures`, `proof { }` (R3) |
| expression has mode spec, expected mode proof | `use_type_invariant(x)` in a `proof fn` whose parameter `x` is a spec parameter | declare it `tracked x: &T` (R6) |
| type invariant function … is not visible to this program point | `use_type_invariant` outside the module, where the private `inv` cannot be seen | call a lemma of the module instead (R6) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| note: function body check: not all errors may have been reported | printed beside a real error when a function has several | harmless; fix the error shown and run again |

In the trees Verus writes the current value of a `&mut self` as `mut_ref_current(self)` (inside
the body) or `mut_ref_current(old(self))`, its final value as `mut_ref_future(old(self))`, and a
by-value or `Ghost` parameter `n` as `old(n)`.

---

## Part 1 · `on_ack`

Statement: `Credits` holds `sent`, `limit` and the ghost `posted`, with the type invariant
`sent <= limit <= posted`. An ACK advertises `adv`, and the spec hands over `now`, the responder's
true total when the ACK arrives, with `adv <= now` (the ACK was written at some earlier time) and
`posted <= now` (receive WQEs are only ever added). Afterwards `posted == now`, `limit` is the
max of the old `limit` and `adv`, and `sent` is unchanged. Outside `mod e2e` the fields are read
only through the closed observers `sent_spec()`, `limit_spec()`, `posted_spec()`.

### The invariant of the value you are handed

**R1 · `proof { use_type_invariant(self); }` on a `&self`** changes the **context**. Every value
of a type with a `#[verifier::type_invariant]` satisfies `inv`, but for the value a method is
handed, `inv` is not known until this call adds it. Then the fields' relation is a fact, and here
the `u32` subtraction cannot go below 0. Placeholders: the guide's `Locker { taken, total }` with
the invariant `taken <= total`.

| Experiment | Verifier |
|---|---|
| off R1 `proof { use_type_invariant(self); }` | ✗ overflow `self.total - self.taken` · ✘ `0 <= self.total - self.taken` |

**R2 · `proof { use_type_invariant(&*self); }` on a `&mut self`** changes the **context** the same
way, for the value at the start of the method. On a `&mut self`, `self` is a mutable reference,
not a struct, so the call takes `&*self` (a shared reference to the struct behind it). The fact
stays known after later assignments, as a fact about the old fields. Placeholders: `Locker`,
`r2_clear`, which returns `total - taken` and empties the lockers.

| Experiment | Verifier |
|---|---|
| probe `proof { use_type_invariant(self); }` | ✗ unknown: this type is not a datatype |
| off R2 `proof { use_type_invariant(&*self); }` | ✗ overflow `let r = self.total - self.taken;` · ✘ `0 <= (mut_ref_current(self)).total - (mut_ref_current(self)).taken` |

### Ghost state

**R3 · a `Ghost<nat>` field and a `Ghost(t): Ghost<nat>` parameter** change the **context**.
`self.real = Ghost(t);` is written like exec code, but it is ghost: nothing runs, and afterwards
`self.real@ == t` is known (`@` reads a `Ghost`). The parameter pattern `Ghost(t)` binds `t` as a
spec value: `requires`, `ensures` and ghost assignments may use it, exec code may not. A caller
writes `Ghost(e)` for the argument. Placeholders: the guide's `Meter { ticks, real: Ghost<nat> }`.

| Experiment | Verifier |
|---|---|
| probe `let copy = t;` | ✗ unknown: cannot access spec-mode place in executable context |
| off R3 `self.real = Ghost(t);` | ✗ postcondition `final(self).real_spec() == t,` |

### One field at a time

**R4 · a field assignment on a struct with a type invariant** changes the **goal list**: right
after `self.f = e;`, `inv` of the whole struct is a goal, with every conjunct, also those about
fields the line did not touch. So when two fields move, the first assignment must already leave
`inv` true with the other field still old. The old `inv` (from R2) and the `requires` are what
prove it. Afterwards `inv` of the new value is known. Placeholders: the guide's `Ruler { lo, hi }`
with `lo <= hi`, and `r4_move_to(v)` with `hi <= v`, which moves both ends to `v`: `hi` has to go
first. R4 has no step to comment out: its experiment is the first probe, which puts the wrong
order (`lo` first) in front of the right one.

| Experiment | Verifier |
|---|---|
| probe `self.lo = v;` | ✗ unknown: value may fail to meet its declared type invariant after assignment, on that line (lo would pass hi) |
| probe `assert(self.lo <= self.hi);` | ✓ known |

The second probe sits between the two assignments: `inv` was proved for the value after the first
one, so it is known there.

Two assignments are not the only way. `*self = Ruler { lo: v, hi: v };` replaces the whole struct
in one line, and `inv` is a goal once, for the new value only (the whole-struct rebuild of M052).
The exercise accepts that form too; R4 is about what happens when you assign field by field.

### Out-of-order values

**R5 · a max over values that arrive late or twice** changes the **goal list** of one path only:
the update is guarded, so a late, smaller value takes the empty `else` path and must leave the
field as it was. The spec writes the max as `if x > old { x as nat } else { old }`. Trusting the
latest value fails as soon as it is late. Placeholders: the guide's `Gauge { top }`, the highest
reading received so far.

| Experiment | Verifier |
|---|---|
| probe `self.top = x;` | ✗ postcondition `final(self).top_spec() == if x > old(self).top_spec() { x as nat } else {` |
| off R5 `if x > self.top { self.top = x; }` | ✗ postcondition `final(self).top_spec() == if x > old(self).top_spec() { x as nat } else {` |

### Worked combination

**W1 · R3 + R5:** a flood gauge. `mark` is the highest water reading received so far, and readings
arrive late, twice or not at all. The ghost `peak` is the true highest level so far. A reading `x`
was taken earlier, so `x <= n`, the true peak now. `w1_record(x, Ghost(n))` sets the ghost peak
(R3) and raises `mark` to the max (R5). There is no type invariant on this struct, so the order
of the two lines does not matter here.

| Experiment | Verifier |
|---|---|
| off W1 `self.peak = Ghost(n);` | ✗ postcondition `final(self).peak_spec() == n,` · ✘ `(mut_ref_future(old(self))).peak_spec() == old(n)` |
| off W1 `if x > self.mark { self.mark = x; }` | ✗ postcondition `final(self).mark_spec() == if x > old(self).mark_spec() { x as nat } else {` |

`on_ack` is W1 on a struct whose invariant ties the two fields together: ask for the old invariant
first (R2), then order the two assignments so that each one leaves `sent <= limit <= posted` true
(R4). Which one moves first follows from what is known: the new `limit` may be `adv`, and `adv` is
only known to be `<= now`.

## Part 2 · `try_consume`

Statement: as in E135, `ok == (old(self).avail() > 0)`, where `avail()` is `limit - sent` (an open
spec fn over the closed observers): the sender transmits exactly when it holds a credit. Then
`sent` grows by one. `limit` and `posted` never change here. The `==` rules out "never send".

No new entry: R2 for the old invariant, then E135's shape (test `sent >= limit`, return `false`
there, otherwise add one and return `true`). The trap is R4: `sent + 1 <= limit` follows from the
test, but the assignment re-checks all of `inv`, also `limit <= posted`, which only R2 supplies.

## Part 3 · `lemma_no_rnr`

Statement: for any `Credits` `c`, `c.sent_spec() <= c.posted_spec()`: every SEND transmitted has
a receive WQE posted for it, so no RNR NAK can happen. Outside `mod e2e` this lemma is the only
way to learn it, since the observers are closed and `inv` is private.

**R6 · a `proof fn` with a `tracked` parameter, and its caller** changes the **context**.
Verus has three modes: exec (compiled code), spec (pure math, freely copied, never run) and proof
(ghost code that is checked but not compiled). A **`tracked`** parameter is a proof-mode value:
ghost like spec, but it stands for a real object that obeys Rust's ownership rules, so it cannot
be conjured from nothing. That is why it may carry a type invariant: the value came from code
that had to establish `inv`. An exec value can be passed in a `tracked` position (the caller
really has the object), a spec value cannot. `use_type_invariant(l)` works in a proof fn too, but
only on a `tracked` value: a spec parameter is rejected. Inside the module the closed observers unfold to the fields, so `inv` proves the
lemma's `ensures`. A caller outside the module knows nothing about the closed observers and
cannot call `use_type_invariant` (the private `inv` is not visible there). It calls the lemma, in
a `proof { }` block, passing its exec `&Locker` where `tracked` is expected. Placeholders:
`r6_fits(tracked l: &Locker)` and `r6_client`.

| Experiment | Verifier |
|---|---|
| off R6 `use_type_invariant(l);` | ✗ postcondition `l.taken_spec() <= l.total_spec(),` |
| probe `pub proof fn r6_spec_param(l: &Locker) { use_type_invariant(l); }` | ✗ unknown: expression has mode spec, expected mode proof |
| probe `assert(l.taken_spec() <= l.total_spec());` | ✗ unknown |
| probe `proof { use_type_invariant(l); }` | ✗ unknown: type invariant function `inv` is not visible to this program point |
| off R6 `proof { gym::r6_fits(l); }` | ✗ postcondition `l.taken_spec() <= l.total_spec(),` |

In the exercise the parameter is already `tracked c: &Credits`: the body is the one R6 line.

## Traps

- **`use_type_invariant(self)` on a `&mut self` is rejected** ("this type is not a datatype").
  Write `use_type_invariant(&*self)` (R2).
- **The invariant is not known by itself** for the value a method is handed, in exec code and in
  a proof fn alike. Ask for it (R1, R2, R6).
- **Every field assignment re-checks the whole invariant,** also the conjuncts about fields the
  line does not touch. That is why `try_consume` needs R2 although its test already gives
  `sent + 1 <= limit`: the goal also contains `limit <= posted` (R4).
- **Order the assignments in `on_ack`.** The first assignment must leave `sent <= limit <= posted`
  true with the other field still old. Raising `limit` before `posted` fails, since the new limit
  `adv` is known to be `<= now` but not `<= old posted` (R4). (Rebuilding the whole struct in one
  `*self = Credits { … };` line also verifies and sidesteps the order.)
- **Never trust the latest ACK.** A late or duplicated ACK carries a smaller `adv`. Assigning it
  fails the max in the `ensures`, and also the invariant: the limit could drop below `sent` (R5).
- **`now` is a spec value.** It may appear in `Ghost(now)` on the right of a ghost field
  assignment, never in exec code (R3).
- **`try_consume` is specified with `==`.** "Never send" (always `false`) fails it, as in E135.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the invariant of `self` in a `&self` method | `proof { use_type_invariant(self); }` | R1 |
| the invariant of `self` in a `&mut self` method (old value) | `proof { use_type_invariant(&*self); }` | R2 |
| set a ghost field from a ghost parameter | `fn f(&mut self, Ghost(t): Ghost<nat>)` … `self.g = Ghost(t);` | R3 |
| read a ghost field in a spec | `self.g@` | R3 |
| change two fields tied by the invariant | assign first the one that keeps `inv` true with the other still old | R4 |
| keep the max of out-of-order values | `if x > self.f { self.f = x; }`; spec `if x > old { x as nat } else { old }` | R5, W1 |
| export a private invariant as a public fact | `pub proof fn lem(tracked x: &T) ensures … { use_type_invariant(x); }` in the module | R6 |
| use that fact outside the module | `proof { m::lem(&v); }` (an exec value passes as `tracked`) | R6 |
| a `bool` result that is true exactly when `P` | `ensures ok == P`; `if !P { return false; } … true` | E135 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
