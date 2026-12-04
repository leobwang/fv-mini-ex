# M098 · Design a write-once register algebra: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old`/`final`,
enums with `match` and `is`, `spec fn`, `proof fn`, trait impls. From M086: tracked parameters and
results, `let tracked`. From M097: `Resource<P>` over a given algebra, pieces at one `Loc`, and
`split`, `join` and `validate` on them. **New here:** designing your own resource algebra
(`valid`, `op` and `unit` in `impl ResourceAlgebra` and `impl PCM` for an enum), with the laws as
goals; calling `Resource::alloc` yourself; a frame-preserving update (`update`); `split` on a
duplicable piece; and `validate_2` on two pieces, one of them borrowed.

**Terms.** A **write-once register** is a cell that is set once and then only read, like Rust's
`OnceCell` or a configuration value fixed at boot. A **resource algebra** (RA) describes ghost
state that is split into pieces held by different owners. Its **carrier** is the type of the
pieces (here an enum). `valid(x)` says whether a piece `x` can exist. `op(a, b)`, also written
`a · b`, is what two holders of `a` and `b` have together; when two pieces may not be held at once,
`op` returns an invalid piece. A **PCM** (partial commutative monoid) is an RA with a **unit**
`unit()`, the piece that holds nothing: `op(x, unit()) == x`. The **laws** Verus checks are:
`op` associative and commutative, `valid_op` (if `op(a, b)` is valid, so is `a`), `op_unit` and
`unit_valid`. A `Resource<P>` is a tracked piece with a value `r.value()` and a location
`r.loc()` (a `Loc`): pieces at one location are parts of one ghost object. A **frame** of a piece
`a` is any piece `c` that another holder may have next to it, that is, `op(a, c)` is valid. A
**frame-preserving update** from `a` to `b` keeps every frame of `a` a frame of `b`, so no other
holder's piece becomes impossible. A piece `x` is **duplicable** when `op(x, x) == x`: holding two
copies is the same as holding one.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M098` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, pointing into `resource/algebra.rs` or `resource/pcm.rs`, "at the end of the function body" of `associative`, `commutative` or `op_unit` | your `op` breaks that law. The ✔/✘ tree spells out the law on your op, e.g. `op(old(self), unit()) == old(self)` | the missing unit arm, or a pair whose result depends on the order (R1) |
| precondition not satisfied at `Resource::alloc(v)`; the tree prints `tmp%.valid()` | `v` is not valid under your `valid` | allocate a valid piece, or fix `valid` (R2) |
| precondition not satisfied at `r.update(new)`; the tree prints `frame_preserving_update(r.value(), tmp%)` and its `forall \|c\|` | some piece may sit next to `r.value()` but not next to `new` | update only a piece that excludes the others (R3), or fix `op` |
| precondition not satisfied at `r.split(left, right)` (vstd clause `self.value() == P::op(left, right)`) | `r.value()` is not `op(left, right)`: e.g. an exclusive piece split into two copies | split into pieces whose `op` is `r.value()` (R4) |
| precondition not satisfied at `a.validate_2(b)` | `a` and `b` are not known to be at one location | the `requires` that ties the locations (R5) |
| postcondition not satisfied on `false` or `x == y` | the pieces' combination is not known to be valid, or your `op` lets them coexist | `a.validate_2(b)` (R5) or `r.validate()` (M097), and a `valid`/`op` that makes them invalid |
| `disallowed: constructor for a non-visible datatype` (or `pattern constructor`) | an `open spec fn` in a trait impl names a variant of a private enum (`unit` or `op`; an `open` valid that only uses `is` is accepted) | `closed spec fn` (R1) |
| `open/closed is required for implementations of non-private traits` | a bare `spec fn` in the impl | write `closed spec fn` |
| E0596 `cannot borrow *b as mutable, as it is behind a & reference` | `b.validate_2(a)` on the shared piece | call it on the `&mut` piece: `a.validate_2(b)` |

In the trees, a by-value parameter `x` prints as `old(x)`, and `tmp%` is an argument computed
before the call (`op(tmp%, tmp%)` in a `split` failure is `op(left, right)`; `tmp%` in an
`alloc` or `update` failure is the value you passed). These errors point into vstd's
`resource/pcm.rs` without printing its source line; the tree is the clause.

---

## Part 1 · the algebra (`impl ResourceAlgebra for Once`, `impl PCM for Once`)

Statement: write the bodies of `valid`, `op` and `unit` for the frozen carrier
`Once { Unit, Pending, Written(u64), Invalid }`. The law proofs may stay empty. The design is
right when Parts 2–7 verify: each of them fixes some entries of `op`'s table, and Part 7 fixes
which variant is the invalid one.

### Writing a resource algebra

**R1 · `impl ResourceAlgebra for T` and `impl PCM for T`** change the **goal list**: each law
(`associative`, `commutative`, `valid_op`, `op_unit`, `unit_valid`) is a proof fn whose `ensures`,
stated in vstd, is a goal about your `valid`, `op` and `unit`. Write `op` as a `match (a, b)`
whose first two arms return the other piece when one side is the unit, then the other pairs, then
`_ =>` the invalid piece if there is one: the solver then proves every law with an empty body.
`op` and `unit` must be `closed` because the carrier is private and they name its variants; a
`valid` that only tests `is` may be `open`, and `closed` keeps the three uniform. Inside the file
a closed body is still known, so `op` on concrete pieces is computed. Placeholders:
`Score { NoScore, Best(u8) }`, slips that say "the best score is at least n", where two slips
together say the larger n and every piece is valid; `Seat { Nobody, Held(u8), Double }`, where
one person holds the seat; `draft_op`, Score's op without the `(x, Score::NoScore)` arm.

| Experiment | Verifier |
|---|---|
| probe `assert(Score::op(Score::Best(4), Score::Best(9)) == Score::Best(9));` | ✓ known |
| probe `assert(Score::op(Score::Best(4), Score::Best(4)) == Score::Best(4));` | ✓ known |
| probe `assert(Seat::op(Seat::Held(4), Seat::Held(5)).valid());` | ✗ unknown |
| probe `assert(Score::op(Score::Best(4), Score::unit()) == Score::Best(4));` | ✓ known |
| probe `assert(draft_op(Score::Best(4), Score::NoScore) == Score::Best(4));` | ✗ assertion `assert(draft_op(Score::Best(4), Score::NoScore) == Score::Best(4));` · ✘ `!(draft_op(Best(4), NoScore) is NoScore)` |

The third probe is false: two held seats make `Double`. The last one is why both unit arms are
needed. With only `(NoScore, x) => x`, a pair `(x, NoScore)` falls through to `_`. Used as an
`op`, a draft like this makes `associative`, `commutative` and `op_unit` fail (measured on the exercise's solution, without its `(x, Once::Unit)` arm: three
"postcondition not satisfied" errors that point into vstd, each "at the end of the function
body" of that law).

**Reading the clients as a table.** In the exercise, each client fixes some entries of `op`:

| Client | needs |
|---|---|
| `new_register` | `Pending` valid |
| `write` | every frame of `Pending` is a frame of `Written(v)` |
| `dup` | `op(Written(v), Written(v)) == Written(v)` |
| `agree` | `op(Written(x), Written(y))` invalid when `x != y` |
| `no_double_write` | `op(Pending, Written(v))` invalid |
| `invalid_never_held` | `Invalid` not valid (so `unit()`, which is valid, is not `Invalid`) |

## Part 2 · `new_register`

Statement: return a fresh resource holding `Pending`.

### Allocating

**R2 · `Resource::alloc(v)`** changes the **goal**, then the **context**. Its `requires`
`v.valid()` is a goal. Afterwards you hold a tracked `Resource` `r` with `r.value() == v` at a new
location `r.loc()`. Nothing is known about that location, so it is not known to be the location
of any piece you already hold. Placeholders: `p: Resource<Score>`, `c: u8`; `Seat::Double`.

| Experiment | Verifier |
|---|---|
| probe `let tracked bad = Resource::alloc(Seat::Double);` | ✗ precondition `let tracked bad = Resource::alloc(Seat::Double);` |
| probe `let tracked q = Resource::alloc(Score::Best(c)); assert(q.loc() == p.loc());` | ✗ assertion `assert(q.loc() == p.loc());` |

The second probe is why `write` and `dup` cannot allocate their results: their `ensures` ask for
`r`'s location.

## Part 3 · `write`

Statement: `r` (owned) holds `Pending`; return a piece at the same location holding `Written(v)`.

### A frame-preserving update

**R3 · `r.update(new)`** changes the **goal**, then the **context**. It consumes `r` and returns a
piece at the same location holding `new`. Its `requires` is
`frame_preserving_update(r.value(), new)`: every piece `c` that may sit next to `r.value()` (that
is, `op(r.value(), c)` is valid) may also sit next to `new`. The verifier proves it from `op`'s
body. A piece that excludes every other non-unit piece can change freely: a `Seat` holder can
move to another seat number. Where every combination is valid, as for `Score`, every update
passes, even one that lowers a slip: an algebra protects only what its invalid pieces exclude.
Placeholders: `s: Resource<Seat>`, `n: u8`; `p: Resource<Score>` holding `Best(5)`.

| Experiment | Verifier |
|---|---|
| off R3 `s.value() is Held,` | ✗ precondition `s.update(Seat::Held(n))` |
| probe `let tracked p2 = p.update(Score::Best(0));` | ✓ known |

Without the `requires`, `s` may be `Nobody`, and next to `Nobody` someone else may hold the seat:
`Held(m)` is a frame of `Nobody` but not of `Held(n)`. In the exercise, `Pending` must be a piece
with no frame but the unit, like a held seat. Then going from `Pending` to `Written(v)` is
frame-preserving even though `Written(v)` is duplicable.

## Part 4 · `dup`

Statement: `r` (owned) holds `Written(v)`; return two pieces at `r`'s location, both `Written(v)`.

### Splitting a duplicable piece

**R4 · `r.split(left, right)`** changes the **goal**, then the **context**. Its `requires`
`r.value() == op(left, right)` is a goal. It returns two pieces at `r`'s location holding `left`
and `right` (M097 split a count into two smaller counts). A piece `x` with `op(x, x) == x` (a
score slip) splits into two copies of itself. A seat does not, since `op(Held(3), Held(3))` is
`Double`. Any piece splits into itself and the unit. Placeholders: `p: Resource<Score>`, `c: u8`;
`s: Resource<Seat>` holding `Held(3)`.

| Experiment | Verifier |
|---|---|
| off R4 `p.value() == Score::Best(c),` | ✗ precondition `p.split(Score::Best(c), Score::Best(c))` · ✘ `op(tmp%, tmp%) is NoScore` |
| probe `let tracked (s1, s2) = s.split(Seat::Held(3), Seat::Held(3));` | ✗ precondition `let tracked (s1, s2) = s.split(Seat::Held(3), Seat::Held(3));` · ✘ `op(tmp%, tmp%) is Held` |
| probe `let tracked (s1, s2) = s.split(Seat::Held(3), Seat::Nobody);` | ✓ known |

## Part 5 · `agree`

Statement: `a` (a tracked `&mut`) and `b` (a tracked `&`) are at one location and hold
`Written(x)` and `Written(y)`. Prove `x == y`, leaving `a` as it was.

### Validating two pieces together

**R5 · `a.validate_2(b)`** (`a` a tracked `&mut`, `b` a tracked `&` at the same location) changes
the **context**. It adds `op(a.value(), b.value()).valid()`, and `a` is unchanged
(`*final(a) == *old(a)`). Its `requires`, equal locations, is a **goal**. Two pieces that `op`
makes invalid cannot both be held, so from them the verifier learns `false`. Placeholders:
`a`, `b`: `Resource<Seat>`, both `Held`.

| Experiment | Verifier |
|---|---|
| off R5 `old(a).loc() == b.loc(),` | ✗ precondition `a.validate_2(b);` |
| off R5 `a.validate_2(b);` | ✗ postcondition `false,` |
| probe `assert(*a == *old(a));` | ✓ known |

In `agree`, the same call adds `op(Written(x), Written(y)).valid()`. Your `op` makes that piece
invalid unless `x == y`, so `x == y` follows.

## Part 6 · `no_double_write`

Statement: a `Pending` piece and a `Written(v)` piece at one location cannot both be held: prove
`false`. No new entry: R5 again, with your `op` making `Pending · Written(v)` invalid.

### Worked combination

**W1 · R3 + R5:** move to seat number `n`, then learn what any other piece at this location holds.
After the update the moved piece is still `Held` and at the same location, so `validate_2`
against the other piece says that piece is `Nobody`: no one else holds the seat.

| Experiment | Verifier |
|---|---|
| off W1 `s.loc() == other.loc(),` | ✗ precondition `out.validate_2(other);` |
| off W1 `out.validate_2(other);` | ✗ postcondition `other.value() == Seat::Nobody,` · ✘ `old(other).value() == Nobody` |

The exercise's `no_double_write` is the same reasoning with `Pending` in the place of a held seat
and a receipt in the place of the other holder.

## Part 7 · `invalid_never_held`

Statement: a piece holding `Invalid` cannot be held: prove `false` from `r: &Resource<Once>`. No
new entry: `r.validate()` from M097 (its R4) adds `r.value().valid()`, and your `valid` rejects
`Invalid`. This client is what pins the names: without it, a design with the roles of `Unit` and
`Invalid` swapped (`unit()` returning `Invalid`, `valid` rejecting `Unit`, `op` returning `Unit`
for clashes) passes every law and every other client.

## Traps

- **Both unit arms.** `op` must return the other piece when *either* side is the unit. A missing
  `(x, Unit) => x` arm makes three laws fail, and their errors point into vstd's `algebra.rs` and
  `pcm.rs`, at the end of your law proof. Read the ✔/✘ tree under them: it is the law with your
  `op` filled in.
- **`closed`, not `open`, for `op` and `unit`.** `Once` is private, so an `open spec fn` that
  names a variant (`Once::Unit`, or a pattern in `op`) is rejected before verification. An
  `open` `valid` written with `is` only is accepted. A bare `spec fn` in the impl is rejected
  ("open/closed is required").
- **A too-generous `valid` passes the laws.** With `valid` returning `true` for everything, every
  law holds, but the algebra means nothing: `agree` fails on `x == y`, and `no_double_write` and
  `invalid_never_held` on `false`.
- **Receipts that do not clash.** `Written(x) · Written(y) = Written(x)` breaks `commutative`
  (the tree: `op(old(a), old(b)).0 == op(old(b), old(a)).0`) and `agree` on `x == y`.
  The larger of `x` and `y` (Score's op) is lawful, and only `agree` fails.
- **Unit and Invalid swapped.** Only `invalid_never_held` fails (Part 7): the laws and the other
  clients do not tell the two apart.
- **Two Pendings.** If `op(Pending, Pending)` is valid, a second writer could exist, and the
  update in `write` is no longer frame-preserving: "precondition not satisfied" at `r.update(..)`.
- **`alloc` makes a new location.** Results that must stay at `r.loc()` come from `update` or
  `split`, never from `alloc` (R2).
- **`validate_2` is called on the `&mut` piece.** `b.validate_2(a)` with `b: &Resource` is E0596.
- **Tracked values can be dropped.** An unused piece is not an error; the `ensures` are what
  make the pieces come back.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an algebra on a private enum `T` | `impl ResourceAlgebra for T { closed spec fn valid(self) -> bool {..} closed spec fn op(a: Self, b: Self) -> Self {..} proof fn associative(..) {} .. }` | R1 |
| a unit | `impl PCM for T { closed spec fn unit() -> Self {..} proof fn op_unit(self) {} proof fn unit_valid() {} }` | R1 |
| an `op` whose laws prove themselves | `match (a, b) { (U, x) => x, (x, U) => x, …, _ => Bad }` | R1 |
| imports | `use vstd::resource::pcm::{PCM, Resource}; use vstd::resource::algebra::ResourceAlgebra;` | |
| a fresh piece | `Resource::alloc(v)` (needs `v.valid()`; new location) | R2 |
| change a piece | `r.update(new)` (needs a frame-preserving update; same location) | R3 |
| two pieces from one | `r.split(left, right)` (needs `r.value() == op(left, right)`) | R4 |
| copy a duplicable piece | `r.split(x, x)` with `op(x, x) == x` | R4 |
| learn that two pieces fit together | `a.validate_2(b);` (`a: &mut`, `b: &`, same `loc()`) | R5 |
| learn that one piece is valid | `r.validate();` | M097 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
