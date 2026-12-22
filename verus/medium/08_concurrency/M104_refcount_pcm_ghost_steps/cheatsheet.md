# M104 · Reference-count ghost algebra: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `requires`/`ensures`, `&mut` parameters with `old`/`final`, enums with
`match` and `is`, `Option`, `spec fn`, `proof fn`, trait impls. M097 and M098 introduce `Resource`
and resource algebras; the entries below explain again what this problem uses. **New here:** an
authority that *counts* its fragments. You choose the `valid` that ties the two together, and the
count and its tokens change only together: raise the count and make a token in one update, lower the
count and use up a token in one update.

**Terms.** A **reference count** is the number of live handles to a shared object. Rust's `Arc` keeps
it in an atomic integer: `clone` adds 1, `drop` subtracts 1. A **resource algebra** (RA) describes
ghost state (proof-only, absent from the compiled program) that several holders share in pieces. Its
**carrier** is the type of the pieces. `op(a, b)` is what the holders of `a` and `b` have together,
and `valid(x)` says whether `x` can exist. The **unit** is the piece that holds nothing. An RA with
a unit is a **PCM** (partial commutative monoid). A `Resource<P>` is a tracked (uncopyable) piece
with a value `r.value()` at a location `r.loc()` (a `Loc`, vstd's name for one ghost object): all
pieces at one location, op-ed together, are valid. The **authority** is the one piece that knows the
whole count; the pieces it counts are **fragments**, called tokens here. A **frame** of a piece `a`
is any piece `c` that other holders may have next to it: `op(a, c)` is valid. An update from `a` to
`b` is **frame-preserving** when every frame of `a` is also a frame of `b`, so it cannot make
another holder's piece impossible.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M104` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, pointing into `resource/algebra.rs`, "at the end of the function body" of `valid_op`; the tree shows `old(a).valid()` | your `valid` accepts a combination but refuses a part of it | a bound that still holds when tokens are held elsewhere: "at most", not "exactly" (R1) |
| precondition not satisfied at `Resource::alloc(v)`; the tree shows `tmp%.valid()` | `v` is not valid under your `valid` | allocate a valid piece, or fix `valid` (R1, R2) |
| precondition not satisfied at `r.split(left, right)`; the tree compares the parts of `r`'s value and `op(tmp%, tmp%)` | `r.value()` is not `op(left, right)` | first update `r` to that combination (R3) |
| precondition not satisfied at `r.update(new)`, pointing to vstd's `resource/pcm.rs` | not frame-preserving: some piece fits next to `r.value()` but not next to `new` | raise the count together with the token (R3), or join the token before lowering the count (R4) |
| precondition not satisfied at `a.join(b)` or `a.validate_2(b)` | the two locations are not known to be equal | the `requires` that ties them (R4, R6) |
| postcondition not satisfied on a bound (`n >= 1`) or on `false` | the pieces are held, but nobody asked what their being valid means | `validate` the joined piece (R5), or `validate_2` (R6) |
| E0308 `mismatched types`, "expected `nat`, found `int`" | `n - 1` is an `int` | `(n - 1) as nat` |
| E0596 `cannot borrow *f as mutable, as it is behind a & reference` | `f.validate_2(a)` with the shared piece first | call it on the `&mut` piece: `a.validate_2(f)` |
| E0507 `cannot move out of *a which is behind a mutable reference` | `join`, `split` and `update` consume the piece, and here it is only borrowed | `validate_2`, which borrows (R6) |

In the trees `old(n)` is the parameter `n`, `clip(nat, e)` is `e as nat`, `x.0` is the content of
`Some(..)`, and `tmp%` is an argument computed before the call.

---

## Part 1 · `valid`

Statement: write the body of `valid` for the frozen carrier `RcC`. A piece is `Bad`, or
`Ok { auth, frags }` with an optional authority and a number of tokens. `op` and `unit` are given,
and the law proofs may stay empty. Parts 2–5 hold for one `valid` only.

**R1 · the body of `valid`** changes the **goal list** and the **context**. The law `valid_op`, "if
`op(x, y)` is valid, so is `x`", is a goal about it. And wherever a piece is validated (R5, R6), your
`valid` is the fact that becomes known. A piece must stay valid when a part of it is handed to
another holder, so a bound "at most" passes the law and "exactly" does not. A piece without the
authority does not know the count, so there is no number of tokens it can be refused for.
Placeholders: `Bus`, where the driver's piece `driver(n)` knows that `n` people are aboard and a
ticket `couple(1)` stands for two of them; `exact`, a draft that wants everybody on a ticket.

| Experiment | Verifier |
|---|---|
| probe `assert(Bus::op(driver(5), couple(2)) == Bus::At { people: Some(5), pairs: 2 });` | ✓ known |
| probe `assert(Bus::op(driver(5), couple(2)).valid());` | ✓ known |
| probe `assert(Bus::op(driver(5), couple(3)).valid());` | ✗ unknown |
| probe `assert(couple(100).valid());` | ✓ known |
| probe `assert(Bus::op(driver(5), driver(5)).valid());` | ✗ unknown |
| probe `assert(exact(Bus::op(driver(4), couple(2))));` | ✓ known |
| probe `assert(exact(driver(4)));` | ✗ unknown |

The last two together are a counterexample to `valid_op`: `exact` accepts the driver with two
tickets, and refuses the driver once the tickets are held by someone else.

## Part 2 · `new_rc`

Statement: make a new count, `auth(1)`, and its one token, `frag(1)`, at the same location.

**R2 · `Resource::alloc(v)`, then `.split(left, right)`** change the **context**. `alloc` needs
`v.valid()` (a **goal**) and gives a tracked piece holding `v` at a new location. `split` needs
`value() == op(left, right)` (a **goal**), consumes the piece and gives two pieces at its location.
Pieces that belong together must start as one: two `alloc`s give two locations, which are not known
to be equal. Placeholders: `driver(2)` with one ticket `couple(1)`.

| Experiment | Verifier |
|---|---|
| probe `let tracked d = Resource::alloc(driver(2)); let tracked c = Resource::alloc(couple(1)); assert(d.loc() == c.loc());` | ✗ assertion `assert(d.loc() == c.loc());` |
| probe `let tracked bad = Resource::alloc(Bus::At { people: Some(1), pairs: 1 });` | ✗ precondition `let tracked bad = Resource::alloc(Bus::At { people: Some(1), pairs: 1 });` |

## Part 3 · `clone_tok`

Statement: consume the authority `auth(n)`; return `auth(n + 1)` and one token `frag(1)`, both at the
same location as before.

**R3 · `d.update(new)`** changes the **goal**, then the **context**. Its `requires` is
`frame_preserving_update(d.value(), new)`, which the verifier proves from the bodies of `op` and
`valid`. Then `d` is gone and a piece holding `new` is at the same location. A new ticket is made by
raising the count and adding the ticket in **one** update; then `split` (R2) hands the ticket out.
Placeholders: `d: Resource<Bus>` holding `driver(n)`.

| Experiment | Verifier |
|---|---|
| off R3 `d.value() == driver(n),` | ✗ precondition `let tracked both = d.update(Bus::At { people: Some(n + 2), pairs: 1 });` |
| probe `let tracked (d2, c) = d.split(driver(n + 2), couple(1));` | ✗ precondition `let tracked (d2, c) = d.split(driver(n + 2), couple(1));` · ✘ `d.value().people == op(tmp%, tmp%).people` |
| probe `let tracked both = d.update(Bus::At { people: Some(n), pairs: 1 });` | ✗ precondition `let tracked both = d.update(Bus::At { people: Some(n), pairs: 1 });` |
| probe `let tracked d2 = d.update(driver(n + 2));` | ✓ known |

The third row forges a ticket: the other holders may already have tickets for all `n` people. The
last row raises the count and makes no ticket. That is allowed (a count that is too high harms
nobody), but no ticket comes out of it.

## Part 4 · `drop_tok`

Statement: consume the authority `auth(n)` and one token at the same location; return
`auth(n - 1)` there, and prove `n >= 1`.

**R4 · `a.join(b)` before the update** changes the **context**: both pieces are consumed, and one
piece at that location holds `op(a.value(), b.value())`. Its `requires`, equal locations, is a
**goal**. Lowering the count of the driver's piece alone is not frame-preserving: someone else may
hold a ticket for the two people who leave. With the ticket inside the piece, nobody else holds it,
and the same update passes. Placeholders: `d` holding `driver(n)`, `c` holding `couple(1)`.

| Experiment | Verifier |
|---|---|
| off R4 `d.loc() == c.loc(),` | ✗ precondition `let tracked both = d.join(c);` |
| off R4 `c.value() == couple(1),` | ✗ precondition `both.update(driver((n - 2) as nat))` |
| probe `assert(both.value() == Bus::At { people: Some(n), pairs: 1 });` | ✓ known |
| probe `let tracked d2 = d.update(driver((n - 2) as nat));` | ✗ precondition `let tracked d2 = d.update(driver((n - 2) as nat));` |

**R5 · `r.validate()`** changes the **context**: `r.value().valid()` becomes known. `r` is only
borrowed. On a joined piece this says something about the two pieces together; validating each
of them alone does not. Placeholders: `both`, the driver's piece joined with one ticket.

| Experiment | Verifier |
|---|---|
| off R5 `both.validate();` | ✗ postcondition `n >= 2,` |
| probe `assert(n >= 2);` | ✗ unknown |
| probe `d.validate(); c.validate(); assert(n >= 2);` | ✗ assertion `assert(n >= 2);` |
| probe `d2.validate(); assert(n >= 2);` | ✗ assertion `assert(n >= 2);` |

In the last row the ticket was already used up by the update to `(n - 2) as nat`. For `n < 2` that
cast gives some unspecified `nat`, which is a valid count, so validating afterwards says nothing
about `n`.

### Worked combination

**W1 · R4 + R5, twice over:** two couples leave together. Join both tickets into the driver's piece,
validate it, then update to the lowered count.

| Experiment | Verifier |
|---|---|
| off W1 `all.validate();` | ✗ postcondition `n >= 4,` · ✘ `old(n) >= 4` |

Only the bound fails: the update still verifies without it. If `n < 4`, the joined piece is
invalid, so it has no frames, and every update of it is frame-preserving.

## Part 5 · `no_third`

Statement: the authority `auth(1)`, as a tracked `&mut`, and a piece `frag(2)`, as a tracked `&`, at
one location cannot both exist: prove `false`.

**R6 · `a.validate_2(b)`** (`a` a tracked `&mut`, `b` a tracked `&`) changes the **context**: it adds
`op(a.value(), b.value()).valid()`. Neither piece is consumed, and `a` is unchanged. Its `requires`,
equal locations, is a **goal**. When your `valid` rejects that op, the known fact is false, and
every goal follows. Placeholders: `d` holding `driver(3)`, `c` holding `couple(2)`.

| Experiment | Verifier |
|---|---|
| off R6 `old(d).loc() == c.loc(),` | ✗ precondition `d.validate_2(c);` |
| off R6 `d.validate_2(c);` | ✗ postcondition `false,` |

## Traps

- **`valid` always true passes the laws.** Every law and every update holds, but the count means
  nothing: `drop_tok` fails on `n >= 1` and `no_third` on `false`.
- **"Exactly n tokens" breaks `valid_op`.** The authority alone, with its tokens held elsewhere,
  would be invalid (R1). Accepting `Bad` breaks the same law.
- **"Fewer than n tokens" is too strict.** The laws, `clone_tok`, `drop_tok` and `no_third` all
  verify with it. Only `new_rc` refuses it: count 1 with its one token must exist.
- **Do not `alloc` a token for an existing count.** The new piece is at another location
  ("postcondition not satisfied" on `out.1.loc() == a.loc()`).
- **`create_unit(loc)` gives a piece at an existing location, but an empty one:**
  "postcondition not satisfied" on `out.1.value() == frag(1)`.
- **Validate before the update in `drop_tok`.** Afterwards the token is gone (R5).
- **`n - 1` on a `nat` is an `int`.** Write `auth((n - 1) as nat)`; `auth(n - 1)` is E0308.
- **A token can be thrown away.** Tracked values may be dropped, so a program that never calls
  `drop_tok` still verifies. The count stays too high: a leak, never a use after free. No
  checkpoint catches it.
- **No atomic here.** The steps say how the ghost count changes. Tying it to a real counter needs an
  atomic whose invariant holds the authority, with each step in the same instant as the atomic add
  or subtract.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| say which pieces can exist | `open spec fn valid(self) -> bool { match self { … } }` | R1 |
| a bound the law `valid_op` accepts | "at most", never "exactly" | R1 |
| an authority and its fragment at one new loc | `let tracked both = Resource::alloc(v); both.split(left, right)` | R2 |
| raise the count and make a token | `let tracked both = d.update(raised count with one token);` then `split` | R3 |
| lower the count | `let tracked both = d.join(c); both.update(lowered count)` | R4 |
| learn a bound from two owned pieces | `both.validate();` after the join, before the update | R5 |
| learn a fact from two borrowed pieces | `a.validate_2(b);` (`a: &mut`, `b: &`, same `loc()`) | R6 |
| a `nat` from a subtraction | `(n - 1) as nat` | R4 |
| imports | `use vstd::resource::pcm::{PCM, Resource}; use vstd::resource::algebra::ResourceAlgebra;` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
