# M104 · Reference-count ghost algebra: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle a step
or uncomment a probe, save, and watch the same errors appear (R1 and R2 have only probes). Generic
annotations are in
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
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save (on a `requires` line, this takes away a fact that a call needs) | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M104` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, pointing into `resource/algebra.rs`, "at the end of the function body" of `valid_op`; the tree shows `old(a).valid()` | your `valid` accepts a combination but refuses a part of it | a `valid` that still holds when a part of the piece is held elsewhere (R1) |
| precondition not satisfied at `Resource::alloc(v)`; the tree shows `tmp%.valid()` | `v` is not valid under your `valid` | allocate a valid piece, or fix `valid` (R1, R2) |
| precondition not satisfied at `r.split(left, right)`; the tree compares the parts of `r`'s value and `op(tmp%, tmp%)` | `r.value()` is not `op(left, right)` | first update `r` to that combination (R2, R3) |
| precondition not satisfied at `r.update(new)`, pointing to vstd's `resource/pcm.rs` | not frame-preserving: some piece fits next to `r.value()` but not next to `new` | ask for less in `new` (R3), or first join the piece that others could be holding (R4) |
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
`valid` is the fact that becomes known. `valid` sees one piece and never the pieces that others hold,
so it must still accept a piece after a part of it was split off to another holder.
Placeholders: `Van`, reservations in a van with 10 places. `boxes(k)` reserves room for `k` boxes (1
place each), `crates(k)` for `k` crates (2 places each), `op` adds two reservations up, and a valid
piece takes at most 10 places. `full` is a draft of `valid` that wants all 10 places reserved.

| Experiment | Verifier |
|---|---|
| probe `assert(Van::op(boxes(3), crates(2)) == Van { small: 3, large: 2 });` | ✓ known |
| probe `assert(Van::op(boxes(6), crates(2)).valid());` | ✓ known |
| probe `assert(boxes(6).valid());` | ✓ known |
| probe `assert(Van::op(boxes(7), crates(2)).valid());` | ✗ unknown |
| probe `assert(full(Van::op(boxes(6), crates(2))));` | ✓ known |
| probe `assert(full(boxes(6)));` | ✗ unknown |

The last two together are a counterexample to `valid_op`: `full` accepts six boxes with two crates,
and refuses the six boxes once the crates are held by someone else. `Van` measures every piece
against the same number, 10. In `RcC` the limit is itself part of a piece, so ask what each kind of
piece can know.

## Part 2 · `new_rc`

Statement: make a new count, `auth(1)`, and its one token, `frag(1)`, at the same location.

**R2 · `Resource::alloc(v)`, then `.split(left, right)`** change the **context**. `alloc` needs
`v.valid()` (a **goal**) and gives a tracked piece holding `v` at a new location. `split` needs
`value() == op(left, right)` (a **goal**), consumes the piece and gives two pieces at its location.
Pieces that belong together must start as one: two `alloc`s give two locations, which are not known
to be equal. Placeholders: `boxes(4)` and `crates(3)`, 10 places together.

| Experiment | Verifier |
|---|---|
| probe `let tracked b = Resource::alloc(boxes(4)); let tracked c = Resource::alloc(crates(3)); assert(b.loc() == c.loc());` | ✗ assertion `assert(b.loc() == c.loc());` |
| probe `let tracked bad = Resource::alloc(Van { small: 5, large: 3 });` | ✗ precondition `let tracked bad = Resource::alloc(Van { small: 5, large: 3 });` |

## Part 3 · `clone_tok`

Statement: consume the authority `auth(n)`; return `auth(n + 1)` and one token `frag(1)`, both at the
same location as before.

**R3 · `r.update(new)`** changes the **goal**, then the **context**. Its `requires` is
`frame_preserving_update(r.value(), new)`, which the verifier proves from the bodies of `op` and
`valid`. Then `r` is gone and a piece holding `new` is at the same location. In a `Van`, the update
is allowed when `new` takes no more places than `r` did: more places could belong to someone else.
`split` (R2) only divides what a piece holds. So first update, once, to a piece that holds
everything you want to hand out, then split it. Placeholders: `r: Resource<Van>` holding `crates(1)`,
exchanged for two pieces `boxes(1)`.

| Experiment | Verifier |
|---|---|
| off R3 `let tracked r = r.update(boxes(2));` | ✗ precondition `r.split(boxes(1), boxes(1))` · ✘ `r.value().small == op(tmp%, tmp%).small` |
| probe `let tracked three = r.update(boxes(3));` | ✗ precondition `let tracked three = r.update(boxes(3));` |
| probe `let tracked one = r.update(boxes(1));` | ✓ known |

The second row takes a place that may be reserved by another holder. The last row gives a place up,
which harms nobody.

## Part 4 · `drop_tok`

Statement: consume the authority `auth(n)` and one token at the same location; return
`auth(n - 1)` there, and prove `n >= 1`.

**R4 · `a.join(b)` before the update** changes the **context**: both pieces are consumed, and one
piece at that location holds `op(a.value(), b.value())`. Its `requires`, equal locations, is a
**goal**. An update is judged by everything that others *could* hold next to the piece. Changing one
box into a crate is not frame-preserving, since the other nine places may be taken. With a second box
inside the piece, at most eight places are held by others, and the same update passes.
Placeholders: `a` and `b`, each holding `boxes(1)`, exchanged for `crates(1)`.

| Experiment | Verifier |
|---|---|
| off R4 `a.loc() == b.loc(),` | ✗ precondition `let tracked a = a.join(b);` |
| off R4 `let tracked a = a.join(b);` | ✗ precondition `a.update(crates(1))` |
| probe `assert(a.value() == boxes(2));` | ✓ known |

**R5 · `r.validate()`** changes the **context**: `r.value().valid()` becomes known. `r` is only
borrowed. On a joined piece this says something about the two pieces together; validating each
of them alone does not. Placeholders: `a` holding `boxes(j)` and `b` holding `crates(k)`; `both`, the
two joined; `empty`, a piece `boxes(j)` after an update to `boxes(0)`.

| Experiment | Verifier |
|---|---|
| off R5 `both.validate();` | ✗ postcondition `j + 2 * k <= 10,` |
| probe `assert(j + 2 * k <= 10);` | ✗ unknown |
| probe `a.validate(); b.validate(); assert(j + 2 * k <= 10);` | ✗ assertion `assert(j + 2 * k <= 10);` |
| probe `empty.validate(); assert(j <= 10);` | ✗ assertion `assert(j <= 10);` |

In the last row the boxes were already given up by the update, so the new piece is valid whatever `j`
was. Validate while the piece still holds what you want to learn about.

### Worked combination

**W1 · R4 → R5 → R3 → R2:** two holders give up one box each for one shared crate. Join, validate
while everything is in one piece, update, then split the result for the two of them.

| Experiment | Verifier |
|---|---|
| off W1 `r.validate();` | ✗ postcondition `j + k <= 8,` · ✘ `clip(nat, old(j) + old(k)) <= 8` |
| off W1 `let tracked r = r.update(Van { small: j + k, large: 1 });` | ✗ precondition `r.split(boxes(j + k), crates(1))` · ✘ `r.value().small == op(tmp%, tmp%).small` |

Without the `validate`, only the bound fails: the update still verifies.

## Part 5 · `no_third`

Statement: the authority `auth(1)`, as a tracked `&mut`, and a piece `frag(2)`, as a tracked `&`, at
one location cannot both exist: prove `false`.

**R6 · `a.validate_2(b)`** (`a` a tracked `&mut`, `b` a tracked `&`) changes the **context**: it adds
`op(a.value(), b.value()).valid()`. Neither piece is consumed, and `a` is unchanged. Its `requires`,
equal locations, is a **goal**. When your `valid` rejects that op, the known fact is false, and
every goal follows. Placeholders: `a` holding `crates(4)`, `b` holding `boxes(3)`, 11 places together.

| Experiment | Verifier |
|---|---|
| off R6 `old(a).loc() == b.loc(),` | ✗ precondition `a.validate_2(b);` |
| off R6 `a.validate_2(b);` | ✗ postcondition `false,` |

## Traps

- **`valid` always true passes the laws.** Every law and every update holds, but the count means
  nothing: `drop_tok` fails on `n >= 1` and `no_third` on `false`.
- **"Exactly n tokens" breaks `valid_op`.** The authority alone, with its tokens held elsewhere,
  would be invalid (compare `full` in R1). Accepting `Bad` breaks the same law.
- **"Fewer than n tokens" is too strict.** The laws, `clone_tok`, `drop_tok` and `no_third` all
  verify with it. Only `new_rc` refuses it: count 1 with its one token must exist.
- **Do not `alloc` a token for an existing count.** The new piece is at another location
  ("postcondition not satisfied" on `out.1.loc() == a.loc()`).
- **`create_unit(loc)` gives a piece at an existing location, but an empty one:**
  "postcondition not satisfied" on `out.1.value() == frag(1)`.
- **Validate before the update in `drop_tok`.** Afterwards the token is gone (R5).
- **`n - 1` on a `nat` is an `int`.** Write `auth((n - 1) as nat)`; `auth(n - 1)` is E0308.
- **The count is not exactly the number of tokens.** The tokens that exist never outnumber the
  count, but there may be fewer. Tracked values may be dropped, so a program that never calls
  `drop_tok` still verifies, and so does an update that raises the count and makes no token. The
  count stays too high: a leak, never a use after free. No checkpoint catches it.
- **No atomic here.** The steps say how the ghost count changes. Tying it to a real counter needs an
  atomic whose invariant holds the authority, with each step in the same instant as the atomic add
  or subtract.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| say which pieces can exist | `open spec fn valid(self) -> bool { match self { … } }` | R1 |
| a `valid` that the law `valid_op` accepts | it still holds when a part of the piece is taken away | R1 |
| two pieces at one new loc | `let tracked both = Resource::alloc(v); both.split(left, right)` | R2 |
| turn one piece into two new ones | `let tracked both = r.update(new);` with everything in `new`, then `split` | R3 |
| an update that one piece alone does not allow | `let tracked both = a.join(b);` then `both.update(new)` | R4 |
| learn a bound from two owned pieces | `both.validate();` after the join, before the update | R5 |
| learn a fact from two borrowed pieces | `a.validate_2(b);` (`a: &mut`, `b: &`, same `loc()`) | R6 |
| a `nat` from a subtraction | `(n - 1) as nat` | |
| imports | `use vstd::resource::pcm::{PCM, Resource}; use vstd::resource::algebra::ResourceAlgebra;` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
