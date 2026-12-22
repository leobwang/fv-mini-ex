# M103 · High-water mark with lower-bound tokens: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, enums with `match` and `is`, `u64`, `spec fn`,
`proof fn`. From E062: `matches`. From E076 and E101: `struct_with_invariants!`, and
`atomic_with_ghost!` with `update prev -> next`. From M086: `Tracked<T>` in parameters, results and
patterns, `let tracked`. From M097 and M098: `Resource<P>` over a resource algebra, with `alloc`,
`split`, `update` and `validate_2`. **New here:** the atomic operations `fetch_max` and `fetch_min`; a
tracked value that leaves the ghost block; and an authority next to an atomic that hands out lower
bounds.

**Terms.** A **high-water mark** is the largest number recorded so far. Ghost state is proof-only:
it does not exist in the compiled program. A `Resource<P>` is one **piece** of it, with a value
`r.value()` of type `P` and a location `r.loc()` (a `Loc`); pieces at one location are parts of one
ghost object. `op(a, b)` is what two pieces are together, and `valid` says which pieces can exist. The
**authority** is the one piece that knows the exact state. A **token** is a piece without the
authority. In the exercise it says "the mark has reached `k`". A **frame** of a piece is any piece
that others may hold next to it. The memory model is sequentially consistent: all threads see one
common order of the atomic operations.

**Two notations in the spec of `read`.** `v matches Mono::Ok { auth: None, .. }` is true when `v` has that
shape: it is an `Ok` and its `auth` is `None` (`..` skips the other fields). `v->lb` is the field `lb`
of `v`. It has a known value only when `v` is an `Ok`, which the `requires` with `matches` gives you.

**Why the token stays true.** The authority `mark(n)` and a token `reached(k)` can exist together only
if `k <= n`. An update of the authority must leave a place for every token that someone may hold. So
the ghost mark can only grow, and `wf()` ties the real value to the ghost mark. No thread has to
promise anything: a `record` that lowered the mark would not verify.

**The algebra of the exercise** (`Mono`, given):

| Two pieces | `op` | Valid? |
|---|---|---|
| `mark(n)`, `reached(k)` | `Ok { auth: Some(n), lb: k }` | when `k <= n` |
| `reached(j)`, `reached(k)` | `reached` of the larger of the two | always |
| `mark(m)`, `mark(n)` | `Bad` | never |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M103` checks that.
Some probes stop with a message that has no kind of its own; their rows quote it.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| Cannot show invariant holds at end of block | at the end of the ghost block, the invariant is not known for the new value and `g` | make `g` match the new value (`next`, not `prev`) (R1, W1) |
| precondition not satisfied at `r.update(new)`; the tree prints `frame_preserving_update(r.value(), tmp%)` and its `forall \|c\|` | someone may hold a piece that fits next to `r.value()` and not next to `new` | wrong new value, or the atomic operation itself is wrong (R3) |
| precondition not satisfied at `r.split(left, right)` | `r.value()` is not `op(left, right)`; `✘` marks the field that differs | `update` first, so that the piece holds both parts (R4) |
| precondition not satisfied at `g.validate_2(s)` | the two pieces are not known to be at one location | the `requires` that ties the locations (R5) |
| postcondition not satisfied on a clause about the value read | nothing relates your token to that value | `g.validate_2(..)` inside the ghost block (R5) |
| E0382 `use of moved value`, under `ghost g` | `update` or `split` took `g`, and the block ends without a new one | `g = ..;` with the authority (W1) |
| E0381 `used binding .. isn't initialized` | the block did not give a value to the variable declared before it | assign it, without a second `let tracked` (R2) |
| E0425 `cannot find value` for `prev`, `next` or `ret` | the macro has no `update prev -> next;` or `returning ret;` part | add it before `ghost g` (R1) |
| E0308 `expected nat, found u64` | a `u64` in a `nat` field of the algebra | `next as nat` |
| E0596 `cannot borrow *s as mutable, as it is behind a & reference` | `validate_2` was called on the borrowed piece | call it on `g` (R5) |
| E0599 `no method named fetch_max` | the wrapped atomic has almost no plain methods | `atomic_with_ghost!` (R1) |
| `expression has mode spec, expected mode proof` | a plain `let` made a spec copy of a tracked value | `let tracked` |

In the trees, `old(x)` is a by-value or `&` parameter `x`, and `tmp%` is an argument computed before
the call: `op(tmp%, tmp%)` in a `split` failure is `op(left, right)`. In an `update` failure `tmp%` is
the new value. That tree stops at the `forall`, so it does not say which frame is lost.

---

## Part 1 · `record`

Statement: given a shared `h` with `h.wf()` and `x <= h.cap@`, raise the mark to at least `x`, and
return a token `reached(x)` at the location of `h`.

### One atomic step, old and new value

**R1 · `atomic_with_ghost!(&l.price => fetch_min(p); update prev -> next; returning ret; ghost g => { … })`**
changes the **context** of the ghost block: `prev` is the value just before the operation, `next` the
value just after it, and `ret` what the operation returns. For `fetch_min(p)` and `fetch_max(p)`,
`next` is the smaller or larger of `prev` and `p`, and `ret == prev`. The two middle parts are
optional. At the start of the block the invariant holds for `prev` and `g`. At its end the invariant
is a **goal**, for `next` and for `g` as you left it. The macro's value is `ret`. Placeholders:
`l: &Low`, an atomic price with invariant `g@ == v && v <= first@`; `p: u64`.

| Experiment | Verifier |
|---|---|
| probe `atomic_with_ghost!(&l.price => fetch_min(p); ghost g => { });` | ✗ unknown: Verus says *Cannot show invariant holds at end of block* |
| probe `assert(g@ == prev);` | ✓ known |
| probe `assert(next <= p && next <= prev);` | ✓ known |
| probe `assert(next == p);` | ✗ unknown |
| probe `assert(ret == prev);` | ✓ known |

The first probe writes without updating `g`, so `g@ == v` may fail for the new value.

### Out of the ghost block

**R2 · `let tracked s: T;` before the block, `s = e;` inside it** bring a tracked value out of the ghost
block. The declaration has no value yet; the block gives it one, once. Afterwards `s` is in the
**context** with what the block knew about it, and `Tracked(s)` returns it. A name bound with
`let tracked` inside the block ends with the block. Placeholders: `d: &Door`,
`s: Resource<Latch>`, and `Resource::create_unit(loc)`, the piece that says nothing.

| Experiment | Verifier |
|---|---|
| probe `s = Resource::create_unit(g.loc());` | ✗ unknown: rustc error E0384, cannot assign twice to immutable variable `s` |
| probe `let tracked t = blank;` | ✗ unknown: rustc error E0425, cannot find value `blank` in this scope |

### Changing the authority

**R3 · `r.update(new)`** consumes `r` and returns a piece at the same location holding `new`. Its
**goal** is that the change is frame-preserving: every piece that may sit next to `r.value()` may also
sit next to `new`. Others may hold evidence next to an open door's authority, so that door cannot be
closed. Nobody can hold evidence next to "closed", so it can be opened. Putting evidence into the
authority's own piece takes nothing from anyone, but the result must be valid, so the piece must say
"open". Placeholders: `r: Resource<Latch>`, `is_open(b)` the authority, `Part { door, seen }` a piece
with an authority part and an evidence part.

| Experiment | Verifier |
|---|---|
| off R3 `r.value() == is_open(b),` | ✗ precondition `r.update(Latch::Part { door: Some(true), seen: true })` |
| probe `let tracked p = open.update(is_open(false));` | ✗ precondition `let tracked p = open.update(is_open(false));` |
| probe `let tracked p = shut.update(Latch::Part { door: Some(false), seen: true });` | ✗ precondition `let tracked p = shut.update(Latch::Part { door: Some(false), seen: true });` |
| probe `let tracked p = shut.update(is_open(true));` | ✓ known |

Without the `requires`, `r` may be a piece without the authority, and someone else may hold that one.

### Taking a token out

**R4 · `r.split(left, right)`** consumes `r` and returns two pieces at its location. Its **goal** is the
exact equation `r.value() == op(left, right)`: the piece must already hold what both parts have
together. The bare authority holds no evidence, so it cannot give any away. Put the evidence in
first (R3), then split. Placeholders: `r` with authority and evidence, `bare` with the authority only.

| Experiment | Verifier |
|---|---|
| off R4 `r.value() == (Latch::Part { door: Some(true), seen: true }),` | ✗ precondition `r.split(is_open(true), evidence())` · ✘ `r.value().seen == op(tmp%, tmp%).seen` |
| probe `let tracked (x, y) = bare.split(is_open(true), evidence());` | ✗ precondition `let tracked (x, y) = bare.split(is_open(true), evidence());` · ✘ `bare.value().seen == op(tmp%, tmp%).seen` |

### Worked combination

**W1 · R1 + R2 + R3 + R4:** open the door and keep evidence. In the ghost block, `update` and `split`
take the authority out of `g`. One part goes back with `g = auth;`, the other leaves through `s`.
`store(1)` writes the value that the new authority describes.

| Experiment | Verifier |
|---|---|
| probe `atomic_with_ghost!(&d.flag => store(0); ghost g => { g = g.update(is_open(false)); });` | ✗ precondition `atomic_with_ghost!(&d.flag => store(0); ghost g => { g = g.update(is_open(false)); });` |
| off W1 `let tracked both = both.update(Latch::Part { door: Some(true), seen: true });` | ✗ precondition `let tracked (auth, ev) = both.split(is_open(true), evidence());` · ✘ `both.value().seen == op(tmp%, tmp%).seen` |

The first probe tries to close the door. The error is at the ghost update, but the wrong line is the
write: no ghost code can make `store(0)` right. The same happens in the exercise when the atomic
operation may lower the mark.

## Part 2 · `read`

Statement: given `h` with `h.wf()` and a borrowed token `tok` at its location, return the mark `v` and
a token `reached(v)`. Prove that the bound of `tok` is at most `v`, and that `v <= h.cap@`.

### Using a token

**R5 · `g.validate_2(s);`** in the ghost block changes the **context**: the authority `g` and your
piece `s` exist at the same time, so `op(g.value(), s.value())` is valid. The invariant ties `g` to
the value just read, so `s` now says something about that value. Its **goal** is that both pieces are
at one location. `g` keeps its value, and `s` is only borrowed. Placeholders: `s: &Resource<Latch>`
holding `evidence()`, `ret` the value read.

| Experiment | Verifier |
|---|---|
| off R5 `s.loc() == d.at@,` | ✗ precondition `g.validate_2(s);` |
| probe `let v0 = atomic_with_ghost!(&d.flag => load(); ghost g => { }); assert(v0 == 1);` | ✗ assertion `let v0 = atomic_with_ghost!(&d.flag => load(); ghost g => { }); assert(v0 == 1);` |
| probe `assert(ret == 1);` | ✗ unknown |
| probe `s.validate_2(&g);` | ✗ unknown: rustc error E0596, cannot borrow `*s` as mutable, as it is behind a `&` reference |
| off R5 `g.validate_2(s);` | ✗ postcondition `v == 1,` |
| probe `assert(Latch::op(g.value(), s.value()).valid());` | ✓ known |

### Worked combination

**W2 · R1 + R2 + R3 + R4 on a load:** look at the door, and take evidence exactly when it is open. The
value does not change, but the piece that leaves still has to come out of the authority.
`returning ret` gives the ghost block the value read.

| Experiment | Verifier |
|---|---|
| off W2 `let tracked both = both.update(Latch::Part { door: Some(ret == 1), seen: ret == 1 });` | ✗ precondition `let tracked (auth, ev) = both.split(is_open(ret == 1), Latch::Part { door: None, seen: ret == 1 });` · ✘ `both.value().seen == op(tmp%, tmp%).seen` |
| probe `let v = atomic_with_ghost!(&d.flag => load(); ghost g => { });` | ✗ postcondition `r.1@.value() == (Latch::Part { door: None, seen: r.0 == 1 }),` · ✘ `r.1.value().seen == (r.0 == 1)` |

The probe reads a second time and returns that value with the evidence of the first read. The door
may have been opened in between.

## Traps

- **Test and write in one operation.** A load, an `if v < x` and a store are two atomic steps, and
  another thread may raise the mark between them. The store then lowers it. The error appears at the
  ghost `update`, not at the store (W1).
- **`next`, not `x`, is the new mark.** When the mark was already above `x`, `fetch_max(x)` leaves it
  there. So the authority must be the one for `next`, while the token is for `x`.
- **A token cannot be made from nothing.** `Resource::alloc` gives a piece at a new location, and
  `create_unit(h.loc@)` one with bound 0. Only the authority at `h.loc@` can give out `reached(x)`.
- **`mark(n)` does not contain `reached(k)`**, except for `k == 0`. The algebra knows that the bound
  would fit; `split` still wants the exact equation, so `update` comes first (R4).
- **Give `g` back.** At the end of the block `g` must hold the authority again. The type system
  catches a missing `g = ..;` (E0382).
- **Compare with the authority, not with another token.** `validate_2` on two tokens says nothing:
  any two lower bounds fit together. Only `g` knows the mark, and `g` is in reach only inside the
  ghost block.
- **Two loads are two values.** The value and the new token of `read` must come from the same load.
- **The plain method `h.a.load()`** promises nothing about its result, not even `<= h.cap@`.
- **What the specs do not say.** `wf()` does not say that the mark is one of the recorded numbers, and
  nothing is claimed about when other threads make progress. `read` promises a value the mark really
  had, not that it is still the mark when you look at it: another thread may have raised it since.
  Your own code must still end: Verus rejects a `loop` without a `decreases` clause.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| raise an atomic to at least `x` | `fetch_max(x)` in `atomic_with_ghost!` | R1 |
| name the old and new value in the ghost block | `update prev -> next;` before `ghost g` | R1 |
| name the value read | `returning ret;` before `ghost g` | R1 |
| a tracked value out of the block | `let tracked s: T;`, then `s = e;` in the block, then `Tracked(s)` | R2 |
| change a piece | `r.update(new)` (goal: no frame is lost; same location) | R3 |
| let the authority hold a bound too | `g.update(..)` to a piece with both parts | R3 |
| give a token away | `r.split(authority, token)` (goal: `r.value() == op(..)`) | R4 |
| keep the invariant | `g = auth;` at the end of the block | W1 |
| learn from a token | `g.validate_2(s);` in the ghost block | R5 |
| a new token for the value read | `returning ret`, `update`, `split`, all in one load | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
