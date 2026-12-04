# H047 · Monotonic log sequence numbers as a resource algebra: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old`/`final`,
structs, `spec fn`, `proof fn`, `proof { }` blocks in exec code. From M087: tracked values,
`let tracked`, `.borrow_mut()` on a `Tracked` field, an exec number that follows tracked state
(`wf`). From M097: `split`, `join`, `validate`, and `extract` to move a Resource out of a
`Tracked` field. From M098: a resource algebra written as `impl ResourceAlgebra` + `impl PCM`,
`Resource<P>` with `loc()` and `value()`, `Resource::alloc`, `update` with its frame-preserving
requires, and `validate_2`; R3 and R5 below are refreshers of those two. **New here:** designing
an RA on a carrier that has invalid elements, so that the laws hold for every element (the unit
cases first, one fixed invalid element); an authoritative/fragment RA whose fragments merge by
taking the larger bound; a frame-preserving update that grows the authoritative value;
update-then-split (R4); `validate_2` through `.borrow_mut()` in exec code (W2).

**Terms.**
- A **log sequence number (LSN)** numbers the records of a write-ahead log. Here `lsn` is the
  number of records appended so far, so it only grows.
- A **resource algebra (RA)** is a type of ghost **pieces** with:
  - `valid(x)`: which pieces can exist;
  - `op(a, b)`: what two holders have together;
  - `unit()`: the piece that changes nothing, `op(x, unit()) == x`.

  Verus checks five **laws**: `op` associative, `op` commutative, `op_unit`, `valid_op` (a valid
  `op(a, b)` has a valid `a`) and `unit_valid`. They are stated for **every** element, invalid
  ones included.
- A `Resource<Mono>` is a tracked piece at a location `loc()`. All the pieces at one loc, taken
  together with `op`, are always valid. No code can make a new piece at an existing loc except
  through `split`, `update` and `join`.
- A **frame** of a piece `x` is any piece `c` that some other holder could have at the same loc:
  one with `op(x, c)` valid. An update `x → y` is **frame-preserving** when every frame of `x` is
  a frame of `y`. `r.update(y)` requires exactly that, so no other holder's piece is broken.
- **Authoritative / fragment.** `head(n)` is the log's **authoritative** piece: it holds the
  current LSN, and only one exists. `seen(k)` is a **fragment**, a witness: "the LSN has reached
  `k`". Witnesses can be copied freely: two lower bounds together say as much as the larger one.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H047` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, `--> resource/algebra.rs` or `resource/pcm.rs`, "at the end of the function body" on your `proof fn commutative` (or `op_unit`, `associative`, `valid_op`) | your op/valid/unit break that RA law for some elements; the tree names the field that differs, in your terms (`op(old(a), old(b)).auth == op(old(b), old(a)).auth ✘`) | change the design, usually the order of op's cases (R1, R2); the law proofs themselves stay empty |
| precondition not satisfied at `r.update(..)` | under your op and valid the change is not frame-preserving: some frame of the old value does not fit next to the new one | check which frames your valid allows next to the old value (R3) |
| precondition not satisfied at `r.split(left, right)` | `r.value()` is not `op(left, right)` (vstd's clause `self.value() == RA::op(left, right)`) | update first to the value that is (R4) |
| postcondition not satisfied on `k <= n` or `k <= old(log).lsn` | no fact about the two pieces together was obtained, or your valid does not rule out `frag > auth` | `validate_2` (R5); bound frag by auth in valid |
| postcondition not satisfied on `final(log).wf()` and `final(log).loc() == old(log).loc()` | after `extract` the field holds a Resource about which nothing is known | put the Resource back: `log.r = Tracked(..);` (W1) |
| `disallowed: constructor for a non-visible datatype` | `open spec fn op` or `unit` builds a `Mono`, which is private | write them `closed`: inside this file their bodies are still known |
| `disallowed: field expression for a non-visible datatype`, on `self.bad` in `valid` | `open spec fn valid` reads a field of the private `Mono`; an open body must make sense outside this file, where the fields are hidden | write `valid` `closed` too: all three are `closed` |
| `recursive function must have a decreases clause`, on `op` | op calls `Self::unit()`: unit belongs to `impl PCM`, which builds on op, so the two form a cycle | write the unit piece as a literal inside op |
| `cannot take mutable borrow of ghost-mode place` | `log.r@.extract()` or `log.r@.validate_2(w)`: `@` gives a spec copy, which cannot change. Mode errors come before verification: there is no `verification results` line | `log.r.borrow_mut()` |
| E0507 `cannot move out of log.r which is behind a mutable reference` | `let Tracked(r) = log.r;` on the borrowed log | `log.r.borrow_mut().extract()` |
| E0507 `cannot move out of a shared reference` | `let Tracked(r) = &log.r;`, which is rustc's "consider borrowing here" help for the error above. The pattern still moves the Resource out | `.borrow_mut().extract()`, not a pattern |
| `expression has mode spec, expected mode proof`, on the pattern of `let Tracked(r) = log.r;` | the same `let` (with or without `&`) written inside `proof { }`: there `log.r` is a spec value, and the pattern would make tracked `r` from it | `log.r.borrow_mut()` |
| E0507 `cannot move out of a mutable reference` | `log.r.borrow_mut().update(..)`: update takes the Resource by value | extract first, update the extracted Resource, put it back |
| E0596 `cannot borrow *w as mutable, as it is behind a & reference` (or `cannot borrow data in a & reference as mutable`) | `w.validate_2(a)` or `log.r.borrow().validate_2(w)`: validate_2 is called on the `&mut` piece | `a.validate_2(w)`, `log.r.borrow_mut().validate_2(w)` |
| E0308 `mismatched types` at a `nat` argument | a `u64` (`log.lsn`) passed where a milestone wants a `nat` | `log.lsn as nat` |
| `The Verus types 'nat' and 'int' can only be used in ghost code` | an `as nat` in a plain exec statement, such as a proof fn call outside `proof { }` | put the call in `proof { }` or on the right of `let tracked` |

In the trees, `mut_ref_current(old(log))` is `old(log)`, `mut_ref_future(old(log))` is
`final(log)`, `clip(nat, e)` is `e as nat`, and a by-value parameter `n` prints as `old(n)`.

---

## Part 1 · the algebra (`valid`, `op`, `unit`)

Statement: write the bodies of `valid`, `op` and `unit` for the frozen carrier
`Mono { auth: Option<nat>, frag: nat, bad: bool }` so that the five laws prove (their bodies may
stay empty) and so that the three exec functions can be proved. `head(n)` is
`Mono { auth: Some(n), frag: 0, bad: false }`. `seen(k)` is `Mono { auth: None, frag: k, bad: false }`.

The clients decide what the algebra must mean:

- `observed_le_current`: `head(n)` next to `seen(k)` is invalid when `k > n`;
- `witness`: `head(n)` can grow a `seen(n)` beside it;
- `append`: `head(n) → head(n + 1)` is frame-preserving.

The laws then decide how `op` is written.

### The unit cases come first

**R1 · the unit cases first in `op`** change the **goal** that `op_unit` puts on `op`. The law
`op(x, unit()) == x` is about **every** `x`, invalid ones too. A case that turns invalid pairs
into one fixed piece (R2) would also turn an invalid `x` next to the unit into that piece, and
lose `x`'s data. So when one side is the unit, return the other side unchanged, before any
other case. Placeholders: the guide's `Badge { color: Option<nat>, bad: bool }`, whose op is
`mix`, with `blank()` the unit and the law stated as the lemma `r1_blank_law`.

| Experiment | Verifier |
|---|---|
| off R1 `else if b == Badge::blank() { a }` | ✗ postcondition `mix(x, Badge::blank()) == x` · ✗ postcondition `mix(a, b) == mix(b, a)` · ✘ `old(x).color is None` |
| probe `assert(mix(Badge { color: Some(3), bad: true }, Badge::blank()) == Badge { color: Some(3), bad: true });` | ✓ known |

Without the step, `mix(blank, x)` is still `x` (the first case), but `mix(x, blank)` is not, so
commutativity fails too.

### One fixed invalid piece

**R2 · one fixed invalid piece for every pair that cannot coexist** changes the **goal** of the
law `op(a, b) == op(b, a)`. Built field by field, an invalid result keeps data from one side
first. For two clashing badges it keeps `a`'s color, so `op(a, b)` and `op(b, a)` are both
invalid but different. Returning `spoiled()` for every clash makes them equal. In the exercise
the field that differs is `auth`: two auths, and the plain op keeps `a`'s.
Placeholders: `Badge`, `mix`, `clash(a, b)`, `spoiled()`.

| Experiment | Verifier |
|---|---|
| off R2 `else if Badge::clash(a, b) { Badge::spoiled() }` | ✗ postcondition `mix(a, b) == mix(b, a)` · ✘ `mix(old(a), old(b)).color.0 == mix(old(b), old(a)).color.0` |
| probe `assert(mix(Badge::of(1), Badge::of(2)) == Badge::spoiled());` | ✓ known |

In the guide the laws are lemmas about `mix`, and the impl's law proofs call them, so a failing
law is reported in `guide.rs`. In the exercise, the impl's law proofs are empty, and a failing
law is reported in vstd's `algebra.rs:49` (commutative) or `pcm.rs:73` (op_unit). The "at the
end of the function body" line points at your law, and the tree prints the clause in your
terms.

The exercise has two steps beyond Badge:

- **valid** bounds the fragment by the authority. `observed_le_current` can only conclude
  `k <= n` from "`op(head(n), seen(k))` is valid".
- **The merge takes the larger `frag`.** Two lower bounds say as much as the larger one. Adding
  them would make `seen(n)` beside `head(n)` impossible to create (Part 3).

## Part 2 · `advance` and `append`

Statement: `append(log, x)` with `log.wf()` and `lsn < u64::MAX` adds one record. Afterwards:
- `lsn` is one larger;
- the ghost `entries` have `x` pushed;
- the Resource is still at the same loc;
- `wf()` holds again (the Resource holds `head(lsn)`).

The milestone `advance` does the ghost half: `head(n)` to `head(n + 1)` at the same loc.

### Frame-preserving updates

Refresher (M098, R3 there).

**R3 · `r.update(v)`** changes the **context**: `r` is gone, and there is a Resource at `r`'s loc
with value `v`. Its `requires` is a **goal** at the call: the change must be frame-preserving.
Verus checks that from `op`'s and `valid`'s bodies, for every frame at once. On the guide's
counting algebra `Cups` (at most 6 cups, `op` adds), breaking a cup (2 → 1) is fine. Making one
(2 → 3) is not: 4 cups fit next to 2, but not next to 3. In the exercise `head(n) → head(n + 1)`
grows a value. That is fine when every frame of `head(n)` is a witness of at most `n`: no frame
holds an auth (two auths are invalid), and none is ahead of `n` (valid bounds frag by auth).
Placeholders: `r: Resource<Cups>` with value 2.

| Experiment | Verifier |
|---|---|
| off R3 `out = out.update(Cups { n: 1 });` | ✗ postcondition `out.value().n == 1` · ✘ `out.value().n == 1` |
| probe `out = out.update(Cups { n: 3 });` | ✗ precondition `out = out.update(Cups { n: 3 });` · ✗ postcondition `out.value().n == 1` |

`Resource::alloc(head(n + 1))` is no substitute for an update. It makes a piece at a **new** loc,
so `out.loc() == r.loc()` fails.

### Worked combination

**W1 · extract (M097) + R3 + put back:** break one cup of a `Shelf` (`cups: u32`,
`r: Tracked<Resource<Cups>>`, `ok()` says they agree). `update` takes the Resource by value. So:

1. Move it out of the field with `let tracked all = s.r.borrow_mut().extract();`.
2. Update it.
3. Put it back with `s.r = Tracked(..);`, then update `cups`.

| Experiment | Verifier |
|---|---|
| probe `assert(all.value().n == s.cups);` | ✓ known |
| off W1 `s.r = Tracked(fewer);` | ✗ postcondition `final(s).ok()` · ✗ postcondition `final(s).at() == old(s).at()` · ✘ `(mut_ref_future(old(s))).ok()` |

After `extract`, the field holds a Resource about which nothing is known, not even its loc.
The exercise does the same in `append`, with `advance` (or the update itself) in the middle.
Then come the two exec updates: `log.lsn = log.lsn + 1;` and
`log.entries = Ghost(log.entries@.push(x));`.

## Part 3 · `take_witness` and `witness`

Statement: `witness(log)` returns a tracked `seen(lsn)` at the log's loc and leaves the log as it
was: the same `lsn`, `entries` and loc, and `wf()`. The milestone `take_witness` does the ghost
half: `head(n)` becomes the pair `head(n)`, `seen(n)` at the same loc.

### Update, then split

**R4 · update first, then split.** `split`'s `requires`, `r.value() == op(left, right)`, is a
**goal**: the value you hold must already **be** the two pieces you want. When it is not, update
it to a value that is (R3), as long as that update is frame-preserving. In the guide, 3 cups are
not 1 + 1, but breaking one gives 2 == 1 + 1. In the exercise, `head(n)` has `frag` 0, so it is
not `op(head(n), seen(n))`. Raise `frag` to `n` first. That is frame-preserving, because every
frame is already a witness of at most `n`. Placeholders: `r: Resource<Cups>` with value 3.

| Experiment | Verifier |
|---|---|
| probe `assert(r.value() == Cups::op(Cups { n: 1 }, Cups { n: 1 }));` | ✗ assertion `assert(r.value() == Cups::op(Cups { n: 1 }, Cups { n: 1 }));` |
| off R4 `r = r.update(Cups { n: 2 });` | ✗ precondition `r.split(Cups { n: 1 }, Cups { n: 1 })` |

The exercise wraps `take_witness` in the same extract / put-back as W1. It puts `head(lsn)` back
into `log.r` and returns `seen(lsn)` as `Tracked(..)`.

## Part 4 · `lemma_witness_bound` and `observed_le_current`

Statement: `w` is any witness `seen(k)` at the log's loc, taken at any earlier time. Appends
since then do not matter: `append` keeps the loc, and the log still holds the only auth. Prove
`k <= lsn`, with the log unchanged (`*final(log) == *old(log)`). The milestone
`lemma_witness_bound` does it for `head(n)` held as a tracked `&mut` and `w` held as a `&`.

### Two pieces, validated together

Refresher (M098, R5 there).

**R5 · `a.validate_2(b)`** (`a` a tracked `&mut`, `b` a tracked `&`, at the same loc) changes the
**context**: `op(a.value(), b.value())` is known valid, and `a` is unchanged
(`*final(a) == *old(a)`). It is how two pieces held by different owners tell you something about
each other. On Badges, two different colors clash, so the colors are equal. In the exercise,
`op(head(n), seen(k))` is `(auth n, frag k)`, and your valid then gives `k <= n`.
Placeholders: `a b: Resource<Badge>` with colors `x`, `y`.

| Experiment | Verifier |
|---|---|
| probe `assert(x == y);` | ✗ assertion `assert(x == y);` |
| off R5 `a.validate_2(b);` | ✗ postcondition `x == y` · ✘ `old(x) == old(y)` |
| probe `assert(mix(a.value(), b.value()).valid());` | ✓ known |

### Worked combination

**W2 · R5 through `.borrow_mut()` in exec code:** a `Door` checks a visitor's badge. `validate_2`
needs the door's piece as a `&mut`, which `d.badge.borrow_mut()` lends inside `proof { }`. It
leaves the piece unchanged, so the whole door is unchanged.

| Experiment | Verifier |
|---|---|
| off W2 `proof { d.badge.borrow_mut().validate_2(b); }` | ✗ postcondition `c == old(d).color` · ✘ `old(c) == (mut_ref_current(old(d))).color` |
| probe `assert(c == d.color);` | ✓ known |

The exercise is the same in `observed_le_current`, through `log.r.borrow_mut()`, either with
`validate_2` directly or with `lemma_witness_bound` (pass `log.lsn as nat`).

## Traps

- **The laws are about every element, invalid ones too.**
  - Without the unit cases first, `op_unit` fails on invalid pieces (R1).
  - Without one fixed invalid piece, `commutative` fails on two auths (R2).
  - Both failures point into vstd (`algebra.rs`, `pcm.rs`). Read the tree, not the file name.
- **Write the unit as a literal inside `op`.** Calling `Self::unit()` there is "recursive
  function must have a decreases clause".
- **`closed`, not `open`, for `valid`, `op` and `unit`.** `Mono` is private. An open body that
  builds one is rejected (`op`, `unit`), and so is one that only reads its fields (`valid`).
- **Merge the fragments; do not add them.** With `frag: a.frag + b.frag`, raising `head(n)` to
  `(auth n, frag n)` is not frame-preserving, and `take_witness`'s update fails.
- **`head(n)` cannot be split into `head(n)` and `seen(n)` directly.** Its frag is 0. Update
  first (R4).
- **`Resource::alloc` makes a new loc.** A witness or an advanced head built with `alloc` fails
  every `loc() == …` clause.
- **`update` and `split` take the Resource by value.**
  - In exec code, extract it from the field first, and put a Resource back before the return
    (W1).
  - `log.r.borrow_mut().update(..)` is E0507.
  - `let Tracked(r) = log.r;` in exec code is E0507, and so is rustc's suggested `&log.r`.
    Inside `proof { }` the same line is "expression has mode spec, expected mode proof".
- **`@` is a spec copy.** `log.r@.extract()` and `log.r@.validate_2(w)` are mode errors. Use
  `.borrow_mut()`.
- **`validate_2` is called on the `&mut` piece** with the `&` one as argument. The other way
  round is E0596.
- **Milestones take `nat`.** Pass `log.lsn as nat`, inside `proof { }` or a `let tracked`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| op that keeps `op(x, unit()) == x` for every x | `if a == UNIT { b } else if b == UNIT { a } else …` (UNIT as a literal) | R1 |
| invalid results that commute | one fixed invalid piece: `else if <a and b cannot coexist> { Mono { auth: None, frag: 0, bad: true } }` | R2 |
| two lower bounds together | the larger one: `if a.frag >= b.frag { a.frag } else { b.frag }` | Part 1 |
| change a piece in place, same loc | `let tracked r2 = r.update(v);` (requires a frame-preserving change) | R3 |
| two pieces from one | `r.update(op(left, right))` if needed, then `r.split(left, right)` | R4 |
| learn how two pieces relate | `a.validate_2(b);` (`a`: `&mut`, `b`: `&`): `op(a.value(), b.value())` is valid | R5 |
| update a Resource in a field behind `&mut` | `let tracked r = s.f.borrow_mut().extract();` … `s.f = Tracked(r2);` | W1 |
| validate a field's Resource against another | `proof { s.f.borrow_mut().validate_2(w); }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
