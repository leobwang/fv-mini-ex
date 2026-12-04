# M087 · Coins that cannot be forged or copied: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old`/`final`,
structs, `u32`/`u64`, `spec fn`, `proof fn`, `proof { }` blocks in exec code, and modules with
`pub closed spec fn` (outside the module the body is hidden). From M086: tracked values,
`let tracked`, `Tracked<T>` in parameters, results and patterns, and a private field as the lock
that makes a tracked token unforgeable. **New here:** proof fns with a `tracked &mut self`
receiver (split and join); changing tracked state that sits in a field behind `&mut`
(`.borrow_mut()`); moving it out of a struct you own (a `Tracked(mut c)` pattern); and an exec
number that must follow a tracked amount (`wf`).

**Terms.** A **tracked** value is proof-only (erased from the compiled program) but *owned* like an
exec value: it is moved or borrowed, never copied. Verus does let a tracked value be dropped, so
"no coin is lost" is not automatic: here it follows from `wf()` on both wallets. Such values are
**affine** (used at most once; *linear* would also forbid dropping): a coin cannot be spent
twice. **Unforgeable** means no code outside `money` can make one: a struct literal of a type with
a private field is allowed only inside its module.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M087` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `final(to).wf()` or `r.wf()` | the exec balance and the tracked coins disagree at the return: coins were not moved, or `bal` was not updated | the missing `join` (R1, R2), or the missing balance update (R3) |
| postcondition not satisfied on a `bal` clause | an exec balance update is missing | add it (R3) |
| precondition not satisfied, pointing at `k <= old(self).amt()` in `money` | `split` asked for more coins than are known to be there | split exactly `k as nat`, from the wallet whose `wf()` and `requires` give `k <= amt()` |
| ``cannot call function `…::join` with mode proof`` | `to.coins.borrow_mut().join(c);` written as a plain exec statement: split and join are proof fns | put it in `proof { }` (R2) |
| `cannot take mutable borrow of ghost-mode place` | `w.coins@.split(..)`: `@` gives a spec copy of the Coins, which cannot be changed. Mode errors come before verification: there is no `verification results` line | `w.coins.borrow_mut().split(..)` (R2) |
| E0507 `cannot move out of from.coins which is behind a mutable reference` | `let Tracked(c) = from.coins;` (or `from.coins.get()`) on a borrowed wallet: that would leave the wallet without coins | change the coins in place through `.borrow_mut()` (R2) |
| E0507 `cannot move out of a shared reference` (or `of a mutable reference`) | `let Tracked(c) = &from.coins;` (or `&mut from.coins`): rustc's "consider borrowing here" help for the error above. The pattern `Tracked(c)` still moves the Coins out; the further help lines (`clone`, `#[derive(Copy)]`) do not apply, since a tracked value is never copied | `.borrow_mut()` (R2), not a pattern |
| E0308 `mismatched types`, pointing at `split`'s `k: nat` | a `u64` passed where `split` wants a `nat` | `k as nat` |
| `disallowed: constructor for an opaque datatype` | a literal `Coins { … }` or `MintCap { … }` outside `money`: their fields are private | there is no way around it, by design: move coins that exist |
| E0382 `use of moved value` | a tracked value used after it was moved (joined, or put into a struct) | use each tracked value once |

In the trees, for a `&mut` parameter `mut_ref_current(old(j))` is `j` at the start and
`mut_ref_future(old(j))` is `final(j)`.

---

## Part 1 · `pay`

Statement: `from` and `to` are wallets held by `&mut`, both `wf()` (their `bal` equals the amount of
the Coins they hold). Move `k` coins from `from` to `to`: both stay `wf()`, `from.bal` drops by
`k` and `to.bal` grows by `k`. `k <= from.bal` and `to.bal + k <= u64::MAX` are given. `pay` gets
no `MintCap`, and Coins have no other constructor outside `money`, so the `k` coins that end up in
`to` must be split off `from`.

### Splitting and joining tracked values

**R1 · a proof fn with a `tracked &mut self` receiver** (`c.pour_in(b)`, `a.pour_off(n)`; in the
exercise `split` and `join`) changes the **context**: after the call its `ensures` are known, with
`old(self)` the value before the call and `final(self)` the value after. Its `requires` is a
**goal** at the call. An argument passed as `tracked` (`b`) is moved into the call and gone
afterwards. Because `ml()` (`amt()`) is closed, these `ensures` are all a caller knows about the
amounts. Placeholders: `a b c: Water` (tracked), `n: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(c.ml() == a.ml());` | ✓ known |
| off R1 `c.pour_in(b);` | ✗ postcondition `c.ml() == a.ml() + b.ml()` |
| probe `let tracked big = a.pour_off(a.ml() + 1);` | ✗ precondition `a.pour_off(a.ml() + 1)` |

Without the step, `b` is simply dropped: Verus allows that, and the error is the missing amount.

### Tracked state behind `&mut`

**R2 · `j.water.borrow_mut()` in proof code** changes the **context**: it lends the value
inside the `Tracked` field as a `&mut` (here `&mut Water`), so an R1 call changes it in place.
Afterwards `j.water@` is the new value. Proof code is a `proof { }` block, or the right-hand side
of a `let tracked` statement, which may stand directly in an exec body: R3 and W1 write
`let tracked cup = j.water.borrow_mut().pour_off(..);` with no block around it. A proof fn called
in a plain exec statement is rejected: "cannot call function `…` with mode proof". A tracked value
cannot be moved out of a struct you only borrow; `borrow_mut` is how it changes. Placeholders:
`j: &mut Jug`, `w: Water` (tracked), `n: u32`.

| Experiment | Verifier |
|---|---|
| off R2 `proof { j.water.borrow_mut().pour_in(w); }` | ✗ postcondition `final(j).ok()` · ✘ `(mut_ref_future(old(j))).ok()` |
| probe `assert(j.water@.ml() == old(j).ml + n);` | ✓ known |

### The exec number follows the tracked amount

**R3 · updating the exec field** changes the **goal list** only at the return: `ok()` (`wf()` in the
exercise) is a goal where an `ensures` names it, not after every line. Between changing the Water
and changing `ml` it is false, and that is fine. The assignment that makes it true again is the
step. Placeholders: `j: &mut Jug`, `n: u32` with `n <= j.ml`.

| Experiment | Verifier |
|---|---|
| probe `assert(j.ok());` | ✗ assertion `assert(j.ok());` |
| off R3 `j.ml = j.ml - n;` | ✗ postcondition `final(j).ok()` · ✗ postcondition `final(j).ml == old(j).ml - n` |

### Worked combination

**W1 · R2 + R1 + R3:** pour half of a `Jug` into a new `Jug`. The Water comes off `j`'s Water in
place (R2, R1), `j.ml` follows it (R3), and the new Jug wraps the poured-off Water as
`Tracked(cup)`.

| Experiment | Verifier |
|---|---|
| off W1 `j.ml = j.ml - half;` | ✗ postcondition `final(j).ok()` · ✗ postcondition `final(j).ml + r.ml == old(j).ml` |

The exercise does R2 + R1 twice in one `proof { }` block (split off `from`, join into `to`), then
R3 for both balances.

## Part 2 · `merge`

Statement: two `wf()` wallets `a` and `b`, owned by `merge`, with `a.bal + b.bal <= u64::MAX`.
Return one `wf()` wallet whose balance is the sum. Again no coins can be made: the result must hold
the coins of both.

### Taking an owned struct apart

**R4 · `let Jug { ml, water: Tracked(w) } = j;`** on a struct this function owns changes the
**context**: `w` is the tracked value itself, now owned here (it can be joined, or moved into a new
struct), and what was known about `j` becomes known about its parts: `j.ok()` gives
`w.ml() == ml`. Write `Tracked(mut w)` when you will change `w`, as W2 does: Rust's rule, and in
a proof fn a `let tracked c` changed later without `mut` is E0596 "cannot borrow `c` as mutable".
(Inside a `proof { }` block of an exec fn, Verus happens to accept the change without `mut`; do
not rely on it.) Placeholders: `j: Jug` (owned), `ml: u32`, `w: Water` (tracked).

| Experiment | Verifier |
|---|---|
| probe `assert(w.ml() == ml);` | ✓ known |

**W2 · R4 + R1:** top up an owned `Jug` with `extra` Water: take it apart (R4), pour in (R1), and
build a new Jug from the parts, `Jug { ml: ml + n, water: Tracked(w) }`. The pattern is
`Tracked(mut w)`, since the pour changes `w`.

| Experiment | Verifier |
|---|---|
| off W2 `proof { w.pour_in(extra); }` | ✗ postcondition `r.ok()` · ✘ `r.ok()` |

The exercise takes apart two wallets and joins one's coins into the other's.

## Traps

- **`@` is a copy for specs, not the tracked value.** `from.coins@.split(..)` is a mode error
  ("cannot take mutable borrow of ghost-mode place"). Change the Coins in a field with
  `from.coins.borrow_mut().split(..)` (R2).
- **Behind `&mut`, the coins cannot be moved out.** `let Tracked(c) = from.coins;` in `pay` is
  E0507, and rustc's suggested fix `&from.coins` is E0507 again ("cannot move out of a shared
  reference"): a `Tracked(c)` pattern always moves. Use `.borrow_mut()` (R2). In `merge`, where
  the wallets are owned, the same pattern on the whole wallet is right (R4).
- **`split` takes a `nat`:** pass `k as nat`, not the `u64` `k` (E0308).
- **`wf()` is checked at the return, not in between** (R3). Update the coins and the balance in
  either order.
- **No coins can be made here.** `Coins { amount: k }` is "disallowed: constructor for an opaque
  datatype" outside `money`, and `mint` needs a `MintCap` that you do not have. A tracked struct
  whose fields are all `pub` can be built by any code: the private field is the lock.
- **Tracked values can be dropped.** Leaving split-off coins unused is not an error by itself;
  `wf()` on the receiving wallet is what fails.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| call a proof fn that changes tracked `c` | `c.join(d);` in a proof fn, `proof { c.join(d); }` in an exec fn | R1 |
| carve `k` units off tracked `c` | `let tracked part = c.split(k as nat);` | R1 |
| change tracked state in a field of `&mut w` | `proof { w.coins.borrow_mut().join(d); }`, or `let tracked p = w.coins.borrow_mut().split(k as nat);` | R2 |
| keep the exec number in step | `w.bal = w.bal - k;` after (or before) the tracked change | R3 |
| take an owned struct apart, tracked field included | `let Wallet { bal: x, coins: Tracked(mut c) } = w;` (`mut` if `c` will change) | R4 |
| wrap tracked `c` into a new struct | `Wallet { bal: x, coins: Tracked(c) }` | W1, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
