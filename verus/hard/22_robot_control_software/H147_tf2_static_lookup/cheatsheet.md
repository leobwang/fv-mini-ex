# H147 · tf2 lookup in a static transform tree: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with `invariant` and
`decreases`, `Vec` and its view `v@`, structs, `spec fn`, `proof fn`, arithmetic in spec code on `int`.
**New here:** an exec struct with a spec version (`t@`); exec code that repeats the cases of a spec
fn; a recursive spec fn that follows a parent array; a walk whose invariant splits that recursion in
two; a bound that grows with the steps; induction where a second argument changes; choosing the
values at which a `forall` is used.

**Terms.** A *frame* is a coordinate system attached to a part of the robot. A *transform* turns
coordinates in one frame into coordinates in another: here `r` quarter turns counter-clockwise, then a
shift by `(tx, ty)`. A robot's transforms in the plane (a turn and a shift) are called *SE(2)*.
`compose(a, b)` does `b` first and then `a`, and `inv(t)` undoes `t`. In the *frame tree* each frame
except the root (frame 0) stores one transform, to its *parent*. `to_root(tree, i)` composes the
transforms from frame `i` to the root. `in_root(tree, i, p)` moves one point `p` along the same way.

`rot_ccw` is written `pub open spec fn`, the other spec functions plain `spec fn`. `pub` lets other
modules use it and `open` lets them see its body. This file has no other module, so here the two
forms mean the same.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H147` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, with `✘` on `.r`, `.tx` or `.ty` in the tree | that field of the result differs from the spec's field, or is not known to be equal | a wrong case (R2), a missing model invariant (R5), or a missing lemma call (R7, R8) |
| precondition not satisfied (at a call) | a `requires` of the called `fn` is not known there | the bound in the invariant (R6); for `v[i]`, the range of `cur` (R5) |
| invariant not satisfied at end of loop body | the invariant and one pass do not give the invariant again | the right order in the combination (R3), or an invariant that grows with the steps (R6) |
| possible arithmetic underflow/overflow | an exec `+` or unary `-` may leave its type's range | a two-sided bound in `requires` (R1, R2) |
| could not prove termination (at a recursive call) | the call's argument is not known to be smaller | call only under `i > 0`, with the model fact "the parent is smaller" in `requires` (R7) |
| recursive function must have a decreases clause; loop must have a decreases clause | nothing is verified yet | `decreases i,` (the lemma), `decreases cur,` (the loop) |
| note: while loop (or: function body check): not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus listed only the first failures, so the same mistake can show other errors when the lines are in another order | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only: a `✔` on a later field was checked as if the fields above it were equal, so below a `✘` it proves nothing (R8) |

In the trees Verus writes `t@` as `t.view()`, a parameter as `old(t)`, a value without a name as
`tmp%`, a cast as `clip(u32, …)`, and hex literals in decimal: `1048576` is `0x10_0000`.

---

## Part 1 · `lookup`

Statement: `tree.tf[i]` takes coordinates in frame `i` to its parent's frame. Return the transform
that takes coordinates in frame `source` to frame `target`: up from `source` to the root, then
down to `target`. As a spec it is `compose(inv(to_root(target)), to_root(source))`.

### The machine version of a transform

**R1 · a contract on `r@`** changes the **goal**. `Slide` is the exec struct and `S1` its spec version
with `int` fields; `s@` is `s.view()`. An `ensures r@ == S1 { … }` is one goal per field. The verifier
unfolds `view` by itself, so a fact about `s.off` is a fact about `s@.off`. What it needs from you is
the bound for the exec arithmetic. Placeholders: `s: &Slide`.

| Experiment | Verifier |
|---|---|
| off R1 `s.off <= 1000,` | ✗ overflow `Slide { flip: s.flip, off: s.off + 1 }` · ✘ `s.off + 1 < 2147483648` |
| probe `assert(s@.off == s.off);` | ✓ known |
| probe `if s.flip { return Slide { flip: false, off: s.off + 1 }; }` | ✗ postcondition `r@ == (S1 { flip: s@.flip, off: s@.off + 1 }),` · ✘ `r.view().flip == old(s).view().flip` |

**R2 · exec code for a spec fn with cases** changes the **goal list**. Exec code cannot call a `spec fn`,
so it repeats the cases with an `if`, and each branch is checked under its own condition. A branch
that negates a field adds an overflow goal for the `-`, and the shift adds one for the `+`. Two-sided
bounds on both arguments settle them. Placeholders: `a b: &Slide`, the spec fn `chain(a, b)` (`b`
first, then `a`), which places `b.off` with `a`.

| Experiment | Verifier |
|---|---|
| off R2 `-1000 <= b.off <= 1000,` | ✗ overflow `let x = if a.flip { -b.off } else { b.off };` · ✗ overflow `Slide { flip: a.flip != b.flip, off: x + a.off }` · ✘ `x + a.off < 2147483648` |
| probe `let x = b.off;` | ✗ postcondition `r@ == chain(a@, b@),` · ✘ `r.view().off == chain(old(a).view(), old(b).view()).off` |

The probe forgets that `a` may flip what `b` did: the shift of the inner map has to go through the
outer one.

**R3 · laws of small non-recursive spec fns** are already in the **context**. The verifier unfolds
every call, and what is left is linear arithmetic with cases. So "the composition moves a point like
one map after the other" and "grouping does not matter" need no lemma. A false law stays unproved:
the order matters. Placeholders: `a b c: S1`, `x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(place(chain(a, b), x) == place(a, place(b, x)));` | ✓ known |
| probe `assert(chain(chain(a, b), c) == chain(a, chain(b, c)));` | ✓ known |
| probe `assert(chain(a, b) == chain(b, a));` | ✗ unknown |

### The walk to the root

**R4 · a recursive spec fn along a parent array** changes the **context** by one level per call that
appears. Its body starts with a test (`0 < i < up.len() && up[i] < i`) that makes the recursion end.
The verifier takes the recursive branch only when it knows that test, and the last part of it comes
from the model fact `downhill(up)`. Placeholders: `up: Seq<usize>`, `up[i]` the next town on the way
to town 0, `hops(up, i)` the number of roads.

| Experiment | Verifier |
|---|---|
| off R4 `downhill(up),` | ✗ postcondition `hops(up, i) == hops(up, up[i] as int) + 1,` |

**R5 · the invariant of a walk** changes the **goal list**. It says "the answer for the start is the
answer for the current town, combined with what the walk has collected". Before the loop, nothing is
collected and the two answers are the same. One pass moves one level of the recursion from the first
part to the second. At town 0 the first part is 0, and what was collected is the answer. The loop
also needs the model restated (loop isolation: `requires` are not known inside) and the range of
`cur`. Placeholders: `up: &Vec<usize>`, `i: usize`, the current town `cur`, the count `n: usize`.

| Experiment | Verifier |
|---|---|
| off R5 `downhill(up@),` | ✗ invariant maintained `cur <= i < up.len(),` · ✗ invariant maintained `hops(up@, i as int) == hops(up@, cur as int) + n,` |
| off R5 `cur <= i < up.len(),` | ✗ precondition `cur = up[cur];` · ✗ invariant maintained `hops(up@, i as int) == hops(up@, cur as int) + n,` |
| off R5 `hops(up@, i as int) == hops(up@, cur as int) + n,` | ✗ postcondition `n == hops(up@, i as int),` |
| off R5 `n + cur <= i,` | ✗ overflow `n = n + 1;` · ✘ `n + 1 < 18446744073709551616` |
| probe `assert(n == hops(up@, i as int));` | ✗ unknown |

The probe stands inside the loop: the count alone is not yet the answer.

**R6 · a bound that grows with the steps** changes the **goal list**. A step adds at most `0xFFFF`, so
`t <= 0xFFFF * n` is kept, where `n` counts the steps. A constant bound would not be kept: from
`t <= K` a step gives only `t <= K + 0xFFFF`. The bound is useful only with a limit on `n`, and
the numbering gives one: every step lowers `cur` by at least 1, so `n + cur <= i`. `n` appears only in
the proof, so it is `ghost` and changed in a `proof` block. Placeholders: `fee: &Vec<u16>`, the total
`t: u32`, at most 1000 towns.

| Experiment | Verifier |
|---|---|
| off R6 `n + cur <= i,` | ✗ overflow `t = t + fee[cur] as u32;` · ✗ postcondition `t <= 0xFFFF * 1000,` |
| off R6 `t <= 0xFFFF * n,` | ✗ overflow `t = t + fee[cur] as u32;` · ✗ postcondition `t <= 0xFFFF * 1000,` |

### Worked combination

**W1 · R4 + R5 + R6:** the fees from town `i` to town 0, added up on a walk. The invariants are R5's
split of the recursion, now for `toll`, and R6's bound. After the loop `cur == 0`, so `toll` of `cur`
is 0. Placeholders: `toll(up, fee, i)` the fees from `i` to town 0, the total `t: u32`.

| Experiment | Verifier |
|---|---|
| off W1 `toll(up@, fee@, i as int) == toll(up@, fee@, cur as int) + t,` | ✗ postcondition `t == toll(up@, fee@, i as int),` |
| off W1 `n + cur <= i,` | ✗ overflow `t = t + fee[cur] as u32;` |
| off W1 `t <= 0xFFFF * n,` | ✗ overflow `t = t + fee[cur] as u32;` |
| probe `assert(toll(up@, fee@, cur as int) == toll(up@, fee@, up[cur as int] as int) + fee[cur as int]);` | ✓ known |
| probe `assert(toll(up@, fee@, cur as int) == 0);` | ✓ known |

In the exercise the walk collects a transform instead of a number, so `+` becomes `compose`, and the
two sides of `compose` are not interchangeable (R3).

## Part 2 · `lookup_same_point`

Statement: let `t` be the transform that `lookup` returns. A point `p` of frame `source` and its image
`apply(t, p)` in frame `target` are the same point of the root frame. `in_root` moves points edge by
edge, so this checks `lookup`'s formula against the tree without using `compose`.

**R7 · induction where a second argument changes** changes the **context**. The recursive call gives
the statement for the next town. `purse(up, fee, i, x)` passes `x + fee[i]` on to the next town, so
the call must be made with that value, not with `x`: the lemma's `x` is a parameter so that the call
can choose it. `decreases i` allows the call, because the next town has a smaller number.
Placeholders: `up: Seq<usize>`, `fee: Seq<u16>`, `x: int`, `purse` the trip with a purse that grows.

| Experiment | Verifier |
|---|---|
| probe `assert(purse(up, fee, up[i] as int, x + fee[i]) == toll(up, fee, up[i] as int) + x + fee[i]);` | ✗ unknown |
| off R7 `r7_purse(up, fee, up[i] as int, x + fee[i]);` | ✗ postcondition `purse(up, fee, i, x) == toll(up, fee, i) + x,` |

The probe stands above the call and is exactly what the call supplies.

## Part 3 · `lookup_unique`

Statement: a transform that sends every point of frame `source` to the same root point as before,
seen from frame `target`, is the one `lookup` returns. So `lookup`'s contract leaves no other choice.

**R8 · using a `forall` at chosen values** changes the **context**. The verifier uses a `forall` only
at values for which the term marked `#[trigger]` appears, and it does not try values by itself. Write
the term at the value you want, in an `assert` or as part of a lemma call's `ensures`. Placeholders:
`a b: S1` with `forall|x: int| #[trigger] place(a, x) == place(b, x)`.

| Experiment | Verifier |
|---|---|
| off R8 `assert(place(a, 0) == place(b, 0));` | ✗ postcondition `a == b,` · ✘ `old(a).flip == old(b).flip` |
| probe `assert(a.off == b.off);` | ✓ known |
| probe `assert(a.flip == b.flip);` | ✗ unknown |
| off R8 `assert(place(a, 1) == place(b, 1));` | ✗ postcondition `a == b,` · ✘ `old(a).flip == old(b).flip` |

The probes stand between the two asserts: the mark 0 shows the shift, and the flip needs a second mark.
Both `off` rows show the same tree, `✘` on `.flip` and `✔` on `.off`, but only the mark 0 settles
`.off`. The mark 1 alone does not: `assert(a.off == b.off);` fails with it. The tree gives `✔`
because it checks `.off` as if `.flip` were equal. To learn what one mark gives, assert one field.

In the exercise a term `in_root(…)` says nothing about `t`'s fields until `lemma_in_root` turns it
into an `apply` (R7), so each chosen point needs the lemma on both sides of the equation.

## Traps

- **The new edge goes on the left.** `compose(a, b)` does `b` first. The walk meets the edges in the
  order in which a point crosses them, so each new edge comes after all collected ones.
- **The shift is turned too.** `inv(t)` is not `{-r, -tx, -ty}`: undoing the shift happens before the
  turn back, so the negated shift is turned. Likewise the transform between two frames is not the
  difference of their shifts.
- **`(4 - r) % 4`, not `4 - r`.** For `r == 0` the second gives 4, which is not a valid turn. On `u8`
  a negation `-r` does not compile, and `(a.r + b.r) % 4` needs the `%` too.
- **Read the edge before moving `cur`.** After `cur = tree.parent[cur]`, `tree.tf[cur]` is another
  frame's edge.
- **A constant bound is not an invariant.** `within(acc, 64)` holds at every step but is not kept: from
  it alone, one more edge gives only `within(acc, 65)`. Let the bound grow with the steps (R6).
- **Without the bound, `t@ == to_root(…)` fails as well.** The bound also says `acc.r < 4`, which the
  last step (composing with `ident()`) needs.
- **`tree.tf[cur]` is not copied.** `let e = tree.tf[cur];` is rustc error E0507. Borrow it:
  `&tree.tf[cur]`.
- **Spec indices are `int`.** `to_root(*tree, i)` with `i: usize` is E0308: write `i as int`, and
  `tree.parent[i] as int` in the recursive call.
- **Proving the equation for every `p` does not finish `lookup_unique`.** An `assert forall` over all
  points still leaves you to name the two points at which it is used (R8).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the spec version of an exec struct | `s@`, with `spec fn view(&self) -> S1` in `impl Slide` | R1 |
| a contract on all fields at once | `ensures r@ == f(a@, b@)` | R1, R2 |
| a spec fn's cases in exec code | `let x = if a.flip { -b.off } else { b.off };` | R2 |
| no overflow on `-` and `+` | two-sided bounds on the fields in `requires` | R2 |
| "one map after the other", regrouping | nothing: known for small non-recursive spec fns | R3 |
| unfold a recursion along a parent array | have the model fact "the parent is smaller" in the context | R4 |
| a walk computes a recursive spec fn | `invariant f(i) == f(cur) + collected`, `decreases cur` | R5, W1 |
| a total along a walk cannot overflow | `invariant n + cur <= i, t <= K * n` with `let ghost mut n: int = 0;` | R6 |
| step a ghost counter | `proof { n = n + 1; }` | R6 |
| induction with a changing argument | recursive call with the value the unfolded spec fn passes on | R7 |
| use a `forall` at a value you choose | `assert(…)` of its trigger term at that value, or a lemma call that mentions it | R8 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
