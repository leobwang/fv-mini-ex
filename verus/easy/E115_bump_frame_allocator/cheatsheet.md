# E115 · Bump frame allocator: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, structs and `impl` blocks, `u32`/`u64`,
`if`/`return`, `Option`, `spec fn`, `proof { }` blocks, `Set`. **New here:** a `&mut self` method
with `old(self)`/`final(self)`, a `Ghost<Set<nat>>` field updated in a `proof { }` block, a
well-formedness predicate `wf()` in `requires` and `ensures`, an `Option` result specified with
`match`, and the allocator spec pattern of this topic (fresh, exact ghost change, failure only
when exhausted).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E115` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return, what the verifier knows does not imply that clause | the missing field update (R1), the missing ghost update (R2), or `wf()` in the `requires` (R3) |
| postcondition not satisfied on a `match r { … }` clause | the arm for the value returned there is not proved; the tree marks the part with ✘ | for `None`: return it only in the exhausted case (R4); for `Some`: the ghost update (R2) |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave its type's range | the test that sends the boundary case to `return None` first (R4) |
| assertion failed | the asserted fact is not known there | the step that supplies it |
| The result of `final` must be dereferenced | a whole `final(self)` (or `final(v)`) compared with `==`; Verus stops before it verifies | write `*final(self) == *old(self)`; a field needs no `*`: `final(self).end` |
| The Verus types 'nat' and 'int' can only be used in ghost code | exec code used `f as nat`, for example a ghost update outside `proof { }` | move the update into `proof { }` (R2) |

In the trees Verus writes `final(self)` as `mut_ref_future(old(self))` and `old(self)` as
`mut_ref_current(old(self))`. A ghost field `s.used@` appears as `s.used`, and set membership
`s.contains(f)` as `s.to_iset().contains(f)`.

---

## Part 1 · `alloc`

Statement: a bump allocator hands out physical frames (4 KiB pages, numbered `0, 1, 2, …`) in
order and never takes one back. `next: u64` is the next frame to hand out and `end: u64` is one
past the last frame of memory. The ghost set `used: Ghost<Set<nat>>` holds every frame handed out
so far; it is proof-only state, erased from the compiled code. `wf()` says `next <= end` and that
`used` is exactly the frames `0 .. next - 1`. `alloc` keeps `wf()` and `end`. On success it returns
`Some(f)` with `f < end`, `f` not in `used` before (fresh), and `used` grown by exactly `f`. It may
return `None` only when memory is exhausted (`next == end`), and then nothing changes. Every
allocator of this topic has these three parts: freshness, the exact ghost change, and failure only
under a stated condition, so a solution that always fails cannot pass.

### Fields of a `&mut self`

**R1 · `&mut self` and a field assignment `self.count = e;`** change the **context**: afterwards
`self.count == e`, and every other field keeps its value. In the `ensures`, `old(self)` is `self`
at the call and `final(self)` is `self` at the return; in the body `old(self)` still means the value
at the call. Placeholders: a `Meter` with `count`, `limit: u32` and a ghost set `marks`.

| Experiment | Verifier |
|---|---|
| off R1 `self.count = self.count + 1;` | ✗ postcondition `final(self).count == old(self).count + 1` · ✘ `(mut_ref_future(old(self))).count == (mut_ref_current(old(self))).count + 1` |
| probe `assert(self.limit == old(self).limit);` | ✓ known |

### A ghost field

**R2 · a `Ghost<Set<nat>>` field** changes the **context** only through ghost code. In a
`proof { }` block, `self.marks@ = self.marks@.insert(x as nat);` gives the field a new spec value,
and afterwards `self.marks@` is the old set with `x` added. Exec code never reads or writes it
(the field takes no space at run time). Placeholders: the `Meter`, `x: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.marks@ == old(self).marks@.insert(x as nat));` | ✗ unknown |
| off R2 `proof { self.marks@ = self.marks@.insert(x as nat); }` | ✗ postcondition `final(self).marks@ == old(self).marks@.insert(x as nat)` · ✘ `(mut_ref_future(old(self))).marks == (mut_ref_current(old(self))).marks.insert(old(x))` |
| probe `assert(self.marks@.contains(x as nat));` | ✓ known |

The first probe sits before the update, the last one after it.

### The well-formedness predicate

**R3 · `requires old(self).ok()` / `ensures final(self).ok()`** change the **context** and the
**goal list**. As a `requires` the predicate links the exec counter to the ghost set at the start;
as an `ensures` it is a goal at every return, so the next call can rely on it again. "Not recorded
before" is read off it: `count` is not `< count`, so `count` is not in `marks`. No `assert` is
needed: the goal `!marks.contains(k)` mentions `marks.contains(k)`, the term that makes the
verifier use the `forall` at `k`. Placeholders: the `Meter`; `ok()` is `count <= limit` and
`marks` contains exactly `0 .. count - 1`.

| Experiment | Verifier |
|---|---|
| off R3 `old(self).ok(),` | ✗ postcondition `final(self).ok(),` · ✗ postcondition `!old(self).marks@.contains(k as nat),` · ✘ `!((mut_ref_current(old(self))).marks.to_iset().contains(k))` |
| probe `assert(!self.marks@.contains(self.count as nat));` | ✓ known |

### An `Option` result

**R4 · `ensures match r { Some(x) => A, None => B }`** changes the **goal list**: each return
proves only the arm for the value it returns. `B` says when failing is allowed and that nothing
changed: `*final(self) == *old(self)` compares the whole struct, so `final` and `old` are
dereferenced. The test that sends the empty case to `None` also keeps the subtraction in range.
Placeholders: a `Stock` with `left: u32`.

| Experiment | Verifier |
|---|---|
| probe `return None;` | ✗ postcondition `None => old(self).left == 0 && *final(self) == *old(self),` · ✘ `(mut_ref_current(old(self))).left == 0` |
| off R4 `return None;` | ✗ overflow `self.left = self.left - 1;` · ✘ `0 <= (mut_ref_current(self)).left - 1` |

The probe is the exercise's stub in miniature: an unconditional `None` fails the `None` arm.
Without the step only the overflow is reported: after a failed check Verus assumes it and goes on.

### Worked combinations

**W1 · R1 + R2 + R3 + R4:** a `Pool` that hands numbers out from the top down. `free` is the ghost
set of numbers still free, exactly `0 .. low - 1`. A take returns `None` when `low == 0`;
otherwise it moves `low` down by one, removes the new `low` from `free` in a proof block, and
returns it. That it was free follows from `ok()` at entry (R3).

| Experiment | Verifier |
|---|---|
| off W1 `return None;` | ✗ overflow `let k = self.low - 1;` · ✘ `0 <= (mut_ref_current(self)).low - 1` |
| off W1 `self.low = k;` | ✗ postcondition `final(self).ok(),` · ✘ `k < (mut_ref_future(old(self))).low` |
| probe `assert(old(self).free@.contains(k as nat));` | ✓ known |
| off W1 `proof { self.free@ = self.free@.remove(k as nat); }` | ✗ postcondition `final(self).ok(),` · ✗ postcondition `Some(k) => old(self).free@.contains(k as nat)` · ✘ `(mut_ref_future(old(self))).ok()` |

The exercise is W1 counting up with a set of used frames: test for a frame left, hand out `next`,
move `next` up, and `insert` instead of `remove`.

## Traps

- **Always returning `None` does not pass.** The `None` arm demands `next == end` (R4's probe).
- **A whole `final(self)` must be dereferenced** in `==`: `*final(self) == *old(self)`. A bare
  `final(self) == old(self)` stops Verus before it verifies: "The result of `final` must be
  dereferenced".
- **The ghost update goes in a `proof { }` block.** `self.used@ = self.used@.insert(f as nat);`
  in exec code stops Verus before it verifies: "The Verus types 'nat' and 'int' can only be used
  in ghost code". The exec form `self.used = Ghost(self.used@.insert(f as nat));` also works:
  the argument of `Ghost(…)` is ghost code.
- **Update the ghost set with the frame handed out**, not with the new `next`: insert `f` (the
  old `next`), so `used` stays exactly `0 .. next - 1`.
- **`f + 1` cannot overflow only inside the test** `self.next < self.end`. Allocating without the
  test gives "possible arithmetic underflow/overflow" at `next == u64::MAX`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| change one field of `&mut self` | `self.next = f + 1;` (the other fields keep their values) | R1 |
| a field at the call / at the return | `old(self).next` / `final(self).next` | R1 |
| add to a ghost set field | `proof { self.used@ = self.used@.insert(f as nat); }` | R2 |
| remove from a ghost set field | `proof { self.free@ = self.free@.remove(k as nat); }` | W1 |
| the state is consistent before and after | `requires old(self).wf()`, `ensures final(self).wf()` | R3 |
| "fresh": not allocated before | `!old(self).used@.contains(f as nat)` (follows from `wf()` at entry) | R3 |
| specify an `Option` result | `ensures match r { Some(f) => …, None => … }` | R4 |
| "nothing changed" | `*final(self) == *old(self)` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
