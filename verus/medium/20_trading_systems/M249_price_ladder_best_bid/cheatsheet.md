# M249 · Price ladder with a cached best bid: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R1 and R2 are
methods of `Row`, W1 of `Slots`). Toggle its step, save, and watch the same errors appear. Generic annotations
are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else`, `while` loops with
invariants, `u8`/`u64`/`usize`, `Vec` and its view `v@`, `struct`, `Option`, `spec fn`, and `&mut`
parameters with `old(x)`/`final(x)` (E142). **New here:** `Vec::set` on a field of `&mut self`, an
`Option<usize>` cache kept right by a frozen `wf` (frozen: it sits between `// BEGIN SPEC` and `// END SPEC`, and you may not change it), a downward `while` scan whose guard protects
`i - 1`, `decreases`, loop isolation for a struct field, and the "everything scanned so far" invariant.

**The ladder (frozen: given, you may not change it).** One side (the bids) of one book, as a fixed array of 16 price levels, the way
array-based books in low-latency trading systems store it. Level `k` is the price `base + k` ticks (a
tick is the minimum price step; `base` is not stored). Quantities are integer shares.

| Field | What it is |
|---|---|
| `qty: Vec<u64>` | `qty[k]`: shares resting at level `k`; `0` = empty; always 16 entries |
| `best: Option<usize>` | the cached best bid: the highest nonempty level, `None` when every level is empty |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M249` checks that.
To try a step of the exercise on its own, copy the file and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `final(self).wf()`, ✘ `(mut_ref_future(old(self))).wf()` | at that return one of wf's clauses is not known for the new state; the tree goes on to the clause | read the next `✘` line, then supply the missing fact or assignment |
| postcondition not satisfied, ✘ `….qty.view().index(j) == 0` | wf's "every level above best is empty" (or "every level is empty") is not known | assign `best` where the old value no longer fits (R2), or the scan's empty-range invariant (R4) |
| postcondition not satisfied, ✘ `….qty.view().index(i) > 0` | the cached index is not known to be nonempty | the cache was not reassigned after its level was emptied: rescan and assign it (R2, R4) |
| postcondition not satisfied, ✘ `… =~= ….view().update(old(level), old(new_qty))` | the Vec's view is not the old one with that entry replaced | `self.qty.set(level, new_qty)` (R1) |
| precondition not satisfied (pointing into `std_specs/vec.rs`) on `self.qty[i - 1]`, followed by the line `tmp% < tmp%.view().len()` with no ✘ mark | an index into the Vec is not known to be below its length; inside a loop the field's length is forgotten | restate `self.qty.len() == 16` and the bound on `i` in the invariant (R3) |
| possible arithmetic underflow/overflow, ✘ `0 <= i - 1` | `i - 1` on a `usize` where `i > 0` is not known | test `i > 0` to the left of `&&` (R3) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met | information printed beside a real error (an index in spec code); not an error itself | fix the real error |

How the trees print this problem's terms: `mut_ref_current(old(self))` is `old(self)` and
`mut_ref_future(old(self))` is `final(self)`; `old(level)` is the parameter `level` as passed.
`qty.view().index(j)` is `qty[j]` (spec indexing, `qty@[j]`). `tmp%` is a temporary such as the
already computed `i - 1` or `self.qty`.

---

## Part 1 · `update`

Statement: `update(level, new_qty)` sets `qty[level]` to `new_qty`, changes no other level, and keeps
`wf`. `wf`: `qty` has 16 entries; `best == Some(i)` means `i < 16`, `qty[i] > 0` and every level above
`i` is empty; `best == None` means every level is empty. For each `qty` only one `best` satisfies
`wf`, so the two `ensures` clauses pin the new state. The cases: a nonempty level above the best (or
with no best) becomes the best; emptying the best level moves the best down to the highest nonempty
level below it, or to `None`; in the other cases `best` stays. The spec pins the new state, not the cost: see the
end of W1 and the Traps.

### Changing the state

**R1 · `self.v.set(k, x)`** changes the **context**: afterwards `self.v@` is
`old(self).v@.update(k, x)`, with the same length and only entry `k` replaced. The call needs
`k < self.v.len()`. Other fields are not touched: a field the body does not assign keeps its old
value, so `final(self).low == old(self).low` holds with nothing to write. Placeholders: the `Row` of
10 lamps, `level: Vec<u8>` (`qty` in the exercise), the method `r1_set(k, x)`.

| Experiment | Verifier |
|---|---|
| off R1 `self.level.set(k, x);` | ✗ postcondition `final(self).level@ == old(self).level@.update(k as int, x),` · ✘ `(mut_ref_future(old(self))).level.view() =~= (mut_ref_current(old(self))).level.view().update(old(k), old(x))` |
| probe `assert(self.level.len() == 10);` | ✓ known |
| probe `assert(self.level[k as int] == x);` | ✓ known |

The tree prints `final(self).level@ == …` as `=~=`: two sequences are compared element by element.

**R2 · an `Option<usize>` cache kept right by `wf`** changes the **goal list**: `ensures
final(self).ok()` is a goal at every return, so after a change to the Vec the body must assign the
cache, `self.low = Some(k);`, wherever its old value no longer fits. Where the old value still fits,
leave it alone. Setting the cache to `None` "to be safe" is wrong as soon as anything is nonempty.
Placeholders: `Row`'s `low`, the LOWEST lamp that is on (`best`, the highest nonempty level, in the
exercise), the method `r2_light(k)`, which turns lamp `k` on.

| Experiment | Verifier |
|---|---|
| off R2 `if lower { self.low = Some(k); }` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).ok()` · ✘ `(mut_ref_future(old(self))).level.view().index(j) == 0` |
| probe `self.low = None;` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).ok()` |

Without the step, a lamp below the cached one is on: `ok()`'s "every lamp below `low` is off" fails.

### The scan

**R3 · a downward scan `while i > 0 && v[i - 1] == 0 … decreases i`** changes the **goal list**.
`i - 1` on a `usize` has an underflow goal, and `&&` evaluates its right side knowing the left side was
true, so the guard reads `v[i - 1]` only when `i > 0`. `decreases i` adds the goal that each pass
makes `i` smaller; `>= 0` holds by the type, since a `usize` is never negative. The body's `i = i - 1`
makes `i` smaller, and the guard `i > 0` is what keeps that `i - 1` from underflowing. After the loop the guard is
false: `i == 0`, or `v[i - 1] != 0`. Inside the loop the `requires` are forgotten (loop isolation), so
the bound that makes `v[i - 1]` a valid index, `i <= v.len()`, is part of the invariant. The same
holds for a struct field: inside the loop `self.v.len()` is known only from the invariant.
Placeholders: `v: &Vec<u8>`, the start `from <= v.len()` (`level` in the exercise).

| Experiment | Verifier |
|---|---|
| probe `let first = v[i - 1];` | ✗ overflow `let first = v[i - 1];` · ✘ `0 <= i - 1` |
| off R3 `from <= v.len(),` | ✗ precondition `while i > 0 && v[i - 1] == 0` |
| probe `assert(i == 0 \|\| v[i - 1] != 0);` | ✓ known |

The first probe reads `v[i - 1]` before the loop, where `i == from` may be 0.

**R4 · `invariant forall|j: int| i <= j < from ==> v[j] < 100`** ("every entry scanned so far
fails the test") changes the **goal list**. It holds at the start (`i == from`: nothing is scanned) and
each pass keeps it, since the guard said `v[i - 1] < 100` before `i` went down. After the loop it
combines with the false guard: either `i == 0` and every entry below `from` fails, or `v[i - 1]`
passes and is the highest entry below `from` that does. It says nothing about the entries at or above
`from`, which the scan never read: a fact about those has to come from somewhere else. Placeholders:
`v: &Vec<u8>`, the start `from <= v.len()`, the test `v[j] >= 100` ("nonempty" in the exercise), the
result `Option<usize>`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|j: int\| i <= j < from ==> v[j] < 100,` | ✗ postcondition `r is None ==> forall\|j: int\| 0 <= j < from ==> v[j] < 100,` · ✗ postcondition `r is Some ==> r->0 < from && v[r->0 as int] >= 100` · ✘ `old(v).view().index(j) < 100` |
| probe `assert(forall\|j: int\| i <= j < v.len() ==> v[j] < 100);` | ✗ unknown |

The probe sits after the loop and asks about the whole rest of `v`, up to `v.len()`: unknown, since
nothing is known about the entries from `from` up.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** a table of 10 slots, `Slots { owner: Vec<u8>, free: usize }`.
`owner[k]` is the id of the task holding slot `k` (`0` = free); `free` caches the LOWEST free slot,
or `10` when every slot is taken: a sentinel, not an `Option`. `ok()`: `owner` has 10 entries,
`free <= 10`, every slot below `free` is taken, and slot `free` is free when `free < 10`.
`w1_take(id)` gives slot `free` to task `id > 0`. That always invalidates the cache, so there is no
case split: write the slot (R1), then scan UPWARD from the next slot for the first free one. The
invariant: the bound `i <= 10`, the field's length restated (loop isolation, R3), and "every slot
below `i` is taken" (R4). That last one holds at the start only because `ok()` said every slot below
the old `free` was taken and `set` gave that slot to `id`. After the loop the cache is assigned (R2):
`i` itself, which is `10` when the scan ran off the end.

| Experiment | Verifier |
|---|---|
| off W1 `i <= 10,` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).free <= 10` |
| off W1 `self.owner.len() == 10,` | ✗ precondition `while i < 10 && self.owner[i] != 0` |
| off W1 `forall\|j: int\| 0 <= j < i ==> self.owner[j] != 0,` | ✗ postcondition `final(self).ok(),` · ✘ `!((mut_ref_future(old(self))).owner.view().index(j) == 0)` |
| probe `assert(self.owner@ == old(self).owner@.update(k as int, id));` | ✓ known |
| off W1 `self.free = i;` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).owner.view().index((mut_ref_future(old(self))).free) == 0` |

The probe sits after the loop: the loop does not modify `self`, so the facts from before it about
`self` are known again there. The tree prints `x != 0` as `!(x == 0)`.

The exercise is W1 with four things W1 does not show. The cache is an `Option<usize>`, so wf ties
`None` to "every level is empty" and the scan's result is `None` or `Some(..)` (R4). There are four
cases (GOAL), and only emptying the best level needs a scan; the others are R1's set and R2's "move
the cache" or "leave it". The scan runs DOWN from `level` (R3, R4): you work out its bound, guard,
`decreases`, start, and which facts from `requires` and `wf` it must restate. And after the loop,
`wf` for the new state needs three facts together: the scan's empty range (R4), `qty[level] == 0` from
the `set` (R1), and the old `wf`'s "every level above the old best is empty". The last two are facts
about `self` from before the loop. The loop does not assign `self`, so they are known again after it
(W1's probe), and the invariant's range may stop at `level` or run on to 16: both verify.

A rescan of the whole ladder from the top on every update (R4 with `from` = 16, no case split) also
meets the spec: the verifier checks the new state, not how many levels were read. It defeats the
cache, which exists so that an update reads no levels at all unless it empties the best one, and
then only the levels below it. Write the four cases.

## Traps

- **Emptying the best level must rescan.** `self.best = None;` there fails `wf` whenever a lower level
  is still nonempty, and leaving `best` alone fails because its level is now empty.
- **A full rescan from the top passes, but it is not the exercise.** It reads up to 16 levels on
  every update, which is the cost the cache is there to avoid; the spec cannot see cost, so it accepts
  it. Scan only when the best level is emptied, and start at `level`.
- **A nonempty level above the best must move the best up.** Without that assignment `wf`'s
  "every level above best is empty" fails.
- **The boundary.** At `level == best` with `new_qty > 0` either test (`level > b` or `level >= b`)
  works, since that level stays nonempty; `level < b` instead of `level > b` fails.
- **An unassigned field keeps its old value.** That is what the "best stays" cases rely on; no
  assignment is needed there.
- **Exec `-` can underflow, and the scan must stop at 0.** Write the guard `i > 0 && self.qty[i - 1]
  == 0`, in that order. Scanning with `i` on the level itself, `while self.qty[i] == 0 { i = i - 1; }`,
  underflows when every level at or below `level` is empty.
- **Loop isolation.** Inside the loop the `requires` and `wf` are not known: restate `level < 16`
  and `self.qty.len() == 16`, or the read `self.qty[i - 1]` is not known to be in bounds.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| write one entry of a Vec field | `self.qty.set(level, new_qty);` (view becomes `old(self).qty@.update(level, new_qty)`) | R1 |
| move the cache when its old value no longer fits | `if lower { self.best = Some(level); }` | R2 |
| a field that keeps its old value | write nothing | R1 |
| scan down without underflow | `while i > 0 && v[i - 1] == 0 invariant … decreases i, { i = i - 1; }` | R3 |
| a fact from `requires` or from `wf` inside the loop | restate it in the invariant (`self.qty.len() == 16`) | R3 |
| everything scanned so far fails the test | `invariant forall\|j: int\| i <= j < from ==> v[j] < 100` | R4 |
| a fact about entries the scan never reads | it comes from before the loop (`requires`, the old `wf`, the `set`); after a loop that does not assign `self` it is known again | R4 W1 |
| the result of the scan | `if i == 0 { None } else { Some(i - 1) }` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
