# H137 · Risk gate under cancel/fill races: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else` and `match`, `u64`/`i64` and
their overflow checks, structs, `Vec` and its view `v@`, `spec fn`, `proof fn`, `proof { }` blocks;
from M037 a recursive sum that peels off the last element and `=~=` on sequences; from E142 `&mut`
parameters with `old`/`final` (an unassigned field keeps its old value); from M245 the exact
`i128` limit test and the worst-case model of a risk gate. **New here:** an enum whose variants
carry fields (`Slot::Live { side, leaves }`), `is` and `->` on it in spec code, a struct invariant
`wf` that you write yourself, a cached counter tied to a spec sum, an update lemma for a recursive
sum proved by induction, calling that lemma on the old view before `Vec::set`, and
`reveal_with_fuel` for a sum over a fixed-length `Vec`.

**The model (frozen):** all quantities are integer shares. Each of the 8 slots holds at most one
order. The exchange's events arrive in any order, one handler call each; the `requires` of each
handler is exactly what the exchange can send.

| Slot state | Means | Counted in the sums | Events it accepts |
|---|---|---|---|
| `Free` | no order | no | `new_order` |
| `Live { side, leaves }` | resting, `leaves` shares open | yes | `on_fill`, `cancel_request` |
| `PendingCancel { side, leaves }` | cancel sent, not confirmed | **yes** | `on_fill`, `cancel_ack` |

A fill that brings `leaves` to 0 frees the slot (`after_fill`). A fill after `cancel_request` is
normal (the cancel and the fill crossed on the wire); a fill after `cancel_ack` cannot happen. The
risk is the worst case of M245: `position + buy_leaves <= max_long` and
`position - sell_leaves >= -max_short`, where the sums count every order that can still fill.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H137` checks that.
To try a SKELETON checkpoint, edit a copy of your file and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied, at `self.slots[i]` or `self.slots.set(i, …)` | `i < self.slots.len()` is not known: the method knows about `self` only what `wf` says | put the slot count in `wf` (R1) |
| postcondition not satisfied, on `final(self).wf()`, ✘ on `open_buys == buy_leaves(…)` | the counter and the sum after the write are not known to agree | call the update lemma before the write (R4), and update the counter by exactly the change |
| possible arithmetic underflow/overflow, ✘ `0 <= (mut_ref_current(self)).open_buys - qty` | the counter is not known to be at least `qty` | the update lemma's ensures (R4): the sum after the write is a `nat` |
| possible arithmetic underflow/overflow, ✘ `… + qty < 18446744073709551616` or on `position + qty as i64` | the fields are not bounded | the limit bounds and `safe()` in `wf` |
| postcondition not satisfied, on `g.wf()` in `new` | a sum over the 8 slots did not unfold far enough | `reveal_with_fuel(buy_leaves, 9)` and the same for `sell_leaves` (R2) |
| postcondition not satisfied, on `ok <==> (… is Free && match side { … })` | the test does not compute the condition exactly (often `>=` for `>` in the Buy test or `<=` for `<` in the Sell test: reaching the limit is allowed) | the M245 test with the counter for the sum |
| postcondition not satisfied, on a lemma's `ensures` (`buy_leaves(s.update(i, x)) == …`) | the induction is missing a step | the recursive call and the two `=~=` asserts (R3) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees: `mut_ref_current(old(self))` and `mut_ref_future(old(self))` are `old(self)` and
`final(self)` in an `ensures`, and `mut_ref_current(self)` is `self`'s current value in the body.
`old(i)`, `old(qty)`, `old(side)` are the arguments as passed. `v.len()` is `spec_vec_len(v)`,
`v@` is `v.view()` and `s[k]` is `s.index(k)`. A slot literal prints without `Slot::`
(`Live { side: old(side), leaves: old(qty) }`), the spec `match side` as
`if old(side) is Buy { … } else { … }`, `-x` as `0 - x`, `x as u64` as `clip(u64, x)` and a
`nat` sum plus a literal as `clip(nat, …)`. Under a failed `<==>` the ✘ marks are unreliable:
read only which clause failed.

---

## Part 1 · `wf`

Statement: write the struct invariant. `new` must give it, every handler requires it and must give
it back, and the frozen `safe()` must hold after every call. The SKELETON gives the roles of its
conjuncts; the formulas are yours.

### The invariant is the whole context

**R1 · a hand-written `spec fn wf(&self)`** that a method `requires` changes the **context** of
that method: it is the only thing the method knows about `self`. So `wf` must carry every fact
the bodies need, here the length that puts `self.items[i]` in bounds. (In the exercise: the slot
count for `self.slots[i]`, the bounds that rule out overflow, the counters' meaning, and `safe()`
itself.) And since every method must give `wf` back, a stronger `wf` is more to prove at each
return: put in what the bodies need, no more. Placeholders: `Shelf { items: Vec<u32>, limit }`,
`wf` with the conjuncts `items.len() == 4` and `limit <= 1000`.

| Experiment | Verifier |
|---|---|
| off R1 `&&& self.items.len() == 4` | ✗ precondition `self.items[i] > self.limit` |

A cached counter in `wf` is W1 (Part 3). The milestone `release_on_request_is_unsafe` at the end of
the file shows, on two concrete slots, why the counters must count `PendingCancel` (R2 proves it).

## Part 2 · `new`

Statement: a gate with 8 `Free` slots, position 0, the given limits (both `<= 10^9`), satisfying
your `wf`.

### Unfolding a sum over a known length

**R2 · `reveal_with_fuel(f, k);`** changes the **context**: from that line on, the recursive spec
fn `f` unfolds up to `k` levels instead of 1. A sum over `n` entries is `n` levels deep, plus one
for the empty sequence: fuel `n + 1`. It works on any sequence of known length: `vec![x; n]` in an
exec fn, `seq![a, b]` in a proof. Like an `assert`, it holds on the paths that ran it: in both arms
of an `if` (or of a `let x = if …`) it carries past the join, but in one arm only, the path through
the other arm does not have it, and a goal after the `if` fails there. At the top level of the body
every path has it. Placeholders: `v = vec![0u32; 4]`, the guide's `total`, fuel 5.

| Experiment | Verifier |
|---|---|
| probe `assert(total(v@) == 0);` | ✗ unknown |
| off R2 `proof { reveal_with_fuel(total, 5); }` | ✗ postcondition `total(v@) == 0` |

The probe sits before the reveal: there `total` unfolds one level only. The exercise needs fuel 9
for 8 slots (fuel 8 fails `g.wf()`), and the milestone counterexample fuel 3 for its two slots.
`n + 1` is always enough; a goal that never needs the empty case can do with less. The milestone's
`buy_leaves(…) > 100` verifies with fuel 2 (two unfoldings give `buy_leaves(…) + 60 + 60` with a
`nat` remainder), while its `live_buys(s) + 60 <= 100` needs all 3 (fuel 2 fails, ✘ on that line).

## Part 3 · `new_order`

Statement: a new order of `0 < qty <= 10^9` shares on `side` for slot `i < 8`. `ok` is true exactly
when slot `i` is `Free` and the worst case after adding `qty` stays within that side's limit
(reaching the limit is allowed). If `ok`, slot `i` becomes `Live { side, leaves: qty }`; if not,
nothing changes. Position and limits never change.

### The update lemma

**R3 · an update lemma for a recursive sum, by induction**: a `proof fn` that calls itself on
`s.drop_last()`, with `decreases s.len()`. The recursive call changes the **context**: it adds the
lemma's `ensures` for the shorter sequence (the induction hypothesis). Two `=~=` asserts say what
the updated sequence minus its last element is: when `i` is the last index, the old
`s.drop_last()`; otherwise `s.drop_last()` updated at `i`. Placeholders: `s: Seq<u32>`, the guide's
`total`, the lemma `total(s.update(i, x)) == total(s) - s[i] + x`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(s.update(i, x).drop_last() =~= s.drop_last());` | ✗ postcondition `total(s.update(i, x)) == total(s) - s[i] + x` |
| off R3 `r3_total_update(s.drop_last(), i, x);` | ✗ postcondition `total(s.update(i, x)) == total(s) - s[i] + x` |
| off R3 `assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));` | ✗ postcondition `total(s.update(i, x)) == total(s) - s[i] + x` |

The exercise's `sum_update` has two sums in its `ensures`; the same three steps prove both.

### Calling it at the right moment

**R4 · `proof { lemma(v@, …); }` in an exec fn** changes the **context**: the lemma's `ensures`,
about the value `v@` has at that line, are known for the rest of the function. Call an update
lemma **before** the write, while `v@` is still the old sequence: after `v.set(i, x)`, `v@[i]` is
already `x`. Because the sum is a `nat`, the lemma also bounds the old entry by the old total, which
is what makes a cached `t - x` safe. Placeholders: `v: &mut Vec<u32>`, the old total `t`, the entry
`x = v[i]`.

| Experiment | Verifier |
|---|---|
| off R4 `proof { r3_total_update(v@, i as int, 0); }` | ✗ overflow `t - x as u64` · ✗ postcondition `t2 == total(final(v)@)` · ✘ `0 <= t - clip(u64, x)` |
| probe `assert(x <= t);` | ✓ known |

### Worked combination

**W1 · R1 + R3 + R4:** a meter of 4 readings with a cached sum `sum: u64`. `wf` ties the cache to
the spec sum (R1); `clear(i)` calls the update lemma (R3) on the readings as they are, before the
write (R4), then lowers the cache by the old reading.

| Experiment | Verifier |
|---|---|
| off W1 `&&& self.sum == total(self.vals@)` | ✗ overflow `self.sum = self.sum - x as u64;` · ✘ `0 <= (mut_ref_current(self)).sum - clip(u64, x)` |
| off W1 `proof { r3_total_update(self.vals@, i as int, 0); }` | ✗ overflow `self.sum = self.sum - x as u64;` · ✗ postcondition `final(self).wf()` · ✘ `0 <= (mut_ref_current(self)).sum - clip(u64, x)` |

The exercise is W1 with two counters, two sums in one lemma, and an enum slot in place of a
reading. `new_order` adds rather than clears: the M245 `i128` test, with the counter for the sum,
decides first, and only an accepted order is written.

## Part 4 · `on_fill`

Statement: slot `i` is `Live` or `PendingCancel` and `0 < qty <= leaves` (`fill_ok`). The fill
cannot be refused: slot `i` becomes `after_fill(slot, qty)`, and `qty` enters `position` (`+qty`
for a buy, `-qty` for a sell). The limits never change.

### Reading an enum with fields

**R5 · `if let Job::Running { mem } = j { … }`** (or a `match` arm with that pattern) changes the
**context**: inside, `j` is `Running` and `mem` is its field, `j->Running_mem`. After it, `j` is not
`Running` only when the body leaves the function, as the guide's `{ return mem; }` does; after a body
that falls through (the exercise's `cancel_request` and `cancel_ack`), nothing is known about `j`'s
variant. In spec code, `j is Running` tests the variant and `j->Running_mem` reads a field: the
exercise's `cancel_request` writes `old(self).slots[i as int]->Live_side`. A `Slot` read from the
`Vec` with `self.slots[i]` is a copy (the frozen `#[derive(Clone, Copy)]`). Placeholders:
`enum Job { Idle, Running { mem: u32 } }` and `mem_of(j)`.

| Experiment | Verifier |
|---|---|
| probe `assert(j is Running ==> mem_of(j) == j->Running_mem);` | ✓ known |
| off R5 `if let Job::Running { mem } = j { return mem; }` | ✗ postcondition `m == mem_of(j)` |
| probe `assert(j is Idle);` | ✓ known |

In `on_fill`, one `match` binds `side` and `leaves` in both live arms; a `Free` arm cannot happen
(`fill_ok` is false there), so a bare `return` verifies. The milestone `fill_moves_leaves` is one
`sum_update` call at `after_fill(s[i], q)`. With it, W1's order of steps works here too, and the
worst case `position + buy_leaves` does not move, so `safe()` needs no step.

## Part 5 · `cancel_request`

Statement: slot `i` is `Live`; it becomes `PendingCancel` with the same side and leaves.

R5 to read the slot, then R4 with the pending slot. `buy_of` and `sell_of` give the same value for
both states, so the lemma says the sums do not move: **touch no counter**. A pending order can
still fill. Releasing its leaves here is the classic race bug, and `wf` then fails.

## Part 6 · `cancel_ack`

Statement: slot `i` is `PendingCancel`; it becomes `Free`.

R5, then R4 with `Slot::Free`, then lower that side's counter by `leaves`: W1's `clear`.

## Traps

- **A pending cancel still carries risk.** Until the ack, the order can fill. The frozen sums count
  `PendingCancel`, so a counter lowered at `cancel_request` no longer equals its sum.
- **Call the update lemma before `self.slots.set`** (R4). After the write, `self.slots@[i]` is the
  new slot, and the lemma's `ensures` are about the wrong pair of sequences.
- **`wf` is all a handler knows** (R1). Forgetting the slot count gives a precondition error at every
  `self.slots[i]`; forgetting the limit bounds gives overflow errors on the counters' `+ qty` and
  on `position ± qty as i64`, and on_fill's `final(self).wf()` fails; forgetting `safe()` fails
  every handler's `final(self).safe()`.
- **Exec `-` can underflow.** `open_buys - qty` is safe only once the lemma says the new sum,
  a `nat`, is `open_buys - qty`.
- **A boundary is part of the spec.** Reaching a limit exactly is allowed. Rejecting at the limit
  fails the `ok <==>` clause.
- **"Always reject" fails.** `ok <==> …` pins `ok` both ways, so returning `false` (the stub) fails
  whenever the slot is free and there is room.
- **An unassigned field keeps its old value.** On a rejected order nothing is written, and the
  `!ok` clause holds by itself; a counter you forget to raise breaks `wf`.
- **Fuel holds only on the paths that ran it** (R2). A `reveal_with_fuel` in one arm of an `if` is
  missing on the path through the other arm, and a goal after the `if` fails there: put it at the
  top level of the body.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact every method of a struct needs | put it in `wf`, which each method `requires` and `ensures` | R1 |
| a sum over a fixed-length Vec or seq literal | `proof { reveal_with_fuel(total, n + 1); }` on every path to the goal (the top level) | R2 |
| how a sum changes when one entry is written | `proof fn` with `decreases s.len()`, the recursive call on `s.drop_last()` and two `=~=` asserts | R3 |
| use that lemma in an exec fn | `proof { lemma(v@, i as int, x); }` before `v.set(i, x)` | R4 |
| read an enum's fields in exec code | `if let Job::Running { mem } = j { … }` or a `match` arm | R5 |
| test or read an enum in spec code | `j is Running`, `j->Running_mem` | R5 |
| a cached counter that stays equal to a spec sum | `wf` conjunct `self.sum == total(self.vals@)`; lemma before the write, then the counter by the change | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
