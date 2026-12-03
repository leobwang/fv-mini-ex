# H022 · Ring buffer queue: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R1's step
sits in `Meter`'s `wf` among the guide's objects). Toggle its step, save, and watch the same errors
appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, structs and `impl` blocks,
`u32`/`u64`/`usize`, `Vec` and its view `v@`, `spec fn`, `Seq` and its operations (`push`,
`drop_first`, `update`, `s[i]`). **New here:** a struct invariant you write yourself, `&mut self`
contracts with `old(self)`/`final(self)`, `impl View` with `Seq::new`, `vec![x; n]`, overflow-safe
index arithmetic, `Vec::set` on a field.

A **ring buffer** stores a queue in a fixed array `buf` used circularly: the front element sits in
slot `head`, the next ones follow, and after the last slot of `buf` the queue continues at slot 0.
`len` is the number of queued elements, and the capacity `capacity()` is `buf.len()`. `phys(i)`
(frozen) is the slot of the element at logical position `i`, front = 0, without `%`. The view
`self@` is the queue itself, `Seq::new(len, |i| buf[phys(i)])`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H022` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | the missing write or field update; for `final(self).well_formed()`, the clause of `well_formed` marked `✘` |
| postcondition not satisfied with ✘ `… .view() =~= … .view().push(…)` | the view after the method is not the expected Seq: some element or the length differs | check which slot was written and that `len`/`head` moved (R6, W1, W2) |
| precondition not satisfied (on `v[k]`, `v.set(k, x)` or a method call) | the caller does not know the callee's `requires` (for `v[k]`: `k < v.len()`) | a `well_formed` clause that supplies it (R1), or an `ensures` of the previous call (R2) |
| possible arithmetic underflow/overflow | an exec `+ -` on `usize` may leave its range, even inside a comparison | compare with a difference instead of computing a sum (R5); a `well_formed` clause for the subtraction |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`. In a
`&mut self` method, `mut_ref_current(old(self))` is `old(self)` and `mut_ref_future(old(self))` is
`final(self)`; `tmp%` is a value Verus made up for an argument. Two `✘` lines that differ only in
`4294967296` / `18446744073709551616` are the two possible sizes of `usize` (32 and 64 bits).

---

## Part 1 · `well_formed`

Statement: you write the body of the struct invariant `well_formed`. Every method requires it and
ensures it again, so it must say what the methods' index computations rely on, and every method
must keep it.

### The struct invariant

**R1 · a struct invariant `wf`** (a `spec fn` of `&&&` conjuncts) changes the **context**: a method
that `requires self.wf()` knows every conjunct. `&&& A &&& B` is `A && B` written one conjunct per
line (a leading `&&&` before the first conjunct is allowed). Each conjunct is there because some method needs
it: `r1_latest` reads `readings[last]`, which needs `last < readings.len()`. Placeholders:
`struct Meter { readings: Vec<u32>, last: usize }`; its `wf` has a second conjunct,
`readings.len() <= 1000`, only so that it keeps a body when R1's step is off.

| Experiment | Verifier |
|---|---|
| off R1 `&&& self.last < self.readings.len()` | ✗ precondition `self.readings[self.last]` |
| probe `assert(self.readings.len() > 0);` | ✓ known |

The probe shows a conjunct you need not write: `last < readings.len()` already implies it. The same
holds for `buf.len() > 0` in the exercise, next to the head clause.

### Giving the invariant back

**R2 · `&mut self` with `old(self)` and `final(self)`** changes the **goal list**: `old(self)` is
`self` at entry, `final(self)` is `self` at exit, and each `ensures` about `final(self)` is a goal at
the return. A caller knows **nothing** about the new value beyond those `ensures`.
`final(self).wf()` is what lets the next call's `requires old(self).wf()` hold. A field the method
keeps (here `cap`, in the exercise the capacity) must be said too, or the caller cannot rule out
that it changed. Placeholders: `struct Tally { hits: u64, left: u64, cap: u64 }` with
`wf: hits + left == cap`; `r2_bump_twice` calls `r2_bump` twice.

| Experiment | Verifier |
|---|---|
| off R2 `final(self).wf(),` | ✗ precondition `old(self).wf(),` · ✘ `(mut_ref_current(tmp%)).wf()` |
| off R2 `final(self).cap == old(self).cap,` | ✗ precondition `old(self).left > 0,` · ✘ `(mut_ref_current(tmp%)).left > 0` |
| probe `assert(t.left > 0);` | ✓ known |

Both failures are at the **second** call: the first call's missing `ensures` leaves its caller
unable to prove the second call's `requires`.

## Part 2 · `new`

Statement: return an empty queue of capacity `cap`, with `well_formed` true.

### The view

**R3 · `impl View` with `Seq::new(n, |i: int| f(i))`** changes the **context**: wherever `self@`
appears, the verifier knows `self@.len() == n` and `self@[i] == f(i)` for `0 <= i < n`. (`closed`
hides the body outside this module only.) So a `requires` about `self@` is a fact about the fields,
and `Seq::new(0, …)` is the empty Seq. Placeholders: `struct Backwards { v: Vec<u32> }` whose view
is `v` read from the end, `Seq::new(v.len(), |i| v[v.len() - 1 - i])`.

| Experiment | Verifier |
|---|---|
| off R3 `i < self@.len(),` | ✗ overflow `self.v[self.v.len() - 1 - i]` · ✘ `0 <= clip(usize, tmp% - 1) - i` |
| probe `assert(self@[i as int] == self.v[self.v.len() - 1 - i]);` | ✓ known |

Without the `requires`, nothing bounds `i` by `v.len()`, so the subtraction may go below 0.

### A buffer of n slots

**R4 · `vec![x; n]`** changes the **context**: the new `Vec` has length `n` and every entry is `x`.
Placeholders: `n: usize`.

| Experiment | Verifier |
|---|---|
| off R4 `n > 2,` | ✗ precondition `v[2]` · ✗ postcondition `r == 0` |
| probe `assert(v@ == Seq::new(n as nat, \|i: int\| 0u32));` | ✓ known |

## Part 3 · `len`

Statement: return the number of queued elements. No new entry: by R3 the view has exactly `len`
elements.

## Part 4 · `get`

Statement: return the element at logical position `i`. The milestone `phys_index` computes its slot
in exec code.

### Index arithmetic that cannot overflow

**R5 · comparing with a difference** changes the **goal**: exec `a + b` on `usize` adds an overflow
goal, even inside a comparison `a + b <= m`. When `a <= m` is known, `b <= m - a` means the same
and cannot overflow. The subtraction adds an underflow goal of its own, which `a <= m` discharges.
In spec code (`ensures`, `phys`) the same `a + b` is an `int` and never overflows. Placeholders:
`used extra cap: usize` with `used <= cap`.

| Experiment | Verifier |
|---|---|
| off R5 `used <= cap,` | ✗ overflow `extra <= cap - used` · ✘ `0 <= cap - used` |
| probe `let bad = used + extra <= cap;` | ✗ overflow `let bad = used + extra <= cap;` · ✘ `used + extra < 18446744073709551616` |

In the exercise the sum is `head + i`; `well_formed` gives `head < buf.len()`, so `buf.len() - head`
is the safe difference.

## Part 5 · `push_back`

Statement: append `x` at the back of a queue that is not full; `well_formed` and the capacity stay.

### Writing through `&mut self`

**R6 · `self.v.set(k, x)`** through `&mut self` changes the **context**: afterwards `self.v@` is the
old `self.v@` with entry `k` replaced, so the view changes at exactly the positions that read slot
`k`. An `ensures` such as `final(self)@ == old(self)@.update(i, x)` between two Seqs is then proved
element by element by the verifier on its own: `==` on a Seq in an `ensures` is compared
extensionally (the tree writes it `=~=`). Placeholders: `Backwards` from R3, `i: usize`, `x: u32`.

| Experiment | Verifier |
|---|---|
| off R6 `self.v.set(k, x);` | ✗ postcondition `final(self)@ == old(self)@.update(i as int, x)` |
| probe `assert(self@[i as int] == x);` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3 + R6:** a bounded stack, `struct Stack { buf: Vec<u32>, n: usize }`, whose view is
the first `n` slots of `buf`. `push` writes slot `n` and grows `n`; it keeps `wf` and the length of
`buf`, and the view gains `y` at the end.

| Experiment | Verifier |
|---|---|
| off W1 `self.buf.set(self.n, y);` | ✗ postcondition `final(self)@ == old(self)@.push(y)` · ✘ `(mut_ref_future(old(self))).view() =~= (mut_ref_current(old(self))).view().push(old(y))` |
| off W1 `self.n = self.n + 1;` | ✗ postcondition `final(self)@ == old(self)@.push(y)` · ✘ `(mut_ref_future(old(self))).view() =~= (mut_ref_current(old(self))).view().push(old(y))` |

The exercise's `push_back` is the same pair, with the slot `phys_index(len)` instead of `n`, since
the back of a ring buffer may have wrapped to the start of `buf`.

## Part 6 · `pop_front`

Statement: remove and return the front element of a non-empty queue; `well_formed` and the capacity
stay.

### Worked combination

**W2 · R1 + R2 + R3:** the unread tail of a Vec, `struct Tail { v: Vec<u32>, start: usize }`, whose
view starts at slot `start` (`wf: start <= v.len()`). `skip` reads `v[start]`, the view's first
element, and then moves `start` on, so the view loses its first element. Read before you move:
after the move, `v[start]` is the next element.

| Experiment | Verifier |
|---|---|
| off W2 `old(self).wf(),` | ✗ precondition `let r = self.v[self.start];` · ✗ overflow `self.start = self.start + 1;` · ✗ postcondition `final(self).wf()` · ✘ `(mut_ref_current(self)).start + 1 < 18446744073709551616` |
| off W2 `self.start = self.start + 1;` | ✗ postcondition `old(self)@.drop_first() == final(self)@` · ✘ `(mut_ref_current(old(self))).view().drop_first() =~= (mut_ref_future(old(self))).view()` |

The exercise's `pop_front` moves `head` with the milestone `next_index`, which wraps to slot 0 after
the last slot (so `head` stays a valid slot), and shrinks `len` too.

## Traps

- **`head + len` (or `head + i`) can exceed `usize::MAX`** in exec code, as far as the verifier
  knows. Never compute it: compare `i` with `buf.len() - head` instead (R5).
- **Callers know only the `ensures`** (R2). If a method forgets `final(self).well_formed()` or the
  capacity, the next call cannot prove its `requires`. The spec already lists both; your bodies must
  make them true.
- **`well_formed` must be strong enough for every method at once.** A clause missing for one method
  shows up as a precondition or overflow error inside that method, not at `well_formed`.
- **Read the front before moving `head`** (W2). Moving first makes `r` the second element:
  "postcondition not satisfied" on `r == old(self)@[0]`.
- **`head + 1` is not the next slot** at the end of `buf`; without the wrap to 0, `final(self).well_formed()`
  fails on the head clause. Use `next_index`.
- **`Vec::new()` has length 0**, so `new` needs `vec![0u64; cap]` (R4): the capacity is `buf.len()`.
- **No proof is needed for the view equalities.** `==` on `Seq` in an `ensures` is compared element
  by element automatically (R6); if one fails, a body is wrong, not a proof step missing.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a struct invariant | `spec fn well_formed(&self) -> bool { &&& … &&& … }` | R1 |
| a method that changes `self` and keeps the invariant | `requires old(self).well_formed() ensures final(self).well_formed(), …` | R2 |
| say a field is unchanged | `ensures final(self).f == old(self).f` | R2 |
| the abstract value of a struct | `impl View for S { type V = Seq<T>; closed spec fn view(&self) -> Seq<T> { Seq::new(n, \|i: int\| …) } }` | R3 |
| a Vec of n zeros | `vec![0u64; n]` (then `v.len() == n`) | R4 |
| test `a + b < m` without overflow, given `a < m` | `b < m - a` | R5 |
| write slot k of a field | `self.buf.set(k, x);` | R6 |
| the view after a write | nothing: `final(self)@ == old(self)@.push(x)` is checked element by element | R6 |
| build a struct | `RingBuffer { buf: b, head: 0, len: 0 }` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
