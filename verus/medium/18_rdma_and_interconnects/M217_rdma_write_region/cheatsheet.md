# M217 · One-sided WRITE stays in its region: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation (restate a `requires` in the invariant), `u32`/`u64`, `Vec` and its view `v@`, `&mut`
parameters with `old`/`final`, `spec fn`. **Seen before, repeated here** so the sheet stands
alone: `Vec::set` and the length and frame invariants of a loop that changes a `&mut Vec` (M035,
M039, M047), and an overflow-safe range test. **New here:** an enum result specified with `is`
and `<==>`, the narrowing cast `as usize`, a copy at an offset with a two-sided frame, and a
postcondition that is an equation between sequences.

**The model.** InfiniBand (IB) Architecture Vol 1, RC (reliable connected) transport only. An
RDMA WRITE is *one-sided*: the requester's NIC puts bytes straight into the responder's memory,
and no responder software runs. The responder's NIC is all that protects that memory. Before it
places a byte it checks the packet against a **memory region (MR)**: a byte range
`[base, base + len)` that the responder registered, its remote key **R_Key** (the packet's `rkey`
must equal it), and its access flags, of which only `IBV_ACCESS_REMOTE_WRITE` matters here. Any
violation is answered with a *Remote Access Error* NAK (negative acknowledgement), and no data is
placed. The one exception is a zero-length WRITE: IBA C9-88 says the responder does not check its
R_Key or address at all, so it never NAKs. The model leaves zero-length writes out
(`requires payload.len() > 0`). `[a, b)` means the bytes `a` to `b - 1`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M217` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave its type's range (`addr + n` past `u64::MAX`, `a + i` past `usize::MAX`, `x - y` below 0) | test in an order that makes each operation safe (R1), or restate a bound in the invariant (R7) |
| precondition not satisfied (pointing into `std_specs/vec.rs` for `v[i]`, into `pervasive.rs` for `v.set(i, x)`) | the index is not known to be `< v.len()` | a guard before the access (R3), the length invariant (R5), or a restated bound (R7) |
| postcondition not satisfied, `failed this postcondition` under the `<==>` clause | some return gives the wrong variant for some input: the tree marks `✘` on the direction or the condition that fails | return the error variant exactly when the condition fails (R2) |
| postcondition not satisfied under an equation between sequences, tree `… =~= …` | some entry of the two sides is not known to agree | the invariant that covers that entry: the frame (R6) or the copied part (R7) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast (`x as usize` from `u64`) whose value is not known to fit, printed beside a real error | make the fit known before the cast (R3) |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, and
`old(v)`/`final(v)` of a `&mut v` as `mut_ref_current(old(v))`/`mut_ref_future(old(v))`. A by-value
parameter `x` appears as `old(x)`.

---

## Part 1 · `rdma_write`

Statement: given the responder's memory `mem`, one MR `mr` with `mr.base + mr.len <= mem.len()`,
and an RDMA WRITE packet (`rkey`, start address `addr`, a nonempty `payload`), return `Ok`
exactly when `rkey == mr.rkey`, `mr.remote_write`, and `[addr, addr + payload.len())` lies in
`[mr.base, mr.base + mr.len)`. On `Ok`, `mem` is the old `mem` with those bytes replaced by
`payload`. On `RemoteAccessError`, `mem` is unchanged. The `<==>` rules out "always NAK", and the
equation on `Ok` says that no byte outside `[addr, addr + payload.len())` changes.

### The check

**R1 · an overflow-safe range test** changes the **goal list**. Exec `off + k <= cap` adds the
goal "`off + k` fits in `u64`", which nothing guarantees for arbitrary inputs. Test `k > cap` first
and leave on it. After that `cap - k` cannot underflow, and `off <= cap - k` says the same as
`off + k <= cap` over the integers. In `||` and `&&` chains the same holds: each test is checked
knowing that the earlier ones did not decide the result, so `k > cap || off > cap - k` is safe.
Placeholders: `cap off k: u64`.

| Experiment | Verifier |
|---|---|
| probe `let bad: bool = off + k <= cap;` | ✗ overflow `let bad: bool = off + k <= cap;` · ✘ `off + k < 18446744073709551616` |
| off R1 `if k > cap { return false; }` | ✗ overflow `off <= cap - k` · ✘ `0 <= cap - k` |

**R2 · `ensures r is Accept <==> P` on an enum result** changes the **goal list**: every return
proves both directions. A return of `Accept` needs `P`, and a return of `Reject` needs `!P`. So
neither "always `Reject`" nor "always `Accept`" passes. An early `return Verdict::Reject;` under
`!P` does. `r is V` is true exactly when `r` is the variant `V`. Placeholders: the guide's
`enum Verdict { Accept, Reject }`, `x lim: u8`.

| Experiment | Verifier |
|---|---|
| probe `return Verdict::Reject;` | ✗ postcondition `v is Accept <==> x <= lim,` · ✘ `old(x) <= old(lim)` · ✘ `v is Accept` |
| off R2 `if x > lim { return Verdict::Reject; }` | ✗ postcondition `v is Accept <==> x <= lim,` · ✘ `old(x) <= old(lim)` |

The probe is "always NAK": it fails the direction `P ==> v is Accept`. The missing step is "always
accept": it fails `v is Accept ==> P`.

**R3 · `x as usize` from a `u64`** changes the **context** only when `x` is known to fit. The
checker compiles a library crate, where `usize` may have 32 bits, so this cast narrows: its value
equals `x` only where `x` is known to be below some `usize` (here `v.len()`). Before that, it is an
unknown `usize`, and an index made from it may be out of bounds. Placeholders: `v: &Vec<u8>`,
`x: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(x as usize == x);` | ✗ unknown |
| off R3 `if x >= v.len() as u64 { return 0; }` | ✗ precondition `v[i]` |

The other direction, `v.len() as u64`, widens and is always exact.

### Writing bytes

**R4 · `v.set(i, x)`** changes the **context**: afterwards `v@` is the previous `v@` with entry
`i` replaced by `x` (`v@.update(i, x)`): the same length, every other entry unchanged. It adds the
goal `i < v.len()`. Placeholders: `v: &mut Vec<u8>` with `old(v).len() == 3`.

| Experiment | Verifier |
|---|---|
| off R4 `v.set(1, 7);` | ✗ postcondition `final(v)@ == seq![old(v)[0], 7u8, old(v)[2]],` |
| probe `assert(v.len() == 3);` | ✓ known |
| probe `v.set(3, 0);` | ✗ precondition `v.set(3, 0);` |

### The copy loop

**R5 · `v.len() == old(v).len()` in the invariant** changes the **context** inside and after a
loop that changes a `&mut Vec`: without it the verifier knows nothing about `v` there, not even its
length, although `set` never changes it. `old(v)` is `v` at the start of the function, not of the
loop. Placeholders: `v: &mut Vec<u8>`.

| Experiment | Verifier |
|---|---|
| off R5 `v.len() == old(v).len(),` | ✗ precondition `v.set(i, 0);` · ✗ postcondition `final(v).len() == old(v).len(),` |

**R6 · a frame invariant** changes the **context**: it says that what the loop has not touched
keeps its old value, `forall|k: int| i <= k < v.len() ==> v[k] == old(v)[k]`. Each `set` changes
one entry and leaves the others (R4), so the untouched range shrinks by one entry per pass and the
invariant still holds. When the loop writes a middle range, the frame has two sides: below the
range, and from the next write on (W1). Placeholders: `v: &mut Vec<u8>`, `m: usize`.

| Experiment | Verifier |
|---|---|
| off R6 `forall\|k: int\| i <= k < v.len() ==> v[k] == old(v)[k],` | ✗ postcondition `forall\|k: int\| m <= k < old(v).len() ==> final(v)[k] == old(v)[k],` · ✘ `(mut_ref_future(old(v))).view().index(k) == (mut_ref_current(old(v))).view().index(k)` |

**R7 · a copy at an offset** keeps "every entry written so far is right" with a shifted index,
`forall|k: int| 0 <= k < i ==> v[off + k] == s[k]`, plus the bound `off + s.len() <= v.len()`.
The bound is a `requires`, which the loop does not see (loop isolation), so it is restated: it
makes `off + i` a valid index that cannot overflow. Placeholders: `v: &mut Vec<u8>`, `off: usize`,
`s: &Vec<u8>`.

| Experiment | Verifier |
|---|---|
| off R7 `off + s.len() <= v.len(),` | ✗ overflow `v.set(off + i, s[i]);` · ✗ precondition `v.set(off + i, s[i]);` · ✘ `off + i < 18446744073709551616` |
| off R7 `forall\|k: int\| 0 <= k < i ==> v[off + k] == s[k],` | ✗ postcondition `forall\|k: int\| 0 <= k < s.len() ==> final(v)[off + k] == s[k],` |
| probe `assert(v[off + i] == s[i as int]);` | ✓ known |

The two sizes of `usize` (32 and 64 bits) give two `✘` lines for the overflow; the row lists one.

### Worked combinations

**W1 · R5 + R6 + R7:** fill the entries `[lo, hi)` of `v` with the byte `b` and keep the rest.
The frame covers both sides of the written range: `k < lo`, and `k >= i`. The postcondition is an
equation between sequences built from `subrange`, `+` (concatenation) and `Seq::new`. Written
directly in the `ensures`, such an `==` is proved entry by entry by itself, so the pointwise
invariants are enough: no `=~=` step is needed. Each invariant covers one part of the equation.

| Experiment | Verifier |
|---|---|
| off W1 `v.len() == old(v).len(),` | ✗ postcondition `final(v)@ == old(v)@.subrange(0, lo as int)` |
| off W1 `forall\|k: int\| 0 <= k < lo \|\| i <= k < v.len() ==> v[k] == old(v)[k],` | ✗ postcondition `final(v)@ == old(v)@.subrange(0, lo as int)` |
| off W1 `forall\|k: int\| lo <= k < i ==> v[k] == b,` | ✗ postcondition `final(v)@ == old(v)@.subrange(0, lo as int)` |

**W2 · R1 + R2:** admit a request for the slots `[off, off + k)` of a table with `cap` slots
when its ticket `tag` matches `want`. `Accept` exactly when the ticket matches and the slots fit,
with the range test written without overflow.

| Experiment | Verifier |
|---|---|
| off W2 `if tag != want { return Verdict::Reject; }` | ✗ postcondition `v is Accept <==> (tag == want && off + k <= cap),` · ✘ `old(tag) == old(want)` |

The exercise does W2's check with three conditions instead of one ticket, then W1's loop with
`payload[i]` in place of `b` (R7's shifted index), starting at `a = addr as usize` (R3).

## Traps

- **`addr + payload.len()` can overflow `u64`** in exec code, although the same sum in the
  `ensures` is an `int` and cannot. Test `addr < mr.base` and `n > mr.len` first, then compare
  `addr - mr.base` with `mr.len - n` (R1).
- **Check everything before the first write.** IB places no data on a Remote Access Error, and the
  spec says `mem` is unchanged then. A write before a failing check breaks that clause.
- **The `<==>` has two directions.** "Always NAK" fails it as surely as "always accept" (R2).
- **`addr as usize` is exact only after the check.** Before it, `addr` may be larger than any
  `usize`, so the cast's value is unknown (R3).
- **A loop that changes `mem` forgets its length** (R5) and every byte it does not write (R6),
  unless the invariant says them. The frame has two sides: below `a`, and from `a + i` on.
- **The `requires` are not known inside the loop.** Restate the bound that makes `a + i` a valid
  index, `a + payload.len() <= mem.len()` (R7).
- **`subrange` and `mem[k]` take `int`.** In spec code a bare `addr` is a `u64`: write
  `addr as int`. `addr + payload.len()` is already an `int`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `off + k <= cap` without overflow | `if k > cap { … } … off <= cap - k` or `k > cap \|\| off > cap - k` | R1 |
| an enum result that is `Ok` exactly when `P` | `ensures r is Ok <==> P`; `if !P { return Bad; } … Ok` | R2 |
| a `u64` address as a `Vec` index | make `x < v.len()` known first, then `let i = x as usize;` | R3 |
| overwrite one byte | `v.set(i, x);` (needs `i < v.len()`; gives `v@ == old v@.update(i, x)`) | R4 |
| keep a `&mut Vec`'s length through a loop | `invariant v.len() == old(v).len()` | R5 |
| "the rest is unchanged" | `invariant forall\|k: int\| 0 <= k < lo \|\| i <= k < v.len() ==> v[k] == old(v)[k]` | R6, W1 |
| "copied so far" at an offset | `invariant off + s.len() <= v.len(), forall\|k: int\| 0 <= k < i ==> v[off + k] == s[k]` | R7 |
| `final(v)@ == a.subrange(..) + s + a.subrange(..)` | nothing extra: pointwise invariants prove it entry by entry | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
