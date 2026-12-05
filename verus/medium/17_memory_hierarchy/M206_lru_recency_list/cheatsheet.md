# M206 · LRU recency list in a Vec: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants,
`u32`/`u64`/`usize`, `Vec` and its view `v@`, `Option` and `match`, structs, `&mut` parameters
with `old(v)`/`final(v)` in `ensures`, `spec fn`, `proof fn`. **New here:** a search loop whose
invariant gives "not found" (`!s.contains(x)`), `Vec::set` inside a loop, `old(v)` inside a loop
invariant, the mixed invariant of an in-place shift, a loop that counts down, lending one field of
`&mut self` to a helper, and `Seq::no_duplicates` after a change.

Symbols. LRU (least recently used) replacement evicts the key that was used longest ago; the
recency list orders the keys from the most recently used (MRU, index 0) to the LRU one (the last
index). On `Seq`: `seq![k] + s` is `k` followed by `s`; `s.remove(i)` is `s` without its entry `i`
(the later entries move down one place); `s.drop_last()` is `s` without its last entry, and
`s.last()` that entry; `s.contains(x)` means some index holds `x`; `s.no_duplicates()` means no
value appears twice. `cap` is the number of ways of the set (the most keys it holds).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M206` checks that.
To try a step of the exercise, copy `problem.rs`, edit the copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause, or "at the end of the function body") | what the verifier knows at that return does not give the clause | the invariant that carries the missing range (R1, R3, R4), or the helper's `ensures` (R6) |
| invariant not satisfied at end of loop body | one pass of the body does not keep that invariant | often another invariant is missing: the untouched range that makes a read return the old value (R4) |
| precondition not satisfied, pointing into `std_specs/vec.rs` | a `v[i]` read or `v.set(i, x)` whose index is not known to be below `v.len()` | the length invariant (R2) or a bound on the index (R5) |
| possible arithmetic underflow/overflow on `v.len() - 1` | the Vec is not known to be non-empty there | a branch fact (`len == cap >= 1`), or push first |
| banned for this problem: insert (from `./check`) | a BANNED Vec method outside the spec | do the shift with `Vec::set` in a loop |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)` and a
parameter `t` as `old(t)`. For a `&mut v` parameter, `mut_ref_current(old(v))` is `old(v)` (the
start) and `mut_ref_future(old(v))` is `final(v)` (the end).

---

## Part 1 · `find`

Statement: return `Some(i)` with `keys[i] == k` when `k` is in the list, and `None` only when
`k` is in no entry (`!view().contains(k)`).

### Search loop

**R1 · the invariant "not found so far"**, `forall|j: int| 0 <= j < i ==> t[j] != x`, changes
the **goal list**. Each `return Some(i)` inside the loop proves only the `Some` arm of a
`match r { … }` ensures, from the test it just made. After the loop the exit condition gives
`i >= t.len()`, so the invariant covers every index, which is `!t@.contains(x)`: `contains` is
"some index holds `x`", and the verifier checks its negation against the `forall` by itself.
Placeholders: `t: &Vec<u32>`, searching for `0` (a free slot).

| Experiment | Verifier |
|---|---|
| off R1 `forall\|j: int\| 0 <= j < i ==> t[j] != 0,` | ✗ postcondition `None => !t@.contains(0u32),` · ✘ `!(old(t).view().index(i) == 0)` |
| probe `return Some(i + 1);` | ✗ postcondition `Some(i) => i < t.len() && t[i as int] == 0,` · ✘ `i < spec_vec_len(old(t))` |
| probe `assert(!t@.contains(0u32));` | ✓ known |

The probe `return Some(i + 1)` is checked against the `Some` arm at that return only: neither
`i + 1 < t.len()` nor `t[i + 1] == 0` is known there.

## Part 2 · `move_to_front`

Statement: with `p < v.len()`, `v` becomes `seq![k] + old(v).remove(p)`: the entry at `p` is
dropped, the entries `0 .. p - 1` move up one place, `k` goes into index 0, and the entries after
`p` stay where they are. `Vec::insert` (and `append`, `split_off`, `extend_from_slice`) are BANNED,
so the shift is a loop of `Vec::set` calls.

### Writing inside a loop

**R2 · `v.set(i, x)` inside a loop** changes the **context**: `v` is modified by the loop, so
inside and after it only the invariant describes `v`, even its length. `set` keeps the length, but
the loop forgets that unless the invariant says `v.len() == old(v).len()`. Placeholders:
`v: &mut Vec<u32>`, zeroing the first `n` entries.

| Experiment | Verifier |
|---|---|
| off R2 `v.len() == old(v).len(),` | ✗ precondition `v.set(i, 0);` · ✗ invariant maintained `forall\|t: int\| 0 <= t < i ==> v[t] == 0,` · ✗ postcondition `final(v).len() == old(v).len(),` |

**R3 · `old(v)` in a loop invariant** is `v` at the start of the **function**, not of the loop. It
changes the **context**: `forall|t: int| range ==> v[t] == old(v)[t]` carries the entries the loop
has not written yet (or never writes) through the loop. Without it those entries are forgotten
too. Placeholders: as R2, keeping the entries from `n` on.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|t: int\| i <= t < v.len() ==> v[t] == old(v)[t],` | ✗ postcondition `forall\|t: int\| n <= t < old(v).len() ==> final(v)[t] == old(v)[t],` · ✘ `(mut_ref_future(old(v))).view().index(t) == (mut_ref_current(old(v))).view().index(t)` |

### The shift

**R4 · the mixed invariant of a shift** changes the **goal list**: the range already moved holds
`old(v)`'s entry one place away (`v[t] == old(v)[t + 1]` for a shift down), and the rest is
untouched (R3). Both are needed. The untouched range is what makes the next read return the
**old** value, so without it the moved range is not kept. At the end, an `==` between two `Seq`s
written in an `assert` or `ensures` is checked entry by entry from these ranges: no extra step.
Placeholders: `v: &mut Vec<u32>` with at least one entry, every entry moved down one place.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|t: int\| 0 <= t < i ==> v[t] == old(v)[t + 1],` | ✗ postcondition `forall\|t: int\| 0 <= t < old(v).len() - 1 ==> final(v)[t] == old(v)[t + 1],` |
| off R4 `forall\|t: int\| i <= t < v.len() ==> v[t] == old(v)[t],` | ✗ invariant maintained `0 <= t < i ==> v[t] == old(v)[t + 1]` |
| probe `assert(v@ == old(v)@.drop_first().push(old(v)@.last()));` | ✓ known |

**R5 · a loop that counts down**, `while j > 0 … decreases j`, changes the **goal list**: its reads
are at `j - 1`. The guard `j > 0` makes `j - 1` safe as a `usize`, and the invariant `j <= t.len()`
keeps `j - 1` inside the Vec. In the exercise the shift goes up, so it must run from the top down:
each value is read before the step below overwrites it. Placeholders: `t: &Vec<u32>`, searching for
a free slot from the end.

| Experiment | Verifier |
|---|---|
| off R5 `j <= t.len(),` | ✗ precondition `if t[j - 1] == 0 {` · ✗ postcondition `return Some(j - 1);` |
| probe `let y = t[j];` | ✗ precondition `let y = t[j];` |

At `j == t.len()` the read `t[j]` is one past the end: the index must be `j - 1`.

### Worked combination

**W1 · R2 + R3 + R4:** move the entry at `p` to the **back**, writing `x` there: the entries after
`p` move down one place, from the bottom up, then `x` goes into the last slot. The invariant at loop
index `i` has the length and three ranges: `[0, p)` untouched, `[p, i)` moved down
(`old(v)[t + 1]`), `[i, len)` untouched. The exercise is the mirror image: entries move up, from the
top down, and the new key goes into slot 0.

| Experiment | Verifier |
|---|---|
| off W1 `v.len() == old(v).len(),` | ✗ postcondition `final(v)@ == old(v)@.remove(p as int).push(x),` |
| off W1 `forall\|t: int\| 0 <= t < p ==> v[t] == old(v)[t],` | ✗ postcondition `final(v)@ == old(v)@.remove(p as int).push(x),` |
| off W1 `forall\|t: int\| p <= t < i ==> v[t] == old(v)[t + 1],` | ✗ postcondition `final(v)@ == old(v)@.remove(p as int).push(x),` |
| off W1 `forall\|t: int\| i <= t < v.len() ==> v[t] == old(v)[t],` | ✗ invariant maintained `p <= t < i ==> v[t] == old(v)[t + 1]` |

## Part 3 · `access`

Statement: from a well-formed list (distinct keys, at most `cap` of them, `cap >= 1`), `access(k)`
keeps it well formed, keeps `cap`, and makes the view `seq![k] + s.remove(i)` on a hit at `i`,
`seq![k] + s` on a miss with space, and `seq![k] + s.drop_last()` on a miss when full, where it
returns `Some(s.last())`, the evicted key. One helper does all three: `move_to_front` at `p` drops
the entry at `p`. On a hit that is the old copy of `k`. On a full miss it is the LRU key at the last
index. On a miss with space, `push` first adds a spare slot at the end, which the move then drops.

### Calls that lend a field

**R6 · a call `f(&mut self.tasks, …)` from a `&mut self` method** changes the **context**:
afterwards the caller knows about `self.tasks` only what `f`'s `ensures` say about `final(v)`, and
the other fields are unchanged without any step. A value read before the call keeps the value it
had; a read after the call sees the new contents. The same holds for `find`'s result: in the
`Some(i)` arm its `ensures` give `i < len` and `keys[i] == k`, and in the `None` arm
`!contains(k)`. Placeholders: a run queue `RunQueue { tasks: Vec<u32>, limit: usize }`, replacing
the task at `i`.

| Experiment | Verifier |
|---|---|
| off R6 `final(v)@ == old(v)@.update(i as int, x),` | ✗ postcondition `final(self).tasks@ == old(self).tasks@.update(i as int, x),` |
| probe `assert(self.limit == old(self).limit);` | ✓ known |
| probe `return self.tasks[i];` | ✗ postcondition `was == old(self).tasks[i as int],` · ✘ `was == (mut_ref_current(old(self))).tasks.view().index(old(i))` |

The second probe reads after the overwrite, so it returns the new task, not the old one. In the
exercise, the evicted key must be read before `move_to_front` drops it.

### Distinct keys

**R7 · `s.no_duplicates()`** changes the **goal**: for a sequence built from a distinct one (`push`,
`remove`, `seq![x] + …`) the verifier proves it by itself, entry by entry, as long as it knows the new
element is not already there (or, after a move, that it came from the sequence). In the exercise
that fact is `find`'s `None` arm, and `well_formed` needs no extra step. Placeholders:
`s: Seq<u32>`, `x: u32`.

| Experiment | Verifier |
|---|---|
| off R7 `!s.contains(x),` | ✗ postcondition `s.push(x).no_duplicates(),` |

### Worked combination

**W2 · R6 + R7 + W1:** the task at `p` used up its time slice and goes to the back of the run queue:
read it, then one call that lends `self.tasks`. `ok()` afterwards (no duplicates, at most `limit`
tasks) needs `ok()` before; the verifier then gets `no_duplicates` of the new queue by itself.

| Experiment | Verifier |
|---|---|
| off W2 `old(self).ok(),` | ✗ postcondition `final(self).ok(),` |
| probe `assert(self.tasks@.no_duplicates());` | ✓ known |

## Traps

- **Shortcuts are BANNED.** `insert`, `append`, `split_off` and `extend_from_slice` would do the
  shift in one call. `./check` reports them; the shift is a `Vec::set` loop.
- **Shift up from the top down.** Copying `v[j - 1]` into `v[j]` with `j` going up would copy the same
  value all the way. Start at `j = p` and count down (R5).
- **`old(v)` is the function's start**, not the loop's (R3), which is exactly what the ranges compare
  against.
- **Two "untouched" ranges.** Below the loop index (not yet reached) and above `p` (never reached):
  both are needed, and the lower one is also what keeps the "already moved" range true (R4).
- **The length is forgotten in a loop that calls `set`** (R2). Restate `v.len() == old(v).len()`.
- **Read the evicted key before the move** (R6). After `move_to_front` the last slot holds a
  different key.
- **`self.keys.len() - 1` needs a non-empty list.** On a full miss `len == cap >= 1` (from
  `well_formed`); on a miss with space, push first.
- **`no_duplicates` needs no proof here** (R7): the verifier proves it from `find`'s `None` fact
  and `move_to_front`'s `ensures`, with no `assert forall` over pairs of indices.
- **Spec indices are `int`.** In an invariant `v[t]` takes `t: int`; in exec code `v[j - 1]` is a
  `usize` subtraction, safe under the guard `j > 0`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a search whose `None` means absent | `invariant forall\|j: int\| 0 <= j < i ==> v[j] != x`, `return Some(i)` on a match | R1 |
| the length of a Vec changed by `set` in a loop | `invariant v.len() == old(v).len()` | R2 |
| entries the loop has not written | `invariant forall\|t: int\| range ==> v[t] == old(v)[t]` | R3 |
| entries already shifted one place | `invariant forall\|t: int\| range ==> v[t] == old(v)[t ± 1]` | R4 |
| a loop that counts down | `while j > 0 invariant j <= v.len(), … decreases j { … v[j - 1] … j = j - 1; }` | R5 |
| change one field of `self` through a helper | `f(&mut self.keys, …);` (other fields are framed) | R6 |
| a value from before a mutation | `let old_val = self.keys[n];` before the call | R6 |
| `no_duplicates` after adding `x` | know `!s.contains(x)` (from a search); nothing else | R7 |
| move an entry to one end, in place | three ranges plus the length, as W1 | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
