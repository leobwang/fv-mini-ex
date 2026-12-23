# H140 · readv/writev iovec import and gather: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation, `u32`/`u64`, `Vec`, its view `v@` and `push`, `spec fn`, `proof fn`, `Option`,
`Result`. From this topic: the user-memory model and the overflow-safe range check (M250), the
`Errno` enum (E143). From M037: unfolding a last-element spec fn with `=~=`. **New here:** a
running sum of untrusted lengths against a cap, error precedence through a flag, induction proof
fns (down on `s.len()` and up on a prefix length), concatenated sequences and `Seq::new`, lemma
calls inside loops, and nested loops.

**The model** (frozen in the spec; the first five rows are the topic's user memory):

| Name | Meaning |
|---|---|
| `TASK_SIZE` | `0x7fff_ffff_f000`, the top of user space on x86-64 (`TASK_SIZE_MAX` = 2^47 − 4096) |
| `USER_LEN` | 65536: the model's user memory covers addresses `[0, USER_LEN)` |
| `um.byte(a)` | `Some(b)` when address `a` holds the mapped byte `b`; `None` when reading it faults (`a` outside `[0, USER_LEN)`, past the end of `um.bytes` or `um.mapped`, or unmapped) |
| `get_user_u8(um, a)` | the exec read of one byte: returns exactly `um.byte(a)`, with no side effect on a fault |
| `access_ok(addr, len)` | `addr + len <= TASK_SIZE` over `int`: the range `[addr, addr + len)` lies in user space |
| `iov: &Vec<(u64, u64)>` | the iovec: segment `i` is `(base, len)`, `len` bytes starting at address `base`; every pair is arbitrary |
| `UIO_MAXIOV` | 1024, the most segments one call may pass |
| `MAX_RW_COUNT` | `0x7fff_f000`, the most bytes one call may move (`INT_MAX` rounded down to a 4096-byte page) |
| `total(iov)` | the sum of the segment lengths, as an `int` (it cannot overflow) |
| `seg_addrs((base, len))` | the `len` addresses `base, base + 1, …, base + len − 1`, as `Seq<int>` |
| `flat_addrs(iov)` | every segment's `seg_addrs`, in order: `flat_addrs(iov)[k]` is the address of the k-th byte to copy |
| `iov_error(iov)` | the import's verdict: `Some(EINVAL)` for more than `UIO_MAXIOV` segments or `total > MAX_RW_COUNT`, else `Some(EFAULT)` when some segment fails `access_ok`, else `None` |

Addresses in `[USER_LEN, TASK_SIZE)` pass `access_ok` but always fault, so a copy can pass the
import and still stop early, even at its first byte. Single CPU: nothing changes `um` during the
call.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H140` checks that.
To try a step of the exercise, edit a copy of `problem.rs` and run `tools/check-file <copy>`
(it prints every error in full; plain `./check` prints the last 25 lines and only the message and
location of each earlier error).

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (tree `x + y < 18446744073709551616 ✘`, or `0 <= c - y ✘` for a `-`) | an exec `+` may pass `u64::MAX`, or an exec `-` may go below 0 | compare without adding (R5), or a bound in the invariant |
| postcondition not satisfied (`failed this postcondition`, with `at this exit` at a `return`) | at that exit the context does not imply that clause; each exit is its own error | the invariant or lemma call that carries the fact there |
| invariant not satisfied before loop | the invariant is false at the start; for an inner loop, "the start" is each pass of the outer body | the check or lemma call before the loop |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant for the next counter | a lemma call in the body (R7), or a companion invariant |
| precondition not satisfied (at a lemma call) | the call's `requires` are goals at the call; the tree shows which one | restate in the invariant what the call needs (R8) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| `tmp%% <= tmp%%` in a tree | a chained comparison `0 <= j < n` with its parts renamed | read it as the clause on the source line |
| note: recommendation not met | an index in a spec expression may be out of bounds; printed only next to a real error | nothing by itself; fix the error |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, `a + b`
on sequences as `a.add(b)`, a named constant as `MAX_RW_COUNT()`, and every parameter as `old(…)`.

---

## Part 1 · the milestone lemmas

Statements: `lemma_flat_push(s, i)`: the first `i + 1` segments are the first `i`, then segment
`i`, for `total` and for `flat_addrs`. `lemma_flat_len(s)`: `flat_addrs(s)` has `total(s)`
entries. `lemma_flat_prefix(s, m)`: the first `m` segments' total is at most the whole total, and
their addresses are a prefix of the whole list. `lemma_flat_index(s, i, j)`: byte `j` of segment
`i` is at flat index `total(first i) + j`, which is below `total(s)`.

### Unfolding one segment

**R1 · `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));`** changes the **context**.
`total` and `flat_addrs` (in the guide, `boxes` and `labels`) peel off the last entry. Unfolding
them on the prefix of `i + 1` entries needs "that prefix without its last entry is the prefix of
`i` entries". The verifier does not see that by itself. `=~=` makes it compare the two sequences
element by element (extensionality), and one such assert unfolds every spec fn of that shape at
once. The other half of the unfold, `s.subrange(0, i + 1).last() == s[i]`, is automatic.
Placeholders: the packing list `s: Seq<(u32, u32)>`, `i: int` with `0 <= i < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(boxes(s.subrange(0, i + 1)) == boxes(s.subrange(0, i)) + s[i].0);` | ✗ assertion `assert(boxes(s.subrange(0, i + 1)) == boxes(s.subrange(0, i)) + s[i].0);` |
| off R1 `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));` | ✗ postcondition `boxes(s.subrange(0, i + 1)) == boxes(s.subrange(0, i)) + s[i].0` · ✗ postcondition `labels(s.subrange(0, i + 1)) == labels(s.subrange(0, i)) + run(s[i])` · ✘ `labels(old(s).subrange(0, old(i) + 1)) =~= labels(old(s).subrange(0, old(i))).add(run(old(s).index(old(i))))` |

The probe sits above the step, so it shows the gap the step closes.

### Induction

**R2 · a recursive call in a proof fn** changes the **context**: it is the induction hypothesis.
With `decreases s.len()`, the call on `s.drop_last()` gives the lemma's ensures for the shorter
sequence, and the verifier unfolds `boxes(s)` one level by itself to finish. Verus never does
induction on its own. Placeholders: `s: Seq<(u32, u32)>`, the fact `boxes(s) >= 0`.

| Experiment | Verifier |
|---|---|
| off R2 `r2_nonneg(s.drop_last());` | ✗ postcondition `boxes(s) >= 0` |

**R3 · induction upward on a prefix length** changes the **goal list**: `decreases s.len() - m`
with a recursive call at `m + 1` walks the prefix up to the whole sequence. Each step also needs
the one-entry unfold, called as a lemma (R1, R7). The base case `m == s.len()` needs
`s.subrange(0, m) =~= s`: the verifier does not know that the full-length prefix is `s` itself.
The same three steps also prove an `is_prefix_of` clause (the guide's `labels` prefix, the
exercise's `flat_addrs` prefix): no transitivity step for `is_prefix_of` is needed.
Placeholders: `s`, `m: int` with `0 <= m <= s.len()`.

| Experiment | Verifier |
|---|---|
| off R3 `r3_prefix(s, m + 1);` | ✗ postcondition `boxes(s.subrange(0, m)) <= boxes(s)` · ✗ postcondition `labels(s.subrange(0, m)).is_prefix_of(labels(s))` |
| off R3 `r1_unfold(s, m);` | ✗ postcondition `boxes(s.subrange(0, m)) <= boxes(s)` · ✗ postcondition `labels(s.subrange(0, m)).is_prefix_of(labels(s))` |
| off R3 `assert(s.subrange(0, m) =~= s);` | ✗ postcondition `boxes(s.subrange(0, m)) <= boxes(s)` · ✗ postcondition `labels(s.subrange(0, m)).is_prefix_of(labels(s))` |

### Indexing into a concatenation

**R4 · `a + b` on sequences and `Seq::new(n, f)`** change no goal: their facts are automatic.
`(a + b).len() == a.len() + b.len()`, `(a + b)[a.len() + j] == b[j]`, and
`Seq::new(n, f)[j] == f(j)` for `0 <= j < n`. So an index into a concatenation is found by
subtracting the first part's length. In the exercise that is `flat_addrs` of the first `i + 1`
segments at index `total(first i) + j`, once `lemma_flat_len` says the first part has
`total(first i)` entries. `p.is_prefix_of(q)` (vstd) means `p.len() <= q.len()` and `p` equals
`q`'s first `p.len()` entries. It carries an index one way only: once a term `p[k]` is in the
context, `q[k] == p[k]` follows. A goal that mentions only `q[k]` does not bring `p[k]` in, so
first assert the fact about `p[k]`; that one assert is the whole transfer, with no detour through
`q.subrange(0, p.len())`. In `lemma_flat_index`, `p` is `flat_addrs` of the first `i + 1`
segments and `q` is `flat_addrs(s)`. Placeholders: `a: Seq<u32>`, the entry `e = (qty, item)`,
`run(e)` = `qty` copies of `item`, and in `r4_prefix_index` a `q` with
`(a + run(e)).is_prefix_of(q)`.

| Experiment | Verifier |
|---|---|
| probe `assert((a + run(e)).len() == a.len() + e.0);` | ✓ known |
| probe `assert(a.is_prefix_of(a + run(e)));` | ✓ known |
| probe `assert(q[a.len() + j] == e.1);` | ✗ unknown |
| off R4 `assert((a + run(e))[a.len() + j] == e.1);` | ✗ postcondition `q[a.len() + j] == e.1` |

The probe sits above the step: about `q` alone the verifier knows nothing until the `p[k]` fact.

## Part 2 · `check_iov` (milestone)

Statement: return exactly `iov_error(iov@)`: `EINVAL` for more than 1024 segments or a total past
`MAX_RW_COUNT`, otherwise `EFAULT` if some segment fails `access_ok`, otherwise `None`.

The segment count is tested once, before the loop. `iov.len()` is a `usize` and `UIO_MAXIOV` a
`u64`, so `iov.len() > UIO_MAXIOV` is a type error ("mismatched types"); write
`iov.len() as u64 > UIO_MAXIOV`. The loop needs no invariant for it: the body does not know it
(an `assert(iov.len() <= UIO_MAXIOV)` there fails), but the code after the loop still does, and
that is the only place it is used. Without the test: "postcondition not satisfied" at the last line.

### A capped running sum

**R5 · a running sum of untrusted values against a cap** changes the **goal list**: exec
`t + v[i]` must stay in range, and nothing bounds `v[i]`. Compare without adding:
`if v[i] > CAP - t { … }`, with the invariant `t <= CAP` so that `CAP - t` cannot underflow.
After the test `t + v[i] <= CAP`, so the addition is safe. Placeholders: `v: &Vec<u32>`, the
guide's cap `SHELF_CAP` (the exercise uses `MAX_RW_COUNT` and `u64`).

| Experiment | Verifier |
|---|---|
| off R5 `t <= SHELF_CAP,` | ✗ overflow `if v[i] > SHELF_CAP - t {` · ✗ postcondition `t <= SHELF_CAP` · ✘ `0 <= SHELF_CAP() - t` |
| probe `if t + v[i] > SHELF_CAP { return t; }` | ✗ overflow `if t + v[i] > SHELF_CAP { return t; }` |

The tree for the probe prints `tmp% + tmp% < 4294967296`: `v[i]` is a call, renamed in the tree.

### Error precedence

**R6 · a flag invariant `bad == exists|j: int| 0 <= j < i && P(j)`** changes the **goal list**:
the loop records a failure without returning, so a check with higher precedence later in the
pass still runs. At the end `i == v.len()`, and the invariant is the ensures. `#[trigger]` names
the term that lets the verifier use the `exists`. When the flag is false, the `exists` is
false: that is a forall over `j`, and the verifier applies it to an entry `j` only once the
trigger term `v[j].0` appears. Placeholders: `v: &Vec<(u32, u32)>`, the failure
"an entry with quantity 0".

| Experiment | Verifier |
|---|---|
| off R6 `bad == exists\|j: int\| 0 <= j < i && #[trigger] v[j].0 == 0,` | ✗ postcondition `bad == exists\|j: int\| 0 <= j < v.len() && #[trigger] v[j].0 == 0` |

In the exercise the flag stands for EFAULT. Returning `Some(Errno::EFAULT)` at the bad segment
fails at that return: a later segment can still push the total past `MAX_RW_COUNT`, and then the
answer is EINVAL.

### Lemmas inside exec code

**R7 · `proof { lemma(args); }`** changes the **context**: after the call the lemma's ensures, for
those args, are known, and its `requires` are goals at the call. A loop that grows a total one
entry at a time calls the one-entry unfold (R1) on every pass. After the loop, one `=~=` says the
prefix of all `v.len()` entries is `v@`. Placeholders: `v: &Vec<(u32, u32)>` with
`v.len() <= 1000`, the total `t: u64` with the bound `t <= i * 0xFFFF_FFFF` (M037 R5).

| Experiment | Verifier |
|---|---|
| off R7 `proof { r1_unfold(v@, i as int); }` | ✗ invariant maintained `t == boxes(v@.subrange(0, i as int))` |
| off R7 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `t == boxes(v@)` |

At `check_iov`'s EINVAL return inside the loop, the total of the first `i + 1` segments is past
`MAX_RW_COUNT`. `iov_error` talks about the whole total, so call `lemma_flat_prefix(iov@, i + 1)`
there. Without it: "postcondition not satisfied" at that return.

## Part 3 · `gather`

Statement: an `Err` is the import's verdict, or `EFAULT` when the verdict is `None` and the very
first byte faults. `Ok(out)` copies the bytes at `flat_addrs(iov@)[0], [1], …` up to the first
fault, and `out` is empty only when the total is 0.

### Nested loops

**R8 · an inner loop** changes the **context** like any loop: inside it only its own invariants
are known. The outer loop's invariants, the outer counter's bound `i < n` and the function's
`requires` are all forgotten, so the inner loop restates each one it needs. Placeholders:
`n: u32` with `n <= 1000`, the counter `c == 10 * i + j`.

| Experiment | Verifier |
|---|---|
| off R8 `n <= 1000,` | ✗ overflow `c = c + 1;` · ✘ `c + 1 < 4294967296` |
| off R8 `i < n,` | ✗ overflow `c = c + 1;` · ✘ `c + 1 < 4294967296` |

In `gather`, the restated validation (`iov_error(iov@) is None`) is what the fault returns and
`base + j` need, and `i < iov.len()` is what the `lemma_flat_index` call needs.

### Worked combination

**W1 · R1 + R7 + R8:** expand a packing list into one label per box, with nested loops. The outer
invariant: `w` is the labels of the first `i` entries. The inner loop restates which entry it is
in, and says `w` is those labels plus the first `j` labels of entry `i`. After the inner loop the
R1 lemma, called there, says that is the labels of the first `i + 1` entries.

| Experiment | Verifier |
|---|---|
| off W1 `(qty, item) == s@[i as int],` | ✗ invariant maintained `w@ == labels(s@.subrange(0, i as int)) + run(s@[i as int]).subrange(0, j as int)` |
| off W1 `w@ == labels(s@.subrange(0, i as int)) + run(s@[i as int]).subrange(0, j as int),` | ✗ invariant maintained `w@ == labels(s@.subrange(0, i as int)),` |
| off W1 `proof { r1_unfold(s@, i as int); }` | ✗ invariant maintained `w@ == labels(s@.subrange(0, i as int)),` |
| off W1 `assert(s@.subrange(0, s.len() as int) =~= s@);` | ✗ postcondition `w@ == labels(s@)` |

The exercise states the copy differently: not "out equals a sequence", but the ensures' own
forall over `out`, with `lemma_flat_index` giving the flat address of byte `j` of segment `i`.
That form also covers the early returns, where only part of a segment was copied.

## Traps

- **An untrusted length can overflow the running total** (R5). `tot + len > MAX_RW_COUNT` is an
  overflow error; test `len > MAX_RW_COUNT - tot`, with `tot <= MAX_RW_COUNT` in the invariant.
  The same holds for a segment's range: `len > TASK_SIZE || base > TASK_SIZE - len`, never
  `base + len`.
- **EFAULT must wait** (R6). The model checks the total before access_ok, so a bad segment followed
  by an over-long total is EINVAL. Record the bad segment in a flag.
- **Inner loops forget too** (R8). Restate the validation, the segment index and which segment
  `(base, len)` is, or the fault returns and the lemma call fail.
- **`base + j` is safe only through `iov_error`.** `iov_error(iov@) is None` means no segment
  fails `access_ok`: the `exists` is false, so it acts as a forall over segments, triggered on
  `iov@[i].0`. That forall gives segment `i`'s `access_ok` only once a term `iov@[i].0` is in the
  context. The `lemma_flat_index` call before the read supplies one (its ensures mention
  `s[i].0`); with the call after the read, `base + j` is an overflow error. Restating
  `base + len <= TASK_SIZE` in the inner invariant also works.
- **`is_prefix_of` needs the short side's index first** (R4). In `lemma_flat_index`, the three
  lemma calls alone leave the address clause unproved; the assert on `flat_addrs` of the first
  `i + 1` segments at that index finishes it.
- **The first fault is EFAULT, not `Ok(empty)`.** When nothing was copied and the total is not 0,
  `Ok(out)` fails the clause `total(iov@) > 0 ==> out.len() > 0`.
- **`byte(a).unwrap()` of a fault is an arbitrary value.** Keep the ensures' form
  `um.byte(flat_addrs(iov@)[k]) == Some(out[k])` in the invariants.
- **Passing the import does not mean readable.** Addresses in `[USER_LEN, TASK_SIZE)` and unmapped
  bytes fault, so every fault return is reachable.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element spec fn on a prefix | `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));` | R1 |
| induction on a sequence | `decreases s.len()`, body `if s.len() > 0 { lemma(s.drop_last()); }` | R2 |
| a fact about every prefix | `decreases s.len() - m`, call at `m + 1`, base case `s.subrange(0, m) =~= s` | R3 |
| index into `a + b` | `(a + b)[a.len() + j] == b[j]` is automatic | R4 |
| carry an index through `p.is_prefix_of(q)` | `assert(p[k] == x);`, then `q[k] == x` is known | R4 |
| a running total of untrusted values | `invariant t <= CAP`, body `if x > CAP - t { return …; } t = t + x;` | R5 |
| a lower-precedence error that must not return early | `bad = true;` with `invariant bad == exists\|j: int\| 0 <= j < i && P(#[trigger] v[j])` | R6 |
| a lemma's fact at one point of exec code | `proof { lemma(args); }` | R7 |
| the prefix of all entries is the whole | `assert(v@.subrange(0, v.len() as int) =~= v@);` | R7 |
| an inner loop that needs an outer fact | restate it in the inner invariant | R8 |
| copy segment by segment, byte by byte | outer `for i`, inner `for j`, both with the forall over `out` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
