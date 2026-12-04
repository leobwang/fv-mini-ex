# M250 · copy_from_user with faults: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation (M037 R3), `u64`, `Vec`, its view `v@` and `push`, `spec fn`, `Option`. **New here:** the
topic's model of user memory (`UserMem`, `byte`, `get_user_u8`, `access_ok`, `TASK_SIZE`), an
overflow-safe range check, matching on an `Option` returned by an exec getter, an early `return`
inside a loop, the `== Some(out[k])` way of stating a copied value, and a tuple result.

**The model** (frozen in the spec, shared by the topic's user-memory problems):

| Name | Meaning |
|---|---|
| `TASK_SIZE` | `0x7fff_ffff_f000`, the top of user space on x86-64 (`TASK_SIZE_MAX` = 2^47 − 4096) |
| `USER_LEN` | 65536: the model's user memory covers addresses `[0, USER_LEN)` |
| `um.byte(a)` | `Some(b)` when address `a` holds the mapped byte `b`; `None` when reading it faults (`a` outside `[0, USER_LEN)`, past the end of `um.bytes` or `um.mapped`, or unmapped) |
| `get_user_u8(um, a)` | the exec read of one byte: returns exactly `um.byte(a)`, with no side effect on a fault |
| `access_ok(src, n)` | `src + n <= TASK_SIZE` over `int`: the range `[src, src + n)` lies in user space |
| result `(out, left)` | `left` = bytes **not** copied (Linux's convention); `out` holds the `n - left` bytes copied |

Addresses in `[USER_LEN, TASK_SIZE)` pass `access_ok` but always fault, so a copy can pass the
check and still stop early. Single CPU: nothing changes `um` during the call.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M250` checks that.
To try a step of the exercise, edit a copy of `problem.rs` and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (tree `src + n < 18446744073709551616 ✘`) | an exec `+` may pass `u64::MAX`, or an exec `-` may go below 0 | test without adding (R1), or restate a bound in the invariant (R3) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause, `at this exit` at a `return`) | at that return the context does not imply that clause | an invariant that carries the fact to the return (R4, R5) |
| invariant not satisfied before loop | the invariant is false at the start | the check before the loop that makes it true (R1) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant for `i + 1` | a missing companion invariant (`out.len() == i`) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| `x.0 =~= …` in a tree, for an `Option` `x` | the payload of `x`: `Some(v).0` is `v`; `None.0` is an arbitrary value | state the fact as `x == Some(v)` (R5) |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, a named
constant as `TASK_SIZE()`, and every parameter as `old(…)`.

---

## Part 1 · `copy_from_user`

Statement: if `access_ok(src, n)` fails, return `(empty, n)`. Otherwise copy the bytes at `src`,
`src + 1`, … into `out` until the first fault or until all `n` are copied, and return
`(out, n - out.len())`. Each copied byte must be the user byte (`um.byte(src + k) == Some(out[k])`),
and when some bytes are left, the byte at `src + out.len()` must fault.

### Checking the range

**R1 · an overflow-safe range check** changes the **goal list**: exec `lo + len` adds the goal
`lo + len < 2^64`, which nothing proves for arbitrary `u64`s. This is the classic CVE pattern: a
wrapped sum passes the check. Compare without adding: first `len` with the limit, then `lo` with
`limit - len`. After `if len > LIMIT { return false; }` the verifier knows `len <= LIMIT`, so the
subtraction cannot underflow. Placeholders: `lo len: u64`, the guide's limit `LIMIT` (the exercise
uses `TASK_SIZE`).

| Experiment | Verifier |
|---|---|
| probe `let bad: bool = lo + len <= LIMIT;` | ✗ overflow `let bad: bool = lo + len <= LIMIT;` · ✘ `lo + len < 18446744073709551616` |
| off R1 `if len > LIMIT { return false; }` | ✗ overflow `lo <= LIMIT - len` · ✘ `0 <= LIMIT() - len` |

### Reading one value

**R2 · `match get(…) { Some(v) => …, None => … }`** changes the **context**. After the call the
verifier knows only the getter's `ensures` (`r == slot(t@, a)` in the guide, `r == um.byte(a)` in
the exercise). Each arm adds its pattern: in `Some(v)` it knows `slot(t@, a) == Some(v)`, in `None`
it knows the slot is `None`. In the `None` arm, `.unwrap()` of the slot is an arbitrary value:
nothing is known about it. Placeholders: `t: &Vec<Option<u32>>`, `a: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(slot(t@, a as int) == Some(v));` | ✓ known |
| probe `assert(slot(t@, a as int) is None);` | ✓ known |
| probe `assert(slot(t@, a as int).unwrap() == 0);` | ✗ unknown |

### Addresses inside the loop

**R3 · a restated range bound** changes the **context** inside a loop. A `requires`, or a check
made before the loop, is not known in the body (loop isolation), so `lo + i` could overflow.
Restating `lo + len <= LIMIT` in the invariant gives `lo + i < lo + len <= LIMIT` in every pass.
In the exercise the restated bound does a second job: it is `access_ok(src, n)`, which the
postconditions at the early return need. Placeholders: `lo len: u64` with `requires lo + len <= LIMIT`.

| Experiment | Verifier |
|---|---|
| off R3 `lo + len <= LIMIT,` | ✗ overflow `if read_slot(t, lo + i).is_some() {` · ✘ `lo + i < 18446744073709551616` |

### Stopping early

**R4 · `return e;` inside a `for` loop** changes the **goal list**: on that path the loop ends,
and the function's `ensures` is a goal right there. It is proved from the invariant (what holds for
`0..i`) and the branch condition (what holds at `i`). No invariant goal arises for that path. The
invariant "nothing found so far" carries the part below `i` to both returns: the early one and the
one after the loop. Placeholders: `v: &Vec<u32>`, the result `r: usize`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|k: int\| 0 <= k < i ==> v[k] != 0,` | ✗ postcondition `forall\|k: int\| 0 <= k < r ==> v[k] != 0` · ✘ `!(old(v).view().index(k) == 0)` |
| probe `assert(v[i as int] == 0);` | ✓ known |

The postcondition fails twice, once at `return i;` and once at the final `v.len()`.

### Values pushed so far

**R5 · `forall|k: int| 0 <= k < i ==> slot(t@, k) == Some(w[k])`**, with `w.len() == i`, changes
the **goal list**: the invariant "every value pushed so far is the one in the table". In the
`Some(x)` arm the getter gave `slot(t@, i) == Some(x)`, and `push(x)` keeps the invariant at
`i + 1`. Write it with `== Some(w[k])`, never `w[k] == slot(t@, k).unwrap()`: the second form says
nothing when the slot is empty (R2's last probe), so it would not rule out pushing garbage.
Placeholders: `t: &Vec<Option<u32>>` with every slot below `len` filled, the result `w: Vec<u32>`.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|k: int\| 0 <= k < i ==> slot(t@, k) == Some(w[k]),` | ✗ postcondition `forall\|k: int\| 0 <= k < len ==> slot(t@, k) == Some(w[k])` · ✘ `slot(old(t).view(), k) =~= Some(w.view().index(k))` · ✘ `slot(old(t).view(), k).0 =~= w.view().index(k)` |

### Returning a pair

**R6 · a tuple result `-> (r: (A, B))`** changes the **goal list**: each `ensures` clause about
`r.0` and `r.1` is a goal at every return, and the body returns a pair expression `(a, b)`. `r`
itself exists only in the `ensures`. Placeholders: `x: u64`, the pair (page number, offset).

| Experiment | Verifier |
|---|---|
| probe `return (x % 4096, x / 4096);` | ✗ postcondition `r.0 * 4096 + r.1 == x` · ✗ postcondition `r.1 < 4096` · ✘ `r.0 * 4096 + r.1 == old(x)` |

### Worked combination

**W1 · R1 + R3 + R4:** is every slot of `[lo, lo + len)` filled? Reject a bad range first (R1),
restate the range bound in the invariant (R3) so `lo + i` is safe, and return `false` at the first
empty slot (R4). Here the invariant is stated over absolute addresses `a` in `[lo, lo + i)`; the
exercise states it over offsets `k` in `[0, i)` (address `src + k`). Both work.

| Experiment | Verifier |
|---|---|
| off W1 `if len > LIMIT \|\| lo > LIMIT - len { return false; }` | ✗ invariant on entry `lo + len <= LIMIT` |
| off W1 `lo + len <= LIMIT,` | ✗ overflow `if read_slot(t, lo + i).is_none() {` · ✘ `lo + i < 18446744073709551616` |
| off W1 `forall\|a: int\| lo <= a < lo + i ==> slot(t@, a) is Some,` | ✗ postcondition `ok <==> lo + len <= LIMIT && forall\|a: int\| lo <= a < lo + len ==> slot(t@, a) is Some` · ✘ `slot(old(t).view(), a) is Some` |
| probe `assert(slot(t@, lo + i) is None);` | ✓ known |

The `return false;` inside the loop needs no step: its `!forall` goal finds the witness `lo + i`,
because the getter's result already mentions `slot(t@, lo + i)`.

The exercise is W1 with R5's pushes: the same check and restated bound, an early `return` at the
first `None`, and a `Vec` of the values read, returned as a pair with the count not copied.

## Traps

- **`src + n` in exec code can wrap** (R1). `if src + n > TASK_SIZE` is an overflow error in Verus,
  and in C it is the bug that lets a huge `n` pass the check. Test `n > TASK_SIZE` first, then
  `src > TASK_SIZE - n`.
- **The check before the loop is forgotten inside it** (R3). Restate `src + n <= TASK_SIZE`, or
  `src + i` overflows and the early return cannot prove the `!access_ok(src, n)` clause.
- **`left` counts the bytes NOT copied.** At a fault at offset `i`, return `(out, n - i)`; after a
  full copy, `(out, 0)`. Returning `(out, n)` at a fault breaks `out.len() == n - left`.
- **`byte(a).unwrap()` of a fault is an arbitrary value** (R2). The spec says
  `um.byte(src + k) == Some(out[k])`, which also says the byte did not fault; keep the same form in
  the invariant (R5).
- **Passing `access_ok` does not mean readable.** Addresses in `[USER_LEN, TASK_SIZE)` and unmapped
  bytes fault, so the early return is reachable after a successful check.
- **`out.len() == i` belongs in the invariant**, or the next `push` has no known position.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `lo + len <= LIMIT` without overflow | `if len > LIMIT \|\| lo > LIMIT - len { return …; }` | R1 |
| use a value from an `Option` getter | `match get(t, a) { Some(v) => …, None => … }` | R2 |
| a precondition or earlier check inside the loop | restate it in the invariant | R3 |
| stop at the first bad element | `if bad { return e; }` in the loop body, invariant "none bad below `i`" | R4 |
| "each value pushed is the one read" | `invariant w.len() == i, forall\|k: int\| 0 <= k < i ==> get_spec(k) == Some(w[k])` | R5 |
| return two values | `-> (r: (A, B))`, body `(a, b)`, ensures on `r.0`, `r.1` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
