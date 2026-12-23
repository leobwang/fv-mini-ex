# M251 · strncpy_from_user: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation, `u32`/`u64`, `Vec`, its view `v@` and `push`, `spec fn`, `Option`, `Result`. From M250:
the topic's user-memory model, matching on the `Option` an exec getter returns, an early `return`
inside a loop, and a range bound restated in the invariant. From E143: the `Errno` enum.
**New here:** a three-way result (two `Ok` shapes and one `Err`), a literal pattern arm
(`Some(0) =>`) ahead of a general one, an overflow bound that comes from the reads that succeeded
rather than from a check, choosing a forall's trigger with `#[trigger]`, and an `exists` goal at an
error return.

**The model** (frozen in the spec, shared by the topic's user-memory problems):

| Name | Meaning |
|---|---|
| `TASK_SIZE` | `0x7fff_ffff_f000`, the top of user space on x86-64 (`TASK_SIZE_MAX` = 2^47 − 4096) |
| `USER_LEN` | 65536: the model's user memory covers addresses `[0, USER_LEN)` |
| `um.byte(a)` | `Some(b)` when address `a` holds the mapped byte `b`; `None` when reading it faults (`a` outside `[0, USER_LEN)`, past the end of `um.bytes` or `um.mapped`, or unmapped) |
| `get_user_u8(um, a)` | the exec read of one byte: returns exactly `um.byte(a)`, with no side effect on a fault |
| `access_ok(src, n)` | `src + n <= TASK_SIZE` over `int`. Part of the shared block; this function does not use it |
| `Errno::EFAULT` | error 14, "bad address": the only error `strncpy_from_user` may return |
| NUL | the byte 0, which ends a C string |
| result `Ok(s)` | the bytes before the NUL. `s.len()` is Linux's return value: the string's length, or `count` when no NUL came in the first `count` bytes |
| result `Err(EFAULT)` | a read faulted at some offset `k < count`, and every byte before it was readable and not 0 |

Addresses in `[USER_LEN, TASK_SIZE)` pass `access_ok` but always fault. Linux limits the scan to the
`TASK_SIZE - src` bytes below `TASK_SIZE`; in the model every address at or past `TASK_SIZE` is also
past `USER_LEN`, so the reads fault there and no separate range check is needed. Single CPU: nothing
changes `um` during the call.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M251` checks that.
To try a step of the exercise, edit a copy of `problem.rs` and run `tools/check-file <copy>`
(it prints every error in full; plain `./check` prints the last 25 lines and only the message and
location of each earlier error).

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (tree `src + i < 18446744073709551616 ✘`) | an exec `+` may pass `u64::MAX` | a bound in the invariant that holds from `i == 0` on (R2) |
| postcondition not satisfied (`failed this postcondition` under the ensures' `match`, `at this exit` at one `return`) | at that return the context does not imply the arm for the value returned. The `match` is one clause, so each failing return gives its own error | look at which exit is marked: the `Ok` exits need the copied-bytes invariant, the `Err` exit needs the trigger (R3) |
| a tree line `(exists \|k\| … ) ✘` | the `Err` arm's `exists` was not proved: no witness was found, or the inner `forall` was not known at it | the trigger on the user-byte term (R3); before the loop, an assert at the witness (R4) |
| invariant not satisfied before loop | the invariant is false at `i == 0` | a form that holds before any read (R2's `i == 0 \|\|`) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant for `i + 1` | a missing companion invariant (`out.len() == i`), or an arm that pushes a 0 (R1) |
| warning: unreachable pattern | an arm can never match because an earlier arm takes all its values (`Some(b)` above `Some(0)`) | put the literal arm first (R1) |
| Could not automatically infer triggers for this quantifier | a `forall`/`exists` whose only terms have `+` inside (`shelf(t@, lo + k)`); Verus stops before verifying | mark the term with `#[trigger]` (R3) |
| Resource limit (rlimit) exceeded | the solver gave up, here typically on an `exists` goal it searches in vain | give the witness term with an `assert` (R4) |
| note: while loop: not all errors may have been reported | Verus stopped after a few errors in that loop; fixing them may reveal more | fix the reported ones and rerun |
| `x.0 =~= …` in a tree, for an `Option` `x` | the payload of `x`: `Some(v).0` is `v`; `None.0` is an arbitrary value | state the fact as `x == Some(v)` |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, a named
constant as `TASK_SIZE()`, and every parameter as `old(…)`.

---

## Part 1 · `strncpy_from_user`

Statement: read the user bytes at `src`, `src + 1`, … . At the first NUL return `Ok` of the bytes
before it; at the first fault return `Err(Errno::EFAULT)`; after `count` nonzero bytes return `Ok`
of all of them. Each returned byte must be the user byte at its address
(`um.byte(src + k) == Some(s[k])`) and not 0, and `src` and `count` are arbitrary.

### Three arms for one byte

**R1 · a literal pattern arm `Some(0) => …` before `Some(c) => …`** changes the **context** of the
later arm. A `match` tries its arms in order, and each arm knows that every earlier arm did not
match, so in `Some(c)` the verifier knows `c != 0`. Without the literal arm, `Some(c)` also takes
the 0. Put the other way round (`Some(c)` first), the literal arm is unreachable: rustc warns
"unreachable pattern" and `c` may be 0 again. Placeholders: `t: &Vec<Option<u32>>`, `a: u32`, the
result `x: u32` that must not be 0.

| Experiment | Verifier |
|---|---|
| off R1 `Some(0) => 1,` | ✗ postcondition `x != 0` · ✘ `!(x == 0)` |
| probe `assert(c != 0);` | ✓ known |

### An overflow bound with no requires

**R2 · a bound from the reads that succeeded** changes the **context** inside the loop. With no
`requires` on `lo` and no check before the loop, nothing bounds `lo` but the type. Every read that
returned `Some` was at an address below `SHELF_LEN`, though (the spec fn's `if` says so), so after
it `lo + i + 1 <= SHELF_LEN`. The invariant `i == 0 || lo + i <= SHELF_LEN` holds at the start and
keeps `lo + i` in range: at `i == 0` the sum is `lo` itself. The plain `lo + i <= SHELF_LEN` is
false at the start for a large `lo`. Placeholders: `lo n: u32`, the limit `SHELF_LEN` (the exercise
uses `USER_LEN` and `u64`).

| Experiment | Verifier |
|---|---|
| off R2 `i == 0 \|\| lo + i <= SHELF_LEN,` | ✗ overflow `match read_shelf(t, lo + i) {` · ✘ `lo + i < 4294967296` |
| probe `lo + i <= SHELF_LEN,` | ✗ invariant on entry `lo + i <= SHELF_LEN,` |

In the exercise this is the trap the catalog calls out: `src` near the top of `u64` makes
`src + i` wrap, and only the faults stop the scan before that.

### Which term fires the invariant

**R3 · `#[trigger] e` inside a `forall`** changes the **context**: a `forall` fact is used only at
terms that match its trigger. For `shelf(t@, lo + k) == Some(w[k])` Verus picks `w[k]` by itself,
because it avoids terms with `+` inside. A goal that mentions `shelf(t@, lo + j)` but not `w[j]` then
cannot use the invariant. Marking the shelf term makes the goal's own term fire it. In the guide the
`#[trigger]` sits on its own line so that it can be toggled alone. A quantifier whose only terms
have `+` inside gets no trigger at all: "Could not automatically infer triggers", which is why the
exercise's `Err` clause carries two `#[trigger]` marks. Placeholders: `w: Vec<u32>`, the codes read.

| Experiment | Verifier |
|---|---|
| off R3 `#[trigger]` | ✗ postcondition `forall\|j: int\| 0 <= j < w.len() ==> #[trigger] shelf(t@, lo + j) is Some` · ✘ `shelf(old(t).view(), old(lo) + j) is Some` |

The postcondition fails twice, at `return w;` in the loop and at the final `w`. In the exercise,
the `Err` clause's inner `forall` asks about `um.byte(src + j)`, so the copied-bytes invariant needs
its trigger on `um.byte(src + k)`, not on `out[k]`.

### An error with a witness

**R4 · a goal `exists|k| P(k)`** changes the **goal**: the verifier does not search for a witness.
It proves the goal when a term matching the trigger at some `w` with `P(w)` is already known. In the
loop the getter's result mentions `shelf(t@, lo + i)`, so `return true` finds `k = i` by itself
(the probe). Before the loop no such term exists: assert `P` at the witness, in the trigger's own
shape. `assert(shelf(t@, lo + 0) is None);` works; `assert(shelf(t@, lo as int) is None);` proves
the same fact but is a different term, and the `exists` still fails. Placeholders: `lo n: u32`, the
result `b: bool` ("some slot below `n` is broken").

| Experiment | Verifier |
|---|---|
| off R4 `assert(shelf(t@, lo + 0) is None);` | ✗ postcondition `b ==> exists\|k: int\| 0 <= k < n && #[trigger] shelf(t@, lo + k) is None` |
| probe `assert(exists\|k: int\| 0 <= k < n && #[trigger] shelf(t@, lo + k) is None);` | ✓ known |

The exercise's `None` arm is the probe's case: the witness is `i`, and the inner `forall` (every
byte below `i` readable and not 0) comes from the invariant once R3's trigger is right.

### Worked combination

**W1 · R1 + R2:** the size `c` of the first group on the shelf from slot `lo`, looking at most `n`
slots. The scan stops at a divider (R1's literal arm) or at a broken slot and carries R2's bound for
`lo + i`. Its second invariant is about one slot only, "the slot just read is not a divider", so it
needs no `forall` and no trigger. The `Some(0)` arm is what keeps it true: without that arm the
general arm steps over a divider.

| Experiment | Verifier |
|---|---|
| off W1 `i == 0 \|\| lo + i <= SHELF_LEN,` | ✗ overflow `match read_shelf(t, lo + i) {` · ✘ `lo + i < 4294967296` |
| off W1 `i > 0 ==> shelf(t@, lo + i - 1) != Some(0u32),` | ✗ postcondition `c > 0 ==> shelf(t@, lo + c - 1) != Some(0u32)` · ✘ `!(shelf(old(t).view(), old(lo) + c - 1) == Some(0))` |
| off W1 `Some(0) => return i,` | ✗ invariant maintained `i > 0 ==> shelf(t@, lo + i - 1) != Some(0u32)` |

The second row fails at all three returns. The exercise needs more than W1: every byte read so far,
not only the last one, must be kept with its value, so its invariant is R3's `forall` over the
`Vec` of bytes, with R1's "not 0" added and the trigger on the user byte; and the broken-slot return
becomes an `Err` whose witness R4 explains.

## Traps

- **`src + i` can overflow** (R2). There is no `requires` and no check, so the bound must come from
  the reads: `src + i <= USER_LEN` alone fails "before loop"; `i == 0 ||` in front makes it hold.
- **Verus's own trigger choice is `out[k]`** (R3). With it, every `Ok` exit verifies and the `None`
  exit fails with "postcondition not satisfied": the `Err` arm's inner `forall` asks about
  `um.byte(src + j)`. Mark `#[trigger] um.byte(src + k)` in the invariant.
- **The literal arm goes first** (R1). `Some(b)` above `Some(0)` gives the warning "unreachable
  pattern", and pushing a possible 0 breaks the invariant ("not satisfied at end of loop body").
- **The NUL is not part of `s`.** At `Some(0)` return `Ok(out)` without pushing; the clause
  `s.len() < count ==> um.byte(src + s.len()) == Some(0u8)` is what that return proves.
- **`out[k] != 0` belongs in the invariant.** Without it the `match` fails at all three exits: the
  `Ok` arms need it for the result, and the `Err` arm needs "not 0" for the bytes below the fault.
- **Do not reject `!access_ok(src, count)` up front.** A short string near the top of the range has
  its NUL before the bad addresses, and the spec then wants `Ok`. The Linux-style
  `if count > TASK_SIZE || src > TASK_SIZE - count { return Err(Errno::EFAULT); }` fails with
  "postcondition not satisfied" at that return.
- **An early `Err` before the loop needs its witness** (R4). `if count > 0 && src >= USER_LEN`
  followed by `return Err(Errno::EFAULT);` ends in "Resource limit (rlimit) exceeded";
  `assert(um.byte(src + 0) is None);` before the return verifies, and `um.byte(src as int)` does
  not ("postcondition not satisfied"). The loop alone needs no such check.
- **`byte(a).unwrap()` of a fault is an arbitrary value.** Keep the spec's `== Some(out[k])` form in
  the invariant.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| tell a 0 byte from the others | `match get(…) { Some(0) => …, Some(b) => …, None => … }` (literal arm first; then `b != 0`) | R1 |
| `lo + i` safe with no `requires` or check | `invariant i == 0 \|\| lo + i <= LIMIT` (each successful read was below `LIMIT`) | R2 |
| a forall invariant that a goal about `f(lo + j)` can use | `forall\|k: int\| 0 <= k < i ==> #[trigger] f(lo + k) == Some(w[k])` | R3 |
| a quantifier whose only term has `+` inside | `#[trigger]` on that term, or Verus stops: "Could not automatically infer triggers" | R3 |
| prove `exists\|k\| … f(lo + k) …` | inside the loop: nothing (the getter mentions `f(lo + i)`); elsewhere: `assert(P(lo + w))` in the trigger's shape | R4 |
| three outcomes in one `ensures` | `match r { Ok(s) => …, Err(e) => e == Errno::EFAULT && exists\|k\| … }` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
