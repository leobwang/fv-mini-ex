# M261 · KVM memslot insertion and gfn -> hva: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation for `requires` and for checks made before a loop (M037 R3, M250 R3), an early `return`
inside a loop (M250 R4), the overflow-safe range test `n > T || a > T - n` (M250 R1), `Vec` and
its view `v@`, `Option`, `Result` with the topic's `Errno` enum (E143), error precedence frozen as
a spec fn (M253 R2), a `&mut Vec` parameter with `old`/`final` (M253 R1), and the not-found
invariant "every slot scanned so far fails the test" (M253 R4). **New here:** an overflow-safe
test of `a + n * K <= LIMIT` with an untrusted `n`, a table predicate restated in a loop so the
entry read gets its bounds, two scans in a frozen error order (the second restates the first's
result), and `push` onto a table whose invariant is pairwise.

**The model** (frozen in the spec):

| Name | Meaning |
|---|---|
| gfn | guest frame number: a guest physical address divided by 4096 |
| hva | host virtual address: an address in the user memory of the VMM, the host process that runs the guest |
| `Slot { base_gfn, npages, uaddr }` | a memslot: guest frames `[base_gfn, base_gfn + npages)` are backed by host addresses `[uaddr, uaddr + npages * 4096)`. The VMM supplies all three fields, so a new slot may hold any `u64`s |
| `TASK_SIZE` | `0x7fff_ffff_f000`, the top of x86-64 user space. `uaddr + npages * 4096 <= TASK_SIZE` is KVM's `access_ok` on the host range |
| `GFN_LIMIT` | `2^52`. `base_gfn + npages <= GFN_LIMIT` says the guest physical range, in bytes, fits in `u64` |
| `MAX_SLOTS` | 32: the table never holds more; `set_memslot` requires room for one more |
| `slot_ok(s)` | the per-slot checks, over `int`: `npages > 0`, `uaddr % 4096 == 0`, and the two range bounds above |
| `gfn_overlap(a, b)`, `hva_overlap(a, b)` | the guest frame ranges, or the host ranges, of `a` and `b` share a point |
| `wf(s)` | the table invariant: at most `MAX_SLOTS` slots, each `slot_ok`, and no pair `i < j` overlapping in either sense |
| `set_err(s, new)` | the error to report, in this order: `EINVAL` (22) when `!slot_ok(new)`; else `EEXIST` (17) when some slot's frames overlap `new`'s; else `EPERM` (1) when some slot's host range overlaps `new`'s; else `None` |
| `contains(s, gfn)`, `hva(s, gfn)` | `gfn` lies in `s`'s frames; its host address is `uaddr + (gfn - base_gfn) * 4096` |
| `no_alias` | a frozen, proved lemma: under `wf`, two different frames never have the same hva |

KVM itself rejects only overlapping guest frames (`EEXIST`) and lets two slots share host memory.
The `EPERM` rule is this model's isolation policy: with it, `no_alias` holds, so one host page
backs at most one guest frame.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M261` checks that.
To try a step of the exercise, edit a copy of `problem.rs` and run `tools/check-file <copy>`
(it prints every error in full; plain `./check` prints the last 25 lines and only the message and
location of each earlier error).

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (tree `x * 4096 < 18446744073709551616`, or `0 <= c - y`) | an exec `*`, `+` or `-` may leave `u64`. A product of an untrusted value with a literal is its own goal, before any `+` | bound the factor first (R1), or restate the predicate that bounds it (R2) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause, `at this exit` at a `return`) | at that return the context does not imply that clause. A clause can fail at several returns; each is its own error | an invariant that carries the fact to that return (R2, R3), or the missing test before it |
| a tree ending `e is EEXIST ✘` under `r matches Err(e) ==> …` | that return reports a later error while an earlier one may still hold | carry the earlier scan's result into this loop (R3) |
| invariant not satisfied before loop | the invariant is false at the start: a check before the loop that should have made it true is missing | the test that establishes it (step 1 for `slot_ok(new)`, scan 1 for its result) |
| note: function body check (or while loop): not all errors may have been reported | Verus stopped listing failures for that function | fix the listed ones and rerun |

In the trees Verus writes `old(slots)` as `mut_ref_current(old(slots))`, `final(slots)` as
`mut_ref_future(old(slots))`, `v[k]` as `v.view().index(k)`, `x as u64` as `clip(u64, x)`, a value
already computed as `tmp%`, and every by-value parameter as `old(…)`.

---

## Part 1 · `set_memslot`

Statement: return the error `set_err` names, leaving the table unchanged, or else append `new` and
return `Ok(())`. Either way `wf` holds for the final table.

### Validating an untrusted product

**R1 · an exec test of `a + n * K <= LIMIT`** with untrusted `a` and `n` changes the **goal
list**: the product `n * K` is an overflow goal of its own, before the addition. Bound `n` first
with a literal division, `n > LIMIT / K`. When that test fails, `n * K <= LIMIT`, so `LIMIT - n * K`
is safe, and `a > LIMIT - n * K` is the test without the addition (M250's range test with `n * K`
for `n`). A product with a literal is linear, so the verifier gets `n * K <= LIMIT` from
`n <= LIMIT / K` by itself. Placeholders: `b: Booking`, the 50-minute lecture `K = 50`, the week
`WEEK = 10_080` minutes (`u32`).

| Experiment | Verifier |
|---|---|
| probe `let bad: bool = b.start + b.periods * 50 <= WEEK;` | ✗ overflow `b.periods * 50` · ✗ overflow `b.start + b.periods * 50` · ✘ `tmp% + clip(u32, b.periods * 50) < 4294967296` |
| off R1 `if b.periods > WEEK / 50 { return false; }` | ✗ overflow `b.periods * 50` · ✗ overflow `WEEK - b.periods * 50` · ✘ `0 <= tmp% - clip(u32, b.periods * 50)` |

Each row is two errors on one line: one on the product, one on the `+` or the `-`. In the exercise
the host range gives the same pair (`uaddr + npages * 4096`). The guest range is M250's test with
no product, and with its first half already done: `npages > TASK_SIZE / 4096` was tested earlier,
so `npages <= 2^35 < GFN_LIMIT` and `base_gfn > GFN_LIMIT - npages` alone is safe. An earlier
test that bounds a value also guards the later ones; a second guard is redundant, not wrong.

### Bounds on the entry the loop reads

**R2 · a table predicate restated in the invariant** changes the **context** inside the loop. The
`requires tidy(v@)` is forgotten there (loop isolation), and with it every bound on the entries.
Restated, its `forall` fires at the entry the body reads: after `let b = v[i];` the verifier knows
`fits(v[i])`, so `b.start + b.periods * 50` cannot overflow. Placeholders: `v: &Vec<Booking>` with
`requires tidy(v@)`, the running maximum `m: u32`.

| Experiment | Verifier |
|---|---|
| off R2 `tidy(v@),` | ✗ overflow `b.periods * 50` · ✗ overflow `let e = b.start + b.periods * 50;` · ✘ `b.periods * 50 < 4294967296` |
| probe `assert(fits(v[i as int]));` | ✓ known |

In the exercise the scans restate two facts: `wf(slots@)` for the slot read, and `slot_ok(new)`
for `new`'s own sums, which the passed `EINVAL` test gave before the loop.

### Two scans in a frozen error order

**R3 · two scans in a row** change the **context** of the second. What the first loop proved, its
invariant at `i = v.len()`, is known after it, but not inside the next loop (loop isolation). With
the errors in a frozen order and each written as an `exists` in the spec fn, a return in the second
scan must rule out the earlier error: it needs "the first scan found nothing", so restate that in
the second invariant. A return in the first scan needs no step for its `exists`: the read `v[i]` is
the witness. Placeholders: `v: &Vec<Booking>`, the new booking `b`, the guide's `BookErr` with
`Clash` before `Busy` (the same lecturer `host` twice).

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|k: int\| 0 <= k < v.len() ==> !clash(v[k], b));` | ✓ known |
| off R3 `forall\|k: int\| 0 <= k < v.len() ==> !clash(v[k], b),` | ✗ postcondition `r matches Err(e) ==> book_err(v@, b) == Some(e)` · ✘ `e is Clash` |

The probe sits between the two loops, where the first loop's invariant still holds. The failure is
at `return Err(BookErr::Busy);` only: `Ok(())` after the second loop knows the first result again.
In the exercise the first scan is `EEXIST` with `gfn_overlap`, the second `EPERM` with
`hva_overlap`.

### Appending to a pairwise table

**R4 · `v.push(b)` on a `&mut Vec`** changes the **context**: `final(v)@ == old(v)@.push(b)`. A
pairwise predicate such as `tidy` then holds for the longer sequence with no proof steps, once `b`
is known to be compatible with every old entry: `b` fits, and it clashes with none of them. Pairs of
old entries are as before; pairs with `b` are the new facts. Placeholders: `v: &mut Vec<Booking>`,
the new booking `b`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|k: int\| 0 <= k < old(v).len() ==> !clash(old(v)[k], b),` | ✗ postcondition `tidy(final(v)@),` · ✘ `tidy((mut_ref_future(old(v))).view())` · ✘ `!(clash((mut_ref_future(old(v))).view().index(i), (mut_ref_future(old(v))).view().index(j)))` |
| probe `assert(tidy(v@));` | ✓ known |

In the exercise the step-1 test and the two scans' invariants at `i = slots.len()` are exactly
those facts, for both overlap kinds, so `wf(final(slots)@)` follows at `Ok(())` with no step.

The exercise is R1, then R3's two scans with R2's restated facts, then R4. `slots` is a `&mut`
parameter, but the scans only read it: the verifier knows it is unchanged inside them, so no
`slots@ == old(slots)@` invariant is needed (M253 needed one because its body calls `set`).

## Part 2 · `gfn_to_hva`

Statement: return `Some(hva(s, gfn))` for the slot `s` that contains `gfn`, or `None` when no slot
does.

**W1 · R2 + a not-found invariant (M253 R4):** which booking holds minute `t`, and which of its
lectures (0, 1, …) is running then. `t - b.start` is computed only on the right of `&&`, after
`b.start <= t` (M250); the `* 50` is safe because R2's restated `tidy` gives `fits(v[i])`. The
`Some` clause's `exists` needs no step: its trigger is `v[k]`, and the body has read `v[i]`.
Placeholders: `v: &Vec<Booking>`, the minute `t: u32`, `holds(b, t)` for "`b` is running at `t`".

| Experiment | Verifier |
|---|---|
| off W1 `tidy(v@),` | ✗ overflow `t - b.start < b.periods * 50` · ✘ `b.periods * 50 < 4294967296` |
| off W1 `forall\|k: int\| 0 <= k < i ==> !holds(v[k], t as int),` | ✗ postcondition `r is None ==> forall\|k: int\| 0 <= k < v.len() ==> !holds(v[k], t as int),` · ✘ `!(holds(old(v).view().index(k), old(t)))` |
| probe `assert(holds(v[i as int], t as int));` | ✓ known |

The probe, inside the `if`, is the fact that makes the read entry the `exists` witness. The
exercise is W1 with `contains` for `holds` and the host address `uaddr + (gfn - base_gfn) * 4096`
for the lecture number: without the restated `wf`, both the `*` and the `+` of that sum are
overflow errors.

## Traps

- **`npages * 4096` overflows before any comparison** (R1). `uaddr + npages * 4096 > TASK_SIZE`
  gives two overflow errors; so does `uaddr > TASK_SIZE - npages * 4096` without the
  `npages > TASK_SIZE / 4096` test in front of it.
- **`npages == 0` is part of `slot_ok`.** Leave it out and `new` with no pages reaches the scans,
  where `slot_ok(new)` is "not satisfied before loop".
- **Each scan forgets the `requires` and the `EINVAL` test** (R2). Restate `wf(slots@)` for the slot
  read and `slot_ok(new)` for `new`'s sums, or the `+` and `*` in the overlap tests overflow.
- **The order of the errors is part of the spec** (R3). A new slot can overlap one slot's host range
  and a later slot's frames: that must be `EEXIST`. With one early-return scan per error, the host
  scan starts after the frame scan has finished and must carry its result. (One loop that records
  both kinds of overlap and decides after the loop is also correct.)
- **`#[verifier::loop_isolation(false)]` is banned here** (`BANNED: loop_isolation`). Put on a scan,
  it lets the loop see the facts before it, so R2's and R3's restated invariants would become
  optional; writing them is the exercise.
- **`gfn - s.base_gfn` underflows unless `s.base_gfn <= gfn` is tested first,** on the left of
  `&&` (M250). Swapped, it is "possible arithmetic underflow/overflow" (tree `0 <= gfn - s.base_gfn`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `a + n * K <= LIMIT` with untrusted `n`, no overflow | `n > LIMIT / K \|\| a > LIMIT - n * K` (true when it fails) | R1 |
| bounds on the entry a loop reads | restate the table predicate: `invariant wf(v@)` | R2 |
| a fact checked before the loop, used inside it | restate it: `invariant slot_ok(new)` | R2 |
| errors in a frozen order, one scan each | one loop per error; each later loop restates the earlier scans' results at `k < v.len()` | R3 |
| "no entry so far matches" | `invariant forall\|k: int\| 0 <= k < i ==> !p(v[k])` | R3, W1 |
| keep a pairwise invariant across `v.push(x)` | know `x` is valid and compatible with every old entry; no step after the push | R4 |
| an `exists` result at a `return` inside the loop | nothing: the read `v[i]` is the witness | R3, W1 |
| subtract only when it cannot underflow | `lo <= x && x - lo < n` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
