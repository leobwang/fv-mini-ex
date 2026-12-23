# M253 · F_DUPFD: lowest free descriptor: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation for `requires` and for checks made before a loop (M037 R3, M250 R3), an early `return`
inside a loop (M250 R4), `Vec` and its view `v@`, `Option`, `Result` with the topic's `Errno` enum
(E143). From E025: a `&mut Vec` parameter with `old(v)` (its value at entry) and `final(v)` (its
value at the return), `v.set(i, x)` (which gives `v@ == old(v)@.update(i, x)` and requires
`i < v.len()`), and restating `v.len()` in a loop that sets `v` (E025 R2). **New here:** error
precedence frozen as a spec fn returning `Option<Errno>`, a search loop whose body may `set` the
table it scans and then `return`, the search invariant "every slot scanned so far is in use" and
what it proves at both exits, and restating a value read before the loop.

**The model** (frozen in the spec):

| Name | Meaning |
|---|---|
| `NOFILE` | 8: the number of descriptor slots. It plays Linux's `RLIMIT_NOFILE`; the table never grows |
| `fds[i]` | `Some(f)`: descriptor `i` refers to open file `f` (an index into the system file table). `None`: descriptor `i` is free |
| `oldfd`, `minfd` | user arguments of `fcntl(oldfd, F_DUPFD, minfd)`: any `usize` |
| `dupfd_err(t, oldfd, minfd)` | the error to report, in Linux's order: `EBADF` (9) when `oldfd` is not open; else `EINVAL` (22) when `minfd >= NOFILE`; else `EMFILE` (24) when every slot in `[minfd, NOFILE)` is in use; else `None` (success) |
| `Ok(fd)` | `fd` is the lowest free slot in `[minfd, NOFILE)`, and the new table is the old one with `fds[fd]` set to `fds[oldfd]` |

The new descriptor shares the old one's open file: both slots hold the same `f`. Linux also counts
references to the open file (`f_count`) and clears the close-on-exec flag; this model has neither.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M253` checks that.
To try a step of the exercise, edit a copy of `problem.rs` and run `tools/check-file <copy>`
(it prints every error in full; plain `./check` prints the last 25 lines and only the message and
location of each earlier error).

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause, `at this exit` at a `return`) | at that return the context does not imply that clause. A clause can fail at several returns; each is its own error | an invariant that carries the fact to that return (R2, R3, R4), or the missing test before it (R1) |
| a tree ending `e is EBADF ✘` (or another variant) under `r matches Err(e) ==> …` | that return reports the wrong error: the spec fn wanted the variant named there | put the tests in the spec fn's order (R1) |
| precondition not satisfied, pointing into `std_specs/vec.rs` (at `v[i]`) or `pervasive.rs` (at `v.set(i, x)`) | `i < v.len()` is not known there. Inside a loop that sets `v`, the length is forgotten | `v.len() == N` in the invariant (E025 R2) |
| invariant not satisfied before loop | the invariant is false at the start. For `for i in lo..hi` with `lo > hi` possible, `i == lo` is not known at entry | return early on the empty range first (W1) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant for `i + 1` | a missing companion invariant, such as `v@ == old(v)@` (R2, W1) |
| note: function body check (or while loop): not all errors may have been reported | Verus stopped listing failures for that function | fix the listed ones and rerun |
| note: recommendation not met, at `old(fds)[j]` in an invariant | `j < old(fds).len()` is not known inside the `forall`. Printed only beside a real error | nothing: fix the real error |

In the trees Verus writes `old(fds)` as `mut_ref_current(old(fds))`, `final(fds)` as
`mut_ref_future(old(fds))`, `v[k]` as `v.view().index(k)`, a named constant as `NOFILE()`, and
every by-value parameter as `old(…)`.

---

## Part 1 · `dupfd`

Statement: return the error `dupfd_err` names, leaving the table unchanged, or else install
`fds[oldfd]` in the lowest free slot `fd` in `[minfd, NOFILE)` and return `Ok(fd)`.

### Which error

**R1 · error precedence** changes the **goal list**. The errors are frozen as a spec fn returning
`Option<error>` (`bay_err` in the guide, `dupfd_err` in the exercise), and the `ensures`
`r matches Err(e) ==> err(…) == Some(e)` and `r is Ok ==> err(…) is None` are goals at every
return. Early returns in the spec fn's order prove them, because each `return Err(…)` knows that
the tests above it failed. Testing in another order returns the wrong error when two conditions
hold at once. Placeholders: the ticket `t: u16`, the bay `k: usize`, the guide's `BayErr`.

| Experiment | Verifier |
|---|---|
| off R1 `if t == 0 { return Err(BayErr::BadTicket); }` | ✗ postcondition `r is Ok ==> bay_err(t, k as int) is None` · ✗ postcondition `r matches Err(e) ==> bay_err(t, k as int) == Some(e)` |
| probe `if k >= BAYS { return Err(BayErr::NoSuchBay); }` | ✗ postcondition `r matches Err(e) ==> bay_err(t, k as int) == Some(e)` · ✘ `e is BadTicket` |

Without the step, `t == 0` with `k < BAYS` reaches `Ok(())`, and `t == 0` with `k >= BAYS` gets
`NoSuchBay`: one error at each of those returns. The probe (tried with the step in place) tests the
bay first, so `t == 0` with `k >= BAYS` gets the wrong error.

### Scanning a table the body may change

**R2 · a loop whose body may call `v.set(…)`** changes the **context**: `v` is a variable the loop
modifies, even when the `set` is followed at once by a `return`. Inside the loop the verifier knows
nothing about `v` except what the invariant says. The length line `v.len() == N` is E025's (R2
there) and makes the read and the `set` legal. New here is `v@ == old(v)@`: the scan itself changes
nothing, which the return after the loop needs (and, in the exercise, the `update` clause and
`dupfd_err(…) is None` at the return inside it). Placeholders: `bays: &mut Vec<Option<u16>>` with
`BAYS` entries, the ticket `t`.

| Experiment | Verifier |
|---|---|
| off R2 `bays@ == old(bays)@,` | ✗ postcondition `!found ==> final(bays)@ == old(bays)@` |

### The lowest free slot

**R3 · the search invariant `forall|j: int| 0 <= j < i ==> v[j] is Some`** ("every slot scanned so
far is in use") changes the **goal list**. At the `return` of the first free slot `i` it gives "`i`
is the lowest free slot". After the loop it holds at `i = v.len()`, which says no slot is free, so
the "not found" result is proved, not just claimed. Placeholders: `bays: &Vec<Option<u16>>`, the
result `r: Option<usize>`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|j: int\| 0 <= j < i ==> bays[j] is Some,` | ✗ postcondition `r matches Some(k) ==> forall\|j: int\| 0 <= j < k ==> bays[j] is Some` · ✗ postcondition `r is None ==> forall\|j: int\| 0 <= j < bays.len() ==> bays[j] is Some` · ✘ `old(bays).view().index(j) is Some` |
| probe `assert(bays[i as int] is None);` | ✓ known |

The first failure is at `return Some(i);`, the second at the final `None`. The clause
`bays[k] is None` here, and in the exercise the part of `r is Ok ==> dupfd_err(…) is None` that
asks for some free slot in `[minfd, NOFILE)`, need no search invariant: the test
`fds[i].is_none()` mentions slot `i`, which is the witness for "some slot is free". That clause
still needs R2's `fds@ == old(fds)@` (the test reads `fds`, the clause reads `old(fds)`) and R4's
restated fact (it also asks whether `oldfd` is open).

### A value read before the loop

**R4 · a value read before a loop** changes the **context** only up to the loop. `let x = v[k];`
gives `x == v[k]`, a fact from before the loop, so loop isolation drops it inside. Where a `return`
inside the loop needs it, restate it in the invariant, together with the bound on `k`. After the
loop the fact is known again, so a return there needs nothing. Placeholders: `v: &Vec<u16>`, the
index `k` with `k < v.len()`, the value `x`.

| Experiment | Verifier |
|---|---|
| off R4 `x == v[k as int],` | ✗ postcondition `v[r as int] == v[k as int]` · ✘ `old(v).view().index(r) == old(v).view().index(old(k))` |

The failure is at `return i;` only. In the exercise the value is the file `f` that `fds[oldfd]`
holds, needed at `return Ok(i)` by the `update` clause and by `dupfd_err(…) is None` (which asks
again whether `oldfd` is open).

### Worked combination

**W1 · R2 + R3 on a range that starts at `from`:** a tow truck clears the first **taken** bay at
or after bay `from` and returns it, or returns `None` when every bay from there on is free. The
search runs the other way round from R3 (its invariant says the scanned bays are free, `is None`)
and it writes `None`, but the shape is the one the exercise needs: the invariant's range starts at
`from`, not 0, and the empty range `from >= BAYS` is returned first, because `for i in from..BAYS`
with `from > BAYS` does not start at `i == from`, so the search invariant cannot be proved before
the loop. Placeholders: `bays: &mut Vec<Option<u16>>`, the start bay `from: usize`.

| Experiment | Verifier |
|---|---|
| off W1 `if from >= BAYS { return None; }` | ✗ invariant on entry `forall\|j: int\| from <= j < i ==> old(bays)[j] is None` |
| off W1 `bays@ == old(bays)@,` | ✗ postcondition `r matches Some(k) ==> from <= k < BAYS && old(bays)[k as int] is Some` · ✗ invariant maintained `forall\|j: int\| from <= j < i ==> old(bays)[j] is None` · ✗ postcondition `r is None ==> final(bays)@ == old(bays)@` · ✘ `(mut_ref_current(old(bays))).view().index(k) is Some` · ✘ `(mut_ref_future(old(bays))).view() =~= (mut_ref_current(old(bays))).view().update(k, None)` |
| off W1 `forall\|j: int\| from <= j < i ==> old(bays)[j] is None,` | ✗ postcondition `r is None ==> forall\|j: int\| from <= j < BAYS ==> old(bays)[j] is None` · ✘ `(mut_ref_current(old(bays))).view().index(j) is None` |

Without `bays@ == old(bays)@` the loop forgets what the table held, so a slot read as `Some` in
the body says nothing about `old(bays)`, and neither does the table after `set`. W1 has no
"lowest" clause; R3 shows where that comes from.

The exercise combines these: R1's errors in front (`EBADF`, then `EINVAL`; the `EINVAL` test also
plays W1's empty-range return), W1's loop turned back to R3's test (look for a free slot, so the
invariant says the scanned slots are in use, from `minfd` on), R3's lowest-free clause at the
return, and R4's restated value: the file `f` read from `fds[oldfd]` before the loop is the one
installed.

## Traps

- **The order of the errors is part of the spec** (R1). `oldfd` bad and `minfd >= NOFILE` at once
  must give `EBADF`, as Linux's `fcntl` looks the descriptor up before `f_dupfd` checks `minfd`.
- **`fds.set` inside the loop makes `fds` a loop-modified variable** (R2). Keep `fds.len() == NOFILE`
  (E025) and `fds@ == old(fds)@` (R2) in the invariant, even though the `set` is followed by `return`.
- **The file read before the loop is forgotten inside it** (R4). Restate
  `oldfd < NOFILE && old(fds)[oldfd as int] == Some(f)`; without the bound on `oldfd`, the slot
  `old(fds)[oldfd]` is an arbitrary value and `dupfd_err(…) is None` fails at `return Ok(i)`.
- **Any free slot is not enough.** The lowest-free clause rules out returning, say, the last free
  slot, and the EMFILE case needs every slot in `[minfd, NOFILE)` in use. Both come from R3's
  invariant, started at `minfd` as in W1, not at 0.
- **Without the `EINVAL` test the loop range can be empty and reversed** (W1): `for i in
  minfd..NOFILE` with `minfd > NOFILE` gives "invariant not satisfied before loop".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| change one slot of a `&mut Vec` | `v.set(i, x);` gives `v@ == old(v)@.update(i, x)` | E025 |
| state "the table is unchanged" | `final(v)@ == old(v)@` | E025 |
| report errors in a frozen order | early `return Err(…)` in the spec fn's order | R1 |
| a loop whose body may `set` the table | `invariant v.len() == N, v@ == old(v)@` | R2 |
| lowest free slot, and "none free" after the loop | `invariant forall\|j: int\| lo <= j < i ==> v[j] is Some` | R3, W1 |
| a value read before the loop, used at a return inside it | restate `x == v[k as int]` (and `k < v.len()`) in the invariant | R4 |
| `for i in lo..hi` when `lo > hi` is possible | `if lo >= hi { return …; }` first | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
