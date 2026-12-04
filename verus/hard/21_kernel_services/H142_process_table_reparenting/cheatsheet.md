# H142 · Process table: fork, exit, wait, reparent to init: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entries **W1**–**W2** are `w1_cap_booked` and `w2_first_no_show`. Toggle its step, save, and
watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation (M037 R3), `Vec` and its view `v@`, `push` and "every entry pushed so far is right"
(M037 R7), `Option`, `Result` with `ensures match r { … }` (E144), an enum, a struct, `spec fn`.
From M253: a `&mut` parameter with `old(v)`/`final(v)` and `v.set(i, x)`, a loop that modifies
a Vec (restate its length and what is unchanged), and the search invariant "every slot scanned
so far is in use". **New here:** `match` on an enum that has no exec `==`, struct update syntax,
a rewrite loop with a two-part invariant, a flag kept equal to an `exists` with its witness, and
an inductive invariant stronger than the safety property, found by counterexamples to
induction.

## The model

| Name | Meaning |
|---|---|
| `NPROC` | 8, the number of slots in the process table |
| pid | a process's number: its slot index, `0 <= pid < NPROC`. pid 0 is **init** |
| `IDLE` | `NPROC`, init's parent: a pid with no slot, standing for Linux's idle task (pid 0 in Linux, where init is pid 1). So init is nobody's child, not even its own |
| `procs[p].state` | `Free` (no process in slot p), `Running`, or `Zombie` (exited, not yet reaped by its parent) |
| `procs[p].parent` | the pid of p's parent; meaningless for a Free slot |
| `procs[p].code` | p's exit code, set by `exit`, returned by `wait` |
| `is_child(t, q, p)` | slot q of table `t` is in use (not Free) and its parent is p |
| `cur` | the calling process (Linux's `current`), Running by `requires` |
| `safety()` | NPROC slots; init Running; every zombie's parent is a pid < NPROC that is Running, so someone can still reap it |
| `inv()` | yours: kept by every operation, and implies `safety()` |
| **fork** | the child takes the lowest Free pid: Running, parent `cur`, code 0; `EAGAIN` (11) when no slot is free |
| **exit** | `cur != 0` becomes a Zombie with the code; every child of `cur` gets parent 0 (reparented to init) |
| **wait** | reap the lowest zombie child: `Ok(Some((pid, code)))`, the slot becomes Free; `Ok(None)` if `cur` has children but no zombie one (WNOHANG); `ECHILD` (10) if it has none, as for init in the table `new()` builds |

Linux does more: pids are allocated cyclically, a thread group shares a pid, a *subreaper*
(`PR_SET_CHILD_SUBREAPER`) can take orphans instead of init, and the parent is sent `SIGCHLD`.
None of that is modelled. A blocking `wait` would be a liveness property, so `wait` is WNOHANG
only.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H142` checks that.
To try a SKELETON checkpoint, copy `problem.rs` or `solution.rs` anywhere, change the copy, and
run `tools/check-file <copy>` (the same as `./check --scratch <copy>`; add `-v` to `./check` to see
every error and its whole tree).

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `final(self).inv()` | from `old(self).inv()` and the body, the verifier cannot prove your invariant afterwards | read the ✘ lines: they name the broken conjunct. Strengthen `inv` (R5) or fix the body |
| postcondition not satisfied on another `ensures` | what the verifier knows at that return does not imply the clause | an invariant of the helper's loop, or the step that sets the value |
| invariant not satisfied at end of loop body | the invariant at i, plus the body, does not give it at i + 1 | a missing invariant (R3's second part) or a witness (R4) |
| precondition not satisfied, pointing into `std_specs/vec.rs` | `v[i]` or `v.set(i, x)` with `i < v.len()` unknown | restate the length in the invariant (loop isolation) |
| precondition not satisfied at a call of your helper | the caller cannot prove the helper's `requires` | usually the length: put it in `inv` |
| Resource limit (rlimit) exceeded | the solver gave up, often on a matching loop: a trigger whose own body creates a new instance of it | put the trigger on a term the body does not create (see Traps) |
| note: recommendation not met | `procs[cur]` in a `requires` with no known length; only a warning | none (it goes away once `inv` gives the length) |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, a
constant as `NPROC()`, and a chained `0 <= q < NPROC` as `tmp%% <= tmp%% && tmp%% < tmp%%`. Inside
a `&mut self` method, `final(self)` is `mut_ref_future(old(self))` and `old(self)` is often
`mut_ref_current(old(self))`. `state != Free` is printed as `!(… .state is Free)`.

---

## Part 1 · `inv`

Statement: `inv` is yours. Every operation `requires old(self).inv()` and
`ensures final(self).inv(), final(self).safety()`, and `new()` ensures both. So every table a run
of `new`, `fork`, `exit`, `wait` reaches satisfies `safety()`. `safety()` alone is not enough: some
operation breaks it from a table that no run reaches.

### Counterexamples to induction

**R5 · an invariant stronger than the safety property** changes the **goal list**. With
`requires old(self).ok()` and `ensures final(self).ok()`, each operation must prove `ok` again
from `ok` alone, for every state `ok` allows, reachable or not. If `ok` is only the safety
property, the verifier fails on such an unreachable state, a *counterexample to induction*:
in the guide, `low == 100` and `high == 1`, which `fill` and `pour` never reach, since `fill`
starts with `low + high == 100` and `pour` keeps the sum. A conjunct that rules that state out
(the sum) makes `ok` inductive, and `safe` follows from it. When `ok` has several conjuncts, the
✘ lines under a failing `final(self).ok()` name the one that broke. Placeholders: `Tank` with
`low`, `high: u32`; `safe` is `low <= 100`.

| Experiment | Verifier |
|---|---|
| off R5 `&&& self.low + self.high <= 100` | ✗ postcondition `final(self).ok()` · ✗ postcondition `final(self).safe()` · ✘ `(mut_ref_future(old(self))).ok()` |

In the exercise, start with `inv` = `self.safety()`, fill the other bodies, and run. Only `exit`
fails, on `final(self).inv()` and `final(self).safety()`, with ✘ under the zombie rule: the
parent of the new zombie is not known to be Running. Which fact about the old table rules that
out? Then trigger the new conjunct on the parent field (Traps). Leave init out of it: init's
parent is `IDLE`, not a slot, so a conjunct over `0 <= q` fails on `new`'s `t.inv()` with ✘ on
`t.procs.view().index(q).parent < NPROC()`. Init needs no such rule, because it never exits.

## Part 2 · `new`

Statement: build the initial table: init Running with parent `IDLE` and code 0, every other slot
Free with parent 0 and code 0. It ensures `t.inv()` and `t.safety()`, so your `inv` must hold of this
table. No new entry: one push before a loop of pushes, with M037 R7's invariants (the count,
entry 0, every entry from 1 up to i). Without the entry-0 or the free-entries invariant the
verifier reports "postcondition not satisfied" on `t.inv()` and on `t.safety()`.

## Part 3 · `fork` and `find_free`

Statement: on `Ok(pid)`, `pid` was Free, every lower slot was in use, and the new table is the old
one with slot `pid` set to the child. On `Err(EAGAIN)`, every slot was in use and nothing
changed. `find_free` is M253's search loop; the only new construct is how to test a state.

### Telling enum variants apart

**R1 · `match r.kind { Kind::Vacant => …, _ => … }`** changes the **context**. The enum derives no
`PartialEq`, so exec code has no `==` on it and tells its variants apart with a `match`. Inside an
arm the verifier knows which variant it is; in a `_` arm it knows only that it is none of the
variants listed above it. In spec code (`ensures`, invariants, `assert`) `==` on an enum is
mathematical equality and needs nothing. Placeholders: `r: Room`, `Kind` = `Vacant | Booked |
Left`.

| Experiment | Verifier |
|---|---|
| probe `assert(r.kind == Kind::Vacant);` | ✓ known |
| probe `assert(r.kind != Kind::Vacant);` | ✓ known |
| probe `assert(r.kind == Kind::Booked);` | ✗ unknown |

The last probe is in the `_` arm: there `r.kind` may be `Booked` or `Left`, and the tree says so
(`!(r.kind is Left) ✘`).

## Part 4 · `exit` and `reparent`

Statement: `cur` (not init) becomes a Zombie with the exit code; every other slot keeps its state
and code; every child of `cur` gets parent 0 and every other slot keeps its parent. `reparent`
does the rewrite; `exit` then marks `cur`.

### One field changed

**R2 · `Room { host: 0, ..r }`** (struct update) changes the **context**: the new value has
`host` 0 and every other field of `r`. It means the same in exec code and in spec code, so an
`ensures` or an invariant can say "r with one field changed" in the words the code uses.
Placeholders: `r: Room`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.nights == r.nights);` | ✓ known |
| probe `assert(s == r);` | ✗ unknown |

### Rewriting a Vec in place

**R3 · a two-part invariant** changes the **goal list** of a loop that rewrites some entries of a
`&mut` Vec. The entries before `i` are done: `v[j]` is `old(v)[j]` rewritten when the condition
holds and `old(v)[j]` otherwise, which is the `ensures` with the bound replaced by `i`. The
entries from `i` on are still the old ones. The second part is what lets the body read `v[i]` as
the **old** entry `i`: a loop that modifies `v` forgets everything about `v` but its invariant
(M253). Placeholders: `v: &mut Vec<u32>` of `ROOMS` entries, the cap `CAP = 30`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|j: int\| 0 <= j < i ==> #[trigger] v[j] == if old(v)[j] > CAP { CAP } else { old(v)[j] },` | ✗ postcondition `final(v)[j] == if old(v)[j] > CAP { CAP } else { old(v)[j] }` · ✘ `(mut_ref_future(old(v))).view().index(j) == if` |
| off R3 `forall\|j: int\| i <= j < ROOMS ==> #[trigger] v[j] == old(v)[j],` | ✗ invariant maintained `0 <= j < i ==> #[trigger] v[j] == if old(v)[j] > CAP` |

**W1 · R1 + R2 + R3:** shorten every Booked stay longer than `CAP` to `CAP`, in place, on a
`Hotel`'s rooms. The loop reads room `i`, tests its kind with a match (R1), writes it back with
one field changed (R2), and keeps R3's two-part invariant, stated with the same struct update.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|j: int\| i <= j < ROOMS ==> #[trigger] self.rooms[j] == old(self).rooms[j],` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> #[trigger] self.rooms[j]` |

`reparent` is W1's loop with another condition (`is_child`) and another field (`parent`). In
`exit`, call it first, then read slot `cur` again. No run makes `cur` its own child (a new
process's parent is a Running process in another slot, and init's parent is `IDLE`), but `inv`
allows such a table, and there `reparent` changes `cur`'s parent.

## Part 5 · `wait` and `find_zombie_child`

Statement: `Ok(Some((pid, code)))`: `pid` is a zombie child of `cur`, the lowest one, `code` is
its exit code, and its slot becomes Free. `Ok(None)`: `cur` has a child and no zombie child.
`Err(ECHILD)`: `cur` has no child. In the last two the table is unchanged.

### A flag equal to an `exists`

**R4 · `found <==> exists|j: int| 0 <= j < i && P(j)`** changes the **goal list**. Where the
body sets `found = true`, the `exists` at `i + 1` needs a witness: a term `P(i)` that the
verifier can match. When `P` is a spec fn, nothing in the body mentions `P(i)` by itself;
`assert(P(i));` names it, and the `exists` follows. Where the flag stays false, the verifier
proves `!P(i)` from the test alone. Placeholders: `v: &Vec<Room>`, `P` = `too_long(v@, j)`, room
`j` Booked for more than `CAP` nights.

| Experiment | Verifier |
|---|---|
| off R4 `assert(too_long(v@, i as int));` | ✗ invariant maintained `found <==> exists\|j: int\| 0 <= j < i && too_long(v@, j)` |

**W2 · R1 + R4:** the lowest Left room with no nights, or `None` and whether some room stays too
long. One scan and a three-arm match (R1): `Booked` may set the flag (R4, with its witness), `Left`
with 0 nights returns at once. The early return needs the flag only up to `i`.

| Experiment | Verifier |
|---|---|
| off W2 `found <==> exists\|j: int\| 0 <= j < i && too_long(self.rooms@, j),` | ✗ postcondition `None => r.1 <==> exists\|j: int\| 0 <= j < ROOMS && too_long(self.rooms@, j),` · ✘ `r.1` |
| off W2 `assert(too_long(self.rooms@, i as int));` | ✗ invariant maintained `found <==> exists\|j: int\| 0 <= j < i && too_long(self.rooms@, j)` |

`find_zombie_child` is W2 with `is_child(self.procs@, q, cur)` as the flag's predicate, and one
more invariant: no slot before `i` is a zombie child (M253's search invariant). Then `wait`
matches on its result. That the freed zombie had no children in use, so that `inv` survives, is
your `inv`'s work, not the code's.

## Traps

- **`safety()` is not inductive.** A process keeps its parent when it exits, so whatever a
  zombie's parent must satisfy has to hold *before* exit, of the running process. Starting with
  `inv` = `self.safety()` shows exactly that, in `exit` only (R5).
- **The trigger of a "parent" forall.** `inv`'s conjunct reads `procs[procs[q].parent].state`.
  Triggered on `procs[q].state`, each instance creates a new state term at index
  `procs[q].parent`, which matches the trigger again: a *matching loop*. With the solution's
  other bodies it ends in "Resource limit (rlimit) exceeded" on `exit`. Trigger on
  `procs[q].parent`: the body creates no new parent term at another index. With no `#[trigger]`
  at all, Verus picks `procs[q].parent` itself and prints a note that it had low confidence.
- **Init is not its own child.** Its parent is `IDLE`, outside the table, so `wait(0)` on the
  table `new()` builds is `Err(ECHILD)`, as on Linux. That is also why `inv`'s parent rule must
  skip init.
- **Loop isolation forgets the length.** `find_free` and `find_zombie_child` take `&self` with
  `requires self.procs.len() == NPROC`, and the loop still needs it restated, or `self.procs[i]`
  is "precondition not satisfied" in `std_specs/vec.rs`.
- **A Free slot is not a child.** `is_child` requires the slot to be in use, so `reparent` must not
  touch a Free slot whose stale parent field happens to be `cur`. Rewriting every slot with
  `parent == cur` breaks the "done" invariant.
- **Read slot `cur` after `reparent`, not before.** A value read before the call is the old slot;
  if `cur` was its own child, its parent must become 0. No run reaches such a table, but `inv`
  allows it, and `exit` must be right for every table `inv` allows.
- **No exec `==` on `PState` or `Errno`.** Use `match`. In specs `==` is fine.
- **A postcondition clause fails once per exit.** `find_free` without its scanned invariant
  reports two errors, one at `return Some(i)` and one at `None`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| test an enum field in exec code | `match p.state { PState::Free => …, _ => … }` | R1 |
| a value with one field changed | `Proc { parent: 0, ..p }` (exec and spec) | R2 |
| write it back | `self.procs.set(i, Proc { parent: 0, ..p });` | M253 |
| rewrite loop: done part | `forall\|q: int\| 0 <= q < i ==> #[trigger] v[q] == if c(old[q]) { new(old[q]) } else { old[q] }` | R3 |
| rewrite loop: rest part | `forall\|q: int\| i <= q < N ==> #[trigger] v[q] == old[q]` | R3 |
| a flag that says "some j < i has P" | `invariant found <==> exists\|j: int\| 0 <= j < i && P(j)` | R4 |
| the witness when setting it | `assert(P(i)); found = true;` | R4 |
| lowest slot with a property | M253's search loop: `forall\|q: int\| 0 <= q < i ==> !P(q)` | M253 |
| an invariant the operations keep | `requires old(self).inv()`, `ensures final(self).inv()` | R5 |
| find what `inv` is missing | `inv = safety()`, run, read the ✘ lines of `final(self).inv()` | R5 |
| a "pointer" forall | trigger the pointer field: `#[trigger] t[q].parent`, never the field the body reads at `t[q].parent` | Traps |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
