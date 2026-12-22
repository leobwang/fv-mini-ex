# M237 · waitpid(-1, WNOHANG) on a slot table: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method whose name starts with
**Rn** there (R1 is `R1_result`, R2 `R2_first`, R3 `R3_flag`, R4 `R4_take`, W1 `W1_top`).
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, arrays,
datatypes and discriminators `d.C?`, ghost functions, `modifies` and `old`. The slot table of
M236. **New here:** a result datatype with one `ensures r.C? ==> …` per outcome, `return` from
inside a loop, a "none so far" invariant that gives both "the lowest" and "none at all", a
boolean flag invariant `b <==> exists …`, and a write followed by `return` inside a loop (the
loop does not forget the array).

**Symbols.** The kernel's process table is an array of slots, and a process's **PID** (process
identifier) is its slot index. A process that exits becomes a **zombie**: it keeps its slot and
its exit code until its parent **reaps** it with `wait`, which frees the slot and hands the exit
code to the parent. Linux's `waitpid(-1, &status, WNOHANG)` reaps any one zombie child (`-1`:
any child) and never sleeps (`WNOHANG`: "no hang"): with live children but no zombie it returns
0, and with no children at all it fails with the error code `ECHILD` ("no child processes").

| Name | Meaning |
|---|---|
| `procs: array<Slot>` | the slot table; slot `c` describes the process with PID `c` |
| `Free` | an unused slot |
| `Used(parent, status)` | a process: `parent` is its parent's PID, `status` is `Running` or `Zombie(code)` |
| `Zombie(code)` | exited with exit code `code`, not yet reaped |
| `INIT` | 1, the init process; it never exits, so it is never reaped |
| `IsChild(s, p)` | slot `s` is used and its parent is `p`. A compiled predicate, so code may call it |
| `procs[..]`, `old(procs[..])` | the table's contents as a `seq<Slot>`, now and when `WaitAny` started |
| `NoDangling(s)` | every used slot other than `INIT` has a parent that is in range, used, and not itself |
| `ZombiesChildless(s)` | no used slot other than `INIT` has a zombie parent: exit gave a zombie's children to `INIT` (M236) |
| `ZombieChildren(s, p)` | the set of PIDs `c` with `IsChild(s[c], p)` and a zombie status (E137); ghost |
| `WaitResult` | `Reaped(pid, code)` (Linux returns `pid`, `code` in `status`), `WouldBlock` (Linux returns 0), `NoChild` (`ECHILD`) |

`WaitAny` is one atomic step under the kernel lock: no other process runs while it does. The
subset is `waitpid(-1, …, WNOHANG)` only: no waiting on a process group (a `pid` argument of
`0` or below `-1`), no `WUNTRACED`/`WCONTINUED` (flags that also report stopped or resumed
children), no ptrace (a debugger attached to a process), no SIGCHLD (the signal that tells a
parent a child changed state). The caller `p` is a used, running slot, and `INIT` is running.
Linux reaps the first zombie on its own children list; this model pins the choice to the
lowest PID.

`NoDangling` and `ZombiesChildless` say nothing about `INIT`'s own `parent` field, a modeling
artifact: in Linux init's parent is the idle task, PID 0, which this table does not model.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors a broken alternative gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M237` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that return (or at the end of the method), what the verifier knows does not imply that `ensures` | an invariant that supplies the fact (R2, R3), or return a different outcome there (R1) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a stronger invariant, or the one that pins a variable it depends on |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values |
| index out of range | an index (here in an invariant) is not known to be in bounds | a bound invariant such as `-1 <= best < i` |
| destructor 'status' can only be applied to datatype values constructed by 'Used' | `s.status` read where `s.Used?` is not known, for example after `procs[i] := Free;` | read the field before the write; test `IsChild` (or `.Used?`) first |
| assignment to array element is not allowed in this context, because the statement is in a ghost context | an `if` whose test mentions `old(…)` or a ghost function is ghost, so it may not write or return | test the current cell: `procs[i]`, not `old(procs[i])` |
| return statement is not allowed in this context (because it is guarded by a specification-only expression) | the same, for a `return` under a ghost test | decide with compiled code (a flag, `IsChild`) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `WaitAny`

Statement: process `p` (used and running) calls `waitpid(-1, WNOHANG)`. Three outcomes, each
with its own postcondition, so exactly one is right for every table. `Reaped(c, code)`: `c` is
in `ZombieChildren(old(procs[..]), p)` and is its smallest member, old slot `c` was
`Used(p, Zombie(code))`, slot `c` is now `Free`, and every other slot is unchanged.
`WouldBlock`: some old slot holds a child of `p`, `ZombieChildren(old(procs[..]), p)` is empty,
and the table is unchanged. `NoChild`: no old slot holds a child of `p`, and the table is
unchanged. A constant answer fails: `WouldBlock` needs a child, `NoChild` needs none. The last
postcondition, `NoDangling` and `ZombiesChildless` afterwards, needs no step: the freed slot was a
zombie, so by `ZombiesChildless` no used slot had it as parent.

### One postcondition per outcome

**R1 · a result datatype with `ensures r.C? ==> …`** changes the **goal list**. At each `return`
only the clause of the constructor returned is a real goal: the others are vacuous, since their
`r.C?` is false. A field such as `r.at` may appear only behind its `r.Found?` guard. So each
outcome must be returned exactly when its clause holds, and a wrong outcome shows up as that
clause's postcondition error at the return. Placeholders: `a: array<Page>`, an index `i`,
`Look = Found(at) | Missing`.

| Experiment | Verifier |
|---|---|
| off R1 `if a[i].Live? { return Found(i); }` | ✗ postcondition `ensures r.Missing? ==> a[i] == Gone` |
| probe `r := Found(i);` | ✗ postcondition `ensures r.Found? ==> r.at == i && a[i].Live?` |

The probe is a broken alternative: placed last, it answers `Found` where the page is `Gone`.

### Returning from inside the loop

**R2 · `return` inside a loop, with a "none so far" invariant,** changes the **goal list**. At the
`return` every `ensures` is a goal (so, by R1, the returned outcome's clause is the real one), and
the invariant is not checked on that pass. The invariant
`forall k :: 0 <= k < i ==> !(match at k)` then gives two things with no step: at the return,
that `i` is the **lowest** match; after the loop (no return happened), at `i = a.Length`, that
nothing matches. Facts about a set comprehension, membership and being `{}`, follow member by
member from the facts about the cells, also with no step. Placeholders: `a: array<Page>`,
`RetiredPages(s)` = the set of numbers of live retired pages.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall k :: 0 <= k < i ==> !(a[k].Live? && a[k].retired)` | ✗ postcondition `ensures r.Found? ==> r.at in RetiredPages(a[..])` · ✗ postcondition `ensures r.Missing? ==> RetiredPages(a[..]) == {}` |
| probe `assert forall k :: 0 <= k < i ==> k !in RetiredPages(a[..]);` | ✓ known |
| probe `assert forall k :: 0 <= k < a.Length ==> !(a[k].Live? && a[k].retired);` | ✓ known |

The first probe sits just before the return: no smaller number is in the set. The second sits
after the loop: the invariant at `i = a.Length`.

### A flag that records "seen one"

**R3 · a flag invariant `b <==> exists k :: 0 <= k < i && P(k)`** changes the **goal list**. A
loop forgets `b` at the loop head, so the invariant says what `b` records: whether a match was
seen so far. Its two directions serve two different postconditions: `==>` gives the `exists`
when `b` is true (the verifier finds the witness itself, from the invariant at `i = a.Length`),
and `<==` gives the `forall` when `b` is false. Placeholders: `a: array<Page>`, "a live page
with more than 100 views".

| Experiment | Verifier |
|---|---|
| off R3 `invariant seen <==> exists k :: 0 <= k < i && a[k].Live? && a[k].views > 100` | ✗ postcondition `ensures seen ==> exists k :: 0 <= k < a.Length` · ✗ postcondition `ensures !seen ==> forall k :: 0 <= k < a.Length` |

With only one direction, only the other postcondition fails. In the exercise `hasChild` is this
flag: `WouldBlock` needs the `exists`, `NoChild` the `forall`.

### A write, then return

**R4 · a write followed by `return` inside a loop** changes the **context** less than you might
expect. A loop forgets the cells of an array only if some pass of the body can write it and
then go round again. A write on a path that leaves the loop (`return`, or `break`) does not
count, so at the loop head `a[..] == old(a[..])` is still known, with no invariant. Without the
`return`, the loop writes and goes on, and that fact is gone. Read a field you need *before*
overwriting the cell: code cannot use `old`, and a read after the write sees the new cell.
Placeholders: `a: array<Page>`, "reset the view counter of the first retired page and return its
old value `v`".

| Experiment | Verifier |
|---|---|
| probe `assert a[..] == old(a[..]);` | ✓ known |
| probe `v := a[i].views;` | ✗ postcondition `v == old(a[r.at]).views` |
| off R4 `return Found(i), v;` | ✗ postcondition `ensures r.Missing? ==> a[..] == old(a[..])` |

The first probe is at the top of the loop body: the table is known unchanged with no invariant.
The second is the broken alternative, placed after the write: `v` becomes the new count, 0. In
the exercise the same mistake is worse: after `procs[i] := Free;` the slot has no `status` at
all, so `procs[i].status.code` is rejected ("destructor 'status' can only be applied to datatype
values constructed by 'Used'").

### Worked combination

**W1 · R1 + R3, in a loop of another shape:** the live page with the most views (the lowest
number among equals), or `Missing` if no page is live. There is no early return: the answer so
far is carried from slot to slot in `best` and `top` (its view count), and decided after the
loop. `best == -1` is a flag in another form, "no live page seen yet" (R3), and each outcome has
its clause (R1). The exercise instead returns at its first match (R2, R4) and keeps a separate
flag.

| Experiment | Verifier |
|---|---|
| off W1 `invariant -1 <= best < i` | ✗ index `invariant best >= 0 ==> a[best].Live? && a[best].views == top` · ✗ postcondition `ensures r.Found? ==> (0 <= r.at < a.Length` |
| off W1 `invariant best == -1 <==> forall k :: 0 <= k < i ==> a[k] == Gone` | ✗ invariant maintained `invariant forall k :: 0 <= k < i && a[k].Live? ==> a[k].views <= top` · ✗ postcondition `ensures r.Missing? ==> forall k :: 0 <= k < a.Length ==> a[k] == Gone` |
| off W1 `invariant best >= 0 ==> a[best].Live? && a[best].views == top` | ✗ postcondition `ensures r.Found? ==> (0 <= r.at < a.Length && a[r.at].Live? &&` · ✗ postcondition `forall k :: 0 <= k < a.Length && a[k].Live? ==> a[k].views <= a[r.at].views)` |
| off W1 `invariant forall k :: 0 <= k < i && a[k].Live? ==> a[k].views <= top` | ✗ postcondition `forall k :: 0 <= k < a.Length && a[k].Live? ==> a[k].views <= a[r.at].views)` |
| probe `assert best == -1 ==> forall k :: 0 <= k < a.Length ==> a[k] == Gone;` | ✓ known |

The second row shows why the flag matters even for a fact that does not mention it: while
`best == -1`, `top` is meaningless, and only the flag says no earlier live page can beat the
first one found. The probe sits after the loop: the flag at `i = a.Length` is the `Missing`
postcondition.

## Traps

- **Returning `WouldBlock` at the first running child.** A zombie child may come later in the
  table, so the postcondition `ZombieChildren(old(procs[..]), p) == {}` fails at that return.
  Set `hasChild` and keep scanning; decide between `WouldBlock` and `NoChild` after the loop.
- **Read the exit code before freeing the slot.** `procs[i] := Free; return Reaped(i,
  procs[i].status.code);` is rejected: "destructor 'status' can only be applied to datatype
  values constructed by 'Used'" (R4). `var code := procs[i].status.code;` comes first.
- **`old` is for specs only.** Testing `if old(procs[i]).status.Zombie?` makes the `if` ghost, so
  its write and its `return` are rejected ("assignment to array element is not allowed in this
  context, because the statement is in a ghost context", "return statement is not allowed in
  this context"). The same happens with a ghost function in a test, such as
  `if ZombieChildren(procs[..], p) == {} { return NoChild; }`. Test the current slot: the loop
  never changes the table before it returns (R4), so `procs[i]` is `old(procs[i])`.
- **Test the constructor before the field.** `procs[i].status.Zombie? && IsChild(procs[i], p)`
  gives "destructor 'status' can only be applied to datatype values constructed by 'Used'".
  Put `IsChild` first.
- **The flag needs both directions.** `hasChild ==> exists …` alone leaves the `NoChild`
  postcondition (`forall c :: … ==> !IsChild(old(procs[c]), p)`) unproved, and `<==` alone the
  `WouldBlock` one (`exists c :: …`) (R3).
- **Scan upward.** `for i := procs.Length downto 0` finds the highest zombie child, not the
  lowest; with the solution's invariants it fails at once ("this loop invariant could not be
  proved on entry"), since the scanned part is no longer `0..i-1`.
- **No "unchanged" invariant is needed.** The loop's only write is followed by `return` (R4).
  Adding `invariant procs[..] == old(procs[..])` is harmless; it verifies too.
- **No special cases for `p` or `INIT`.** A zombie child of `p` is never `p` itself: for
  `p != INIT`, `NoDangling` says no process is its own parent; for `p == INIT`, whose `parent`
  field is unconstrained, `INIT` is running and so is not a zombie. `INIT` is never reaped for
  the same reason. The proof needs no step for either, and in fact uses neither `Running`
  requires: they describe a legal call (a live caller, a live init), and the solution still
  verifies with both deleted.
- **`NoDangling` and `ZombiesChildless` afterwards need no step.** Freeing slot `c` could leave
  a process with a dangling parent only if `c` had a child, and `ZombiesChildless` says a zombie
  has none.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a result with several outcomes | `datatype WaitResult = Reaped(pid: int, code: int) \| WouldBlock \| NoChild` | R1 |
| a postcondition for one outcome | `ensures r.Reaped? ==> (…)`; only that outcome's returns must prove it | R1 |
| stop at the first match | `if … { return Reaped(i, code); }` inside the loop | R2 |
| "nothing matched below i" | `invariant forall k :: 0 <= k < i && … ==> …` | R2 |
| the lowest match, an empty comprehension | nothing more: they follow from the "nothing below i" invariant | R2 |
| remember "seen one" | `hasChild := true;` + `invariant hasChild <==> exists k :: 0 <= k < i && …` | R3 |
| a write, then return, in a loop | no "unchanged" invariant: the loop still knows `procs[..] == old(procs[..])` | R4 |
| a field of a cell you are about to overwrite | `var code := procs[i].status.code;` before `procs[i] := Free;` | R4 |
| carry the best so far across slots | `var best, top := -1, 0;` + a bound, a flag and a "best so far" invariant | W1 |
| test a datatype field safely | `IsChild(procs[i], p)` before `procs[i].status` | |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
