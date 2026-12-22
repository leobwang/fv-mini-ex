# M236 · Exit reparents orphans to init: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method whose name starts with
**Rn** there (R1 is `R1_cell`, R2 `R2_clamp`, R3 `R3_last_write`, R4 `R4_table`, R5 `R5_count`,
W1 `W1_delete`).
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, arrays,
datatypes with update syntax `d.(f := v)`, ghost predicates. **New here:** an array of datatype
values rewritten in place under `modifies`, `old(a[k])` in loop invariants, the "untouched cells"
invariant, one special write placed after the loop, a predicate of the whole table `P(a[..])`
used in a `requires` and proved in an `ensures`, and a counter invariant `c == F(s, i)` over a
recursive ghost function `F`.

**Symbols.** The kernel's process table is an array of slots, and a process's **PID** (process
identifier) is its slot index. Linux's `exit` turns the process into a **zombie**: it keeps its
slot and its exit code until its parent reaps it with `wait`. Its children become **orphans**,
and the kernel gives them a new parent, the **init** process (Linux `forget_original_parent`).

| Name | Meaning |
|---|---|
| `procs: array<Slot>` | the slot table; slot `c` describes the process with PID `c` |
| `Free` | an unused slot |
| `Used(parent, status)` | a process: `parent` is its parent's PID, `status` is `Running` or `Zombie(code)` |
| `Zombie(code)` | exited with exit code `code`, not yet reaped |
| `INIT` | 1, the init process; it never exits, and it is the only used slot with no parent requirement |
| `IsChild(s, p)` | slot `s` is used and its parent is `p`. A compiled predicate, so code may call it |
| `procs[..]` | the table's contents as a `seq<Slot>`; `procs[..][k]` is `procs[k]` |
| `NoDangling(s)` | every used slot other than `INIT` has a parent that is in range, used, and not itself |
| `old(procs[k])` | slot `k` when `Exit` started |
| `CountChildren(s, p, n)` | how many of `s[0]`, …, `s[n-1]` hold a child of `p`; ghost (specs and invariants only) |
| `adopted` | `Exit`'s result: how many children of `p` were handed to `INIT` |

Exit is one atomic step under the kernel lock: no other process runs while it does. The subset
is exit and reparenting only: no subreapers (`PR_SET_CHILD_SUBREAPER`), no ptrace, no SIGCHLD.

`NoDangling` is weaker than a real process tree, a modeling simplification. It allows parent
cycles (a real tree has none), and it says nothing about `INIT`'s own `parent` field: in Linux
init's parent is the idle task, PID 0, which this table does not model. So a table where
`INIT`'s parent field is `p` is allowed, and `Exit` then sets it to `INIT`. That is an artifact
of the model, not kernel behaviour.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M236` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant, or the missing write |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | the "untouched cells" invariant (R2) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | move a write that comes before the loop to after it (R3) |
| source of datatype update must be constructed by 'Used' | `d.(f := v)` where `d.Used?` is not known | the invariant that says what the cell is (R2) |
| destructor 'parent' can only be applied to datatype values constructed by 'Used' | `s.parent` read where `s.Used?` is not known | test `s.Used? &&` first, or call `IsChild` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| variable 'adopted', which is subject to definite-assignment rules, might be uninitialized | the result is read before it was ever set | `adopted := 0;` before the loop |

---

## Part 1 · `Exit`

Statement: process `p` (not `INIT`, used and running) exits with exit code `code`. Every child of
`p` gets parent `INIT` and keeps its status. Then slot `p` becomes `Used(old parent, Zombie(code))`.
Every other slot is unchanged. `Exit` returns `adopted`, the number of children of `p` in the
table it started from. Two postconditions follow from the first two and the requires: no used
slot has parent `p` any more, and `NoDangling` still holds. The frame postcondition rules out
rewriting slots that are not children of `p`, and the zombie postcondition rules out freeing
slot `p` (a zombie keeps its slot until it is reaped).

### Writing a cell of an array of datatypes

**R1 · `modifies a`, `old(a[k])` and `a[i] := a[i].(f := v)`** change the **context**.
`modifies a` lets the method write `a`'s cells. `old(a[k])` is cell `k` when the method started:
the index `k` is read now, the cell then. After the update, cell `i` has the new field value and
its other fields, and every other cell is unchanged. `old` is allowed only in specs and ghost
code. Placeholders: `a: array<Page>`, `0 <= i < a.Length` with `a[i].Live?`.

| Experiment | Verifier |
|---|---|
| off R1 `a[i] := a[i].(retired := true);` | ✗ postcondition `ensures a[i].Live? && a[i].retired` |
| probe `assert a[i].up == old(a[i]).up;` | ✓ known |
| probe `assert forall k :: 0 <= k < a.Length && k != i ==> a[k] == old(a[k]);` | ✓ known |
| probe `assert a[i] == old(a[i]);` | ✗ unknown |

The last probe is unknown, not false: the page may already have been retired.

### The two invariants of an in-place loop

**R2 · visited cells and untouched cells** change the **goal list**. A loop that writes `a`
forgets every cell of `a` at the loop head. So it needs two invariants about `old(a[k])`: the
visited cells `0 <= k < i` are what the postcondition says (the postcondition with `i` for
`a.Length`), and the cells `i <= k < a.Length` are untouched, `a[k] == old(a[k])`. Without the
second, the body cannot relate `a[i]` to `old(a[i])`, and the first is "not maintained".
Placeholders: `a: array<Page>`, the rewrite "a negative view counter becomes 0".

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall k :: 0 <= k < i ==> if old(a[k]).Live? && old(a[k]).views < 0 then a[k] == old(a[k]).(views := 0) else a[k] == old(a[k])` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==>` |
| off R2 `invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> if old(a[k]).Live? && old(a[k]).views < 0` |

### One write after the loop

**R3 · a write after the loop** changes the **context**. After the loop the invariants hold at
`i = a.Length`, and the write then changes cell `d` only, so every other cell keeps what the
invariants say. Written *before* the loop, cell `d` no longer equals `old(a[d])`, and "untouched"
(which covers every `k`, `d` included) is false on entry. The probe is that broken alternative:
the same write, uncommented above the loop. Placeholders: `a: array<Page>`, a live page `d`, the
loop "un-retire every live page".

| Experiment | Verifier |
|---|---|
| probe `a[d] := a[d].(retired := true);` | ✗ invariant on entry `invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])` |
| off R3 `a[d] := a[d].(retired := true);` | ✗ postcondition `ensures a[d] == old(a[d]).(retired := true)` |

### A predicate of the whole table

**R4 · `P(a[..])` in a `requires`** changes the **context**. A predicate of the sequence `a[..]`
is a `forall` over its indices, and `a[..][k]` is `a[k]`, so it gives facts about single cells
with no step. In an `ensures` it works the other way: `P(a[..])` is proved from what is known
about the cells, again with no step. In the exercise, `NoDangling(procs[..])` at index `p` says
`p` is not its own parent, so the loop never rewrites slot `p`. Placeholders: `a: array<Page>`, a
live page `d`, `NoSelfLink(s)` = "no live page links to itself".

| Experiment | Verifier |
|---|---|
| off R4 `requires NoSelfLink(a[..])` | ✗ postcondition `ensures !LinksTo(a[d], d)` |
| probe `assert a[d].up != d;` | ✓ known |

### A counter invariant

**R5 · `c == F(s, i)` for a recursive ghost function `F`** changes the **goal list**. A loop
forgets `c` at the loop head, so an invariant must say what `c` has counted so far: `F` of the
first `i` cells. At `i = a.Length` it is the postcondition. The verifier unfolds `F(s, i + 1)` one
step, to `F(s, i)` plus cell `i`, with no lemma, so the body's `c := c + 1` keeps it. `F` is ghost:
code cannot call it, and a count computed another way (the size of a set) is not connected to
`F`, so the postcondition fails. In the exercise the counter is about `old(procs[..])`, since the
loop rewrites `procs` while it counts. Placeholders: `a: array<Page>`, `CountRetired(s, n)` = how
many of `s[0]`, …, `s[n-1]` are live and retired.

| Experiment | Verifier |
|---|---|
| off R5 `invariant c == CountRetired(a[..], i)` | ✗ postcondition `ensures c == CountRetired(a[..], a.Length)` |
| probe `assert CountRetired(a[..], i + 1) == CountRetired(a[..], i) + (if a[i].Live? && a[i].retired then 1 else 0);` | ✓ known |
| probe `c := \|set k \| 0 <= k < a.Length && a[k].Live? && a[k].retired\|;` | ✗ postcondition `ensures c == CountRetired(a[..], a.Length)` |

The first probe is the one-step unfolding the body relies on. The second is the broken
alternative, placed after the loop: the set's size is the right number, but nothing connects it
to `CountRetired`.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** delete wiki page `d`. Every page that linked up to `d` now links to
`d`'s own up page `g`, and then `d` becomes `Gone`. `g` is read into a local before the loop:
code cannot use `old`. The loop is R2's with an `if` around the write, and its first invariant is
the frame postcondition with `i` for `a.Length`, tested on `old(a[k])`. The loop leaves `d` alone
because `d` does not link to itself (R4), and `Linked(a[..])` afterwards needs no step: `g` is
in range and live by `Linked` at `d`, and `g != d`. W1 does not count; the exercise adds R5's
counter to the same loop.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall k :: 0 <= k < i ==> if LinksTo(old(a[k]), d) then a[k] == old(a[k]).(up := g) else a[k] == old(a[k])` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length && k != d ==>` |
| off W1 `invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> if LinksTo(old(a[k]), d)` |
| probe `assert Linked(a[..]);` | ✓ known |
| probe `assert a[d] == old(a[d]);` | ✓ known |
| off W1 `a[d] := Gone;` | ✗ postcondition `ensures a[d] == Gone` |

The two probes sit after the loop, before the last write: the table is still linked, and page
`d` is as it was.

## Traps

- **The zombie write goes after the loop.** Written first, slot `p` is no longer `old(procs[p])`,
  so the "untouched" invariant fails on entry (R3).
- **The "untouched cells" invariant.** Without
  `forall k :: i <= k < procs.Length ==> procs[k] == old(procs[k])` the "visited" invariant is
  "not maintained", even though the body is right (R2).
- **`old` is for specs only.** `procs[p] := Used(old(procs[p]).parent, Zombie(code));` is rejected
  before verification ("old expressions are allowed only in specification and ghost contexts").
  Testing `if IsChild(old(procs[i]), p)` makes the `if` ghost, so its write is rejected
  ("assignment to array element is not allowed in this context, because the statement is in a
  ghost context"). Test `procs[i]`: the "untouched" invariant says it equals `old(procs[i])`.
- **`procs[i].parent` needs `procs[i].Used?` first.** `if procs[i].parent == p` gives "destructor
  'parent' can only be applied to datatype values constructed by 'Used'". `IsChild` does the test.
- **No `k != p` in the loop.** `p` is not its own child: `NoDangling` says a used slot other than
  `INIT` is not its own parent (R4). Without that clause the spec would be contradictory for a
  table where `p` is its own parent.
- **`INIT`'s own parent may be `p`.** Then `INIT` is reparented to itself, which the spec allows
  (`NoDangling` does not constrain `INIT`; a modeling artifact, see *Symbols*). No special case
  is needed.
- **Count in `old(procs[..])`.** `invariant adopted == CountChildren(procs[..], p, i)` counts in
  the table the loop is rewriting: a reparented child no longer has parent `p`, so the invariant
  is "not maintained" and the result postcondition fails (R5).
- **`CountChildren` is ghost.** `adopted := CountChildren(procs[..], p, procs.Length);` is
  rejected before verification ("a call to a ghost function is allowed only in specification
  contexts"), and `adopted := |set k | 0 <= k < procs.Length && IsChild(procs[k], p)|;`
  computes the right number but is not connected to `CountChildren`, so the result
  postcondition fails. Count in the loop.
- **An aggregate `forall` statement does not replace the loop.**
  `forall i | 0 <= i < procs.Length && IsChild(procs[i], p) { procs[i] := procs[i].(parent := INIT); }`
  does all its writes at once, each reading the table as it was before the statement
  (ANNOTATION_EFFECTS, *Statements that add facts*), so it reparents correctly, but it cannot
  count: the `adopted` postcondition fails. A separate counting loop before it would verify,
  since a loop that does not write `procs` needs no "untouched" invariant. That is two passes
  where one does both, and the later scans of this topic (waitpid, PID allocation) stop early or
  carry state from slot to slot, which an aggregate statement cannot do. Write the one loop.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a slot as it was when the method started | `old(procs[k])` (specs and invariants only) | R1 |
| change one field of a cell | `procs[i] := procs[i].(parent := INIT);` | R1 |
| a loop that rewrites the table in place | `for i := 0 to procs.Length` + two invariants | R2 |
| "visited cells are done" | `invariant forall k :: 0 <= k < i ==> if C(old(procs[k])) then … else procs[k] == old(procs[k])` | R2 |
| "unvisited cells are untouched" | `invariant forall k :: i <= k < procs.Length ==> procs[k] == old(procs[k])` | R2 |
| count while rewriting | `adopted := adopted + 1;` + `invariant adopted == CountChildren(old(procs[..]), p, i)` | R5 |
| one special cell changes too | write it after the loop, not before | R3 |
| a fact about cell `p` from a whole-table `requires` | nothing: `P(procs[..])` gives it at `procs[p]` | R4 |
| a whole-table `ensures` | nothing, once the cell facts are known | R4, W1 |
| test a datatype field safely | `IsChild(procs[i], p)` or `procs[i].Used? && procs[i].parent == p` | |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
