# M149 · Slotted page insert: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, sequences
and slices `s[..k]`, datatypes with discriminators (`x.Live?`). **New here:** the slotted page
(slot directory, records growing down, RowIds as slot numbers), a search loop for the first hit,
sequence update versus append, and building a sequence from slices, which also tells the verifier
which cells did not change (the frame).

**The slotted page.** A page is `PageSize = 32` cells. The slot directory `slots` grows up from cell
0 and costs 2 cells per entry; records grow down from cell 32, and `free` is the lowest cell in use
by a record, so the record area is `[free, 32)` and the free space is `[2 * |slots|, free)`. A RowId
is a slot number, and the entries of deleted records stay in the directory, so the numbers of the
other slots never shift. A `Dead` entry is an *unused* one: its record was deleted and nothing (no
index, no other row) refers to its slot number any more, so it may be handed out again. PostgreSQL
works this way: it reuses a line pointer only once it is `LP_UNUSED`, after VACUUM has removed the
index entries that pointed to it. Insert reuses the first `Dead` entry or appends a new entry, and
places the record just below `free`. In the model the directory is the separate sequence `slots`:
the cells `data[0 .. 2 * |slots|)` only count its size.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M149` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that return does not imply that `ensures` | an invariant or `assert` that supplies the missing fact |
| index out of range (in an invariant) | the invariant reads `s[k]` for `k < i`, and `i <= \|s\|` is not known | the bound invariant (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| value does not satisfy the subset constraints of 'nat' | an `int` that may be negative is stored into a `nat` field, e.g. `Live(p.free - \|rec\|, …)` before the fit check | build the slot after the check, which shows `\|rec\| <= p.free` |
| return statement is not allowed in this context (because it is guarded by a specification-only expression) | code branches on a ghost predicate such as `PageOk` | test only compiled values (`\|p.slots\|`, `p.free`, `i`) |

---

## Part 1 · `Insert`

Statement: find the slot entry the record goes to, the first `Dead` one or a new one at the end
(`slot`). Decide in code whether the record fits: the directory after the insert (2 cells per entry)
plus the record must fit below the old free pointer, in the cells `[0, p.free)` (not in the free
space `[2 * |p.slots|, p.free)`: the directory is already counted). If not, return `p` unchanged
with `ok` false. If so, write the record into the cells `[p.free - |rec|, p.free)`, point the entry
at them, and lower `free` to the record's first cell. Every other cell and every other entry stays
as it was, and every old live slot still reads the same record. `PageOk` and `Read` are ghost:
specs, invariants and asserts may use them, code may not.

### Finding the entry

**R1 · `while i < |s| && s[i].Taken?` with `invariant i <= |s|`** changes the **goal list**. The
guard is read left to right, so `s[i]` is evaluated only when `i < |s|`, and inside the body both
halves are known. After the loop the verifier knows the invariants and the negated guard,
`i >= |s| || !s[i].Taken?`, and nothing else about `i`. A bound that comes from the guard is never
inferred, so `i <= |s|` must be an invariant. Every value is built by one constructor, so
`!s[i].Taken?` is `s[i].Open?` (in the exercise: not `Live?` is `Dead?`). Placeholders:
`s: seq<Seat>`, `Seat = Taken(guest: int) | Open`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant i <= \|s\|` | ✗ postcondition `ensures i <= \|s\|` |
| probe `assert s[i].Taken?;` | ✓ known |
| probe `assert i == \|s\| \|\| !s[i].Taken?;` | ✓ known |

**R2 · `invariant forall k :: 0 <= k < i ==> Q(a[k])`** changes the **goal list**. It records
that every element the search passed failed the test: it holds at `i = 0` (nothing passed), and
one pass keeps it, because the guard said `a[i]` failed. It is the only way the code after the
loop knows that `i` is the *first* hit. It reads `a[k]` for `k < i`, so it needs the bound
invariant too (W1 shows the error without it). Placeholders: `a: seq<int>`, `x: int`, the test
`a[k] != x`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall k :: 0 <= k < i ==> a[k] != x` | ✗ postcondition `ensures forall k :: 0 <= k < i ==> a[k] != x` |

### Building the new page

**R3 · `s[j := v]` and `s + [v]`** change the **context**, with no step. An update keeps the
length, has `v` at `j` and every other element unchanged; an append adds `v` at the end and keeps
`s` as its prefix. Chosen by `if j < |s| then … else …`, each case is known under its condition,
so the facts that hold in both cases (`t[j] == v`, the others unchanged) are known outright, and
the length only per case. Placeholders: `s: seq<Seat>`, `j: nat` with `j <= |s|`, `g: int`.

| Experiment | Verifier |
|---|---|
| probe `assert \|t\| == (if j < \|s\| then \|s\| else \|s\| + 1);` | ✓ known |
| probe `assert t[j] == Taken(g);` | ✓ known |
| probe `assert forall k :: 0 <= k < \|s\| && k != j ==> t[k] == s[k];` | ✓ known |
| probe `assert \|t\| == \|s\| + 1;` | ✗ unknown |

**R4 · slice assembly `d[..a] + r + d[b..]`** (with `a + |r| == b`) changes the **context**: the
result is `d` with the cells `a .. b - 1` replaced by `r`. Its length, the new cells and the
untouched cells (below `a`, and from `b` on) are known with no step: that is the frame, which cells
kept their value. So is every slice lying in the untouched part, cell by cell. The replaced cells
are, of course, not known to equal `d`'s. In the exercise `a` is the record's first cell `p.free -
|rec|` and `b` is `p.free`: the frame `ensures` (no cell outside `[p'.free, p.free)` changes) needs
no step, and since every old live record lies at or above `p.free`, neither do the old slots' reads.
That is why old RowIds stay valid. Placeholders: `d r: seq<int>`, `b: nat` with `|r| <= b <= |d|`,
`a = b - |r|`.

| Experiment | Verifier |
|---|---|
| probe `assert \|t\| == \|d\|;` | ✓ known |
| probe `assert t[a..b] == r;` | ✓ known |
| probe `assert forall k :: 0 <= k < a ==> t[k] == d[k];` | ✓ known |
| probe `assert forall k :: b <= k < \|d\| ==> t[k] == d[k];` | ✓ known |
| probe `assert t[b..] == d[b..];` | ✓ known |
| probe `assert forall x, y :: b <= x <= y <= \|d\| ==> t[x..y] == d[x..y];` | ✓ known |
| probe `assert forall k :: a <= k < b ==> t[k] == d[k];` | ✗ unknown |

### Worked combination

**W1 · R1 + R2:** the first `Open` seat, or `|s|` if every seat is taken. The bound (R1) gives the
first `ensures` and makes the second invariant well-formed; the second invariant (R2) gives the
second `ensures`; the negated guard gives the third. This is step 1–2 of the skeleton, on seats
instead of slot entries.

| Experiment | Verifier |
|---|---|
| off W1 `invariant i <= \|s\|` | ✗ postcondition `ensures i <= \|s\|` · ✗ index `invariant forall k :: 0 <= k < i ==> s[k].Taken?` |
| off W1 `invariant forall k :: 0 <= k < i ==> s[k].Taken?` | ✗ postcondition `ensures forall k :: 0 <= k < i ==> s[k].Taken?` |

## Traps

- **The directory grows too.** A new entry costs 2 cells, a reused `Dead` entry none. Reserving 2
  cells even when you reuse an entry, or none when you append, fails `ok <==> …`: the first
  rejects a record that fits, the second accepts one that overlaps the directory.
- **The first `Dead` entry, not always a new one.** Always appending (`slot := |p.slots|`) fails
  "every entry before `slot` is `Live`", since a `Dead` entry may exist. Searching but then
  appending anyway fails `PageOk` (the directory can outgrow `free`) and the entry count. The
  search loop needs both invariants (R1, R2).
- **Build the slot after the fit check.** `Live(p.free - |rec|, |rec|)` before the check gives
  "value does not satisfy the subset constraints of 'nat'": `off` is a `nat`, and only the check
  shows `|rec| <= p.free`.
- **`PageOk` and `Read` are ghost.** Branching on `PageOk(p)` in code is rejected before
  verification ("return statement is not allowed in this context (because it is guarded by a
  specification-only expression)"). Everything the code needs is in `p.slots`, `p.free` and `i`.
- **Only the record's cells change.** The frame `ensures` fixes every cell outside
  `[p'.free, p.free)`: zeroing the free space or the bytes of dead records
  (`seq(start, _ => 0) + rec + p.data[p.free..]`) fails it. Keep `p.data[..start]`.
- **A refused insert changes nothing.** `!ok ==> p' == p`: return `p` itself. `return p, slot,
  false;` assigns the three out-parameters in order and ends the method.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| scan until the first entry that fails a test | `while i < \|s\| && s[i].Live? { i := i + 1; }` | R1 |
| keep the index in range after the loop | `invariant i <= \|s\|` | R1 |
| "every entry passed so far failed the test" | `invariant forall k :: 0 <= k < i ==> s[k].Live?` | R2 |
| after the loop: no hit, or a hit at `i` | the negated guard: `i == \|s\| \|\| !s[i].Live?` | R1 |
| replace entry `j` or add one at the end | `if j < \|s\| then s[j := v] else s + [v]` | R3 |
| overwrite cells `a .. b - 1` of `d` with `r` | `d[..a] + r + d[b..]` with `a + \|r\| == b` | R4 |
| which cells did not change | known after `d[..a] + r + d[b..]`: `forall k :: 0 <= k < a ==> t[k] == d[k]`, and from `b` on | R4 |
| directory size after an insert | `2 * \|slots\|` if reusing, `2 * (\|slots\| + 1)` if appending | |
| leave early with several results | `return p, slot, false;` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
