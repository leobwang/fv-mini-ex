# M150 · Slotted page compaction keeps RowIds stable: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, sequences
and slices, datatypes, lemmas; and the slotted page of the insert problem (M149): slot directory,
`Live`/`Dead` entries, records growing down from cell 32, and slice assembly
`d[..a] + r + d[b..]`, which leaves every cell outside `[a, b)` alone with no step. **New here:**
compaction, a ghost sum that recurses on an index, a lemma by induction that counts up (with
`decreases`), calling that lemma inside a loop, and the order of invariants when one of them
applies a function with a `requires`.

**Compaction.** Deleting a record turns its slot entry `Dead` and leaves a hole among the records.
After a few deletes the free space is cut into pieces, and a record that would fit in their sum
fits in none of them. Compaction moves the live records together against the end of the page, so
all free space is one block again, `[2 * |slots|, free)`. It must not renumber the slots: a slot
number is a RowId, and indexes elsewhere point at it. Only the offsets inside the directory change.
That is the point of the slot indirection: an index stores "slot 3 of this page", never "cell 17".
PostgreSQL does this in `PageRepairFragmentation`, during pruning and VACUUM: it moves tuples and
rewrites the line pointers' offsets, and the item numbers, which make up the tuple ids (`ctid`),
stay as they were. In this exercise the layout is fixed: live records in slot order, the first
live record ends at cell 32, so live slot `i` starts at `32 - LiveBytes(p.slots, i + 1)`.
`LiveBytes(s, n)` is the total length of the live entries among `s[0..n)`. For a valid page it is
at most `32 - free` (the records are disjoint and lie in `[free, 32)`); proving that is a counting
argument, so the problem gives it as a second `requires`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M150` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that return does not imply that `ensures` | the invariant that carries it through the loop, or a lemma call |
| this invariant could not be proved to be maintained by the loop | invariants + guard, then one pass, do not give the invariant again | another invariant, or a lemma call in the body (R3) |
| function precondition could not be proved (+ related location: a `requires`) | an invariant or `ensures` applies `Read` or `LiveBytes` where its `requires` is not known | put the invariant that supplies it ABOVE (R4), or the bound `i <= \|p.slots\|` |
| upper bound below lower bound or above length of sequence | a slice `d[..start]` where `0 <= start <= \|d\|` is not known | the fact that keeps `start >= 0`: here the lemma call (R3) |
| destructor 'off' can only be applied to datatype values constructed by 'Live' | `p'.slots[k].off` where `p'.slots[k].Live?` is not known | the invariant that the new entries are `Live` exactly where the old ones were |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure | `decreases \|s\| - k` (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Compact`

Statement: return a page `p'` with as many entries as `p`, `Dead` exactly where `p` has `Dead`, and
every live record copied so that live slot `i` starts at `32 - LiveBytes(p.slots, i + 1)` and keeps
its length; `p'.free` is `32 - LiveBytes(p.slots, |p.slots|)`. `p'` is a valid page and every live
slot reads the same record as before. The plan: start from an empty page and re-insert slot after
slot, as the insert problem did, so the page built so far is valid after every pass.

### Sums and their bounds

**R1 · a ghost sum that recurses on an index** changes the **context**, with no step. `Used(ws, n)`
is defined from `Used(ws, n - 1)`, so wherever `Used(ws, i + 1)` appears the verifier unfolds it
one level: `Used(ws, i) + ws[i]`. That is all the loop needs to keep `f == 32 - Used(ws, i)` (in the
exercise, `p'.free == PageSize - LiveBytes(p.slots, i)`) after one more book. It does not relate
`Used(ws, i)` to the total `Used(ws, |ws|)`, which is many unfoldings away. (A sum that recurses on a
slice, `Sum(s[..|s| - 1])`, needs an extensionality `assert` per unfolding; the index form does not.)
Placeholders: `ws: seq<nat>`, `i < |ws|`.

| Experiment | Verifier |
|---|---|
| probe `assert Used(ws, i + 1) == Used(ws, i) + ws[i];` | ✓ known |
| probe `assert Used(ws, i) <= Used(ws, i + 1);` | ✓ known |
| probe `assert Used(ws, i) <= Used(ws, \|ws\|);` | ✗ unknown |

**R2 · a lemma by induction counting up, `decreases |ws| - k`** changes the **goal list**. To show
`Used(ws, k) <= Used(ws, |ws|)`, step from `k` to `k + 1` until `k == |ws|`. Dafny's automatic
induction only steps a parameter down, so the body does the step: the recursive call at `k + 1` is
the induction hypothesis, and with R1 one unfolding of `Used(ws, k + 1)` closes the goal. The
default termination measure is the parameters in order, which grows with `k`; `decreases |ws| - k`
is the measure that shrinks. Placeholders: `ws: seq<nat>`, `k <= |ws|`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases \|ws\| - k` | ✗ termination `R2_prefix_le(ws, k + 1);` |
| off R2 `R2_prefix_le(ws, k + 1);` | ✗ postcondition `ensures Used(ws, k) <= Used(ws, \|ws\|)` |

**R3 · a lemma call in a loop body** changes the **context**: from that line on, the lemma's
`ensures` at the arguments given are known. The invariants know `f == 32 - Used(ws, i)` and
`0 <= f`, but nothing about `Used(ws, i + 1)`. Calling the lemma at `i + 1` gives
`Used(ws, i + 1) <= Used(ws, |ws|) <= 32`, so `f` stays `>= 0` after it drops by the next width. In
the exercise the same call, at `i + 1` for `p.slots`, with the second `requires`, shows that the new
free pointer stays at or above `p.free`, so above the directory: that is PageOk's
`2 * |slots| <= free`, and it keeps the slice `p'.data[..start]` in range. Placeholders:
`ws: seq<nat>`, `Used(ws, |ws|) <= 32`.

| Experiment | Verifier |
|---|---|
| probe `assert Used(ws, i + 1) <= 32;` | ✗ unknown |
| off R3 `R2_prefix_le(ws, i + 1);` | ✗ invariant maintained `invariant 0 <= f` |

### The page built so far

**R4 · a validity invariant above the invariant that needs it** changes the **goal list**. An
invariant that applies a function with a `requires` (`Fourth(q)` needs `Tall(q)`; in the exercise
`Read(p', k)` needs `PageOk(p')`) is well-formed only if that `requires` is known wherever the
invariant is assumed, and that knowledge comes from the invariants written above it. So
`invariant Tall(q)` comes first. Without it the verifier reports the precondition on the next
invariant, and it also loses what the predicate carried (here the length, so `q[3]` after an
append). In the exercise `PageOk(p')` is also what makes the Read invariant cheap: every record
placed so far lies at or above the old `p'.free`, the next record goes below it, and slice assembly
leaves those cells alone. Placeholders: `q: seq<int>`, `Tall(q) = |q| >= 4`, `Fourth(q) = q[3]`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant Tall(q)` | ✗ precondition `invariant Fourth(q) == 7` · ✗ invariant maintained `invariant Fourth(q) == 7` · ✗ postcondition `ensures Tall(q) && Fourth(q) == 7` |

**R5 · `match b { case Shelved(at, w) => … case Lent => … }` and `b.(w := v)`** change the
**context**, with no step. Inside a case, `b` equals that constructor applied to the names it binds,
so they are `b`'s fields; in the other case those fields do not exist. An update `b.(w := v)` has
`v` in field `w` and every other field of `b`. In the exercise, `match p.slots[i]` binds `off` and
`len` for the copy, and `p'.(slots := p'.slots + [Dead])` changes the directory and nothing else.
Placeholders: `datatype Book = Shelved(at: nat, w: nat) | Lent`.

| Experiment | Verifier |
|---|---|
| probe `assert b == Shelved(at, w);` | ✓ known |
| probe `assert b.w == w;` | ✓ known |
| probe `assert r.at == b.at;` | ✓ known |
| probe `assert b.w == 0;` | ✗ unknown (rejected: destructor 'w' can only be applied to datatype values constructed by 'Shelved') |

### Worked combination

**W1 · R1 + R2 + R3:** pack books against the right end of a 32-cell shelf, in order, recording
each book's first cell. The positions follow the same rule as the exercise's offsets
(`pos[k] == 32 - Used(ws, k + 1)`), the room `f` follows R1, and the lemma call (R3) keeps `f >= 0`.
"Every book placed so far lies at or above `f`" is the shelf's version of PageOk's record area: it
holds for the new book (it starts at the new `f`) and for the old ones (they were above the old,
larger `f`).

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall k :: 0 <= k < i ==> f <= pos[k]` | ✗ postcondition `ensures forall k :: 0 <= k < \|ws\| ==> pos[k] == 32 - Used(ws, k + 1) && f <= pos[k]` |
| off W1 `R2_prefix_le(ws, i + 1);` | ✗ invariant maintained `invariant f == 32 - Used(ws, i) && 0 <= f` |

## Traps

- **Slot numbers never change.** Compaction must not drop `Dead` entries or pack the directory:
  a slot number is a RowId. Appending nothing for a `Dead` entry breaks the invariant
  `|p'.slots| == i` ("could not be proved to be maintained by the loop"). Append `Dead` for a
  `Dead` entry.
- **Invariant order matters.** `Read(p', k)` requires `PageOk(p')`, and `LiveBytes(p.slots, i)`
  requires `i <= |p.slots|`: put those invariants first. Written below, the verifier reports
  "function precondition could not be proved" on the invariant that uses them.
- **The lemma is not optional.** Without `LiveBytes(s, k) <= LiveBytes(s, |s|)` at `i + 1`, the
  invariant `PageOk(p')` fails (related location `2 * |p.slots| <= p.free`) and the slice
  `p'.data[..start]` may be out of range. The second `requires` speaks only of the whole sum.
- **Upward induction needs `decreases`.** `PrefixLe(s, k + 1)` inside `PrefixLe(s, k)` grows a
  parameter; without `decreases |s| - k` it is "cannot prove termination".
- **The same entries `Dead`.** The placement invariant reads `p'.slots[k].off`, which exists only
  for `Live` entries: without the invariant that `p'.slots[k]` is `Dead` exactly when
  `p.slots[k]` is, Dafny reports "destructor 'off' can only be applied to datatype values
  constructed by 'Live'". The same gap hits the Read invariant, since `Read(p', k)` requires
  `p'.slots[k].Live?`: "function precondition could not be proved" (related location: Read's
  requires) and "could not be proved to be maintained by the loop" there, plus the postcondition
  error on the `Dead?` ensures. Four errors, one missing invariant.
- **Ghost stays ghost.** `LiveBytes`, `PageOk` and `Read` cannot appear in code: track the free
  pointer in `p'.free` and copy bytes with `p.data[off .. off + len]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a sum over the first `n` entries | `ghost function F(s, n) requires n <= \|s\| { if n == 0 then 0 else F(s, n - 1) + … }` | R1 |
| unfold it one step | nothing: `F(s, i + 1)` unfolds to `F(s, i) + …` by itself | R1 |
| a prefix sum is at most the whole | `lemma L(s, k) requires k <= \|s\| ensures F(s, k) <= F(s, \|s\|)` | R2 |
| induction that counts up | `decreases \|s\| - k` and `if k < \|s\| { L(s, k + 1); }` | R2 |
| use the lemma at the next index | `L(p.slots, i + 1);` first in the loop body | R3 |
| an invariant that applies `Read(p', k)` | `invariant PageOk(p')` written above it | R4 |
| bind a datatype's fields | `match x { case Live(off, len) => … case Dead => … }` | R5 |
| change one field of a datatype value | `p'.(slots := p'.slots + [Dead])` | R5 |
| put record `r` right below `f` | `d[..f - \|r\|] + r + d[f..]` (frame: cells outside are unchanged) | M149 R4 |
| loop invariants for "build the answer" | the `ensures` with the full length replaced by `i` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
