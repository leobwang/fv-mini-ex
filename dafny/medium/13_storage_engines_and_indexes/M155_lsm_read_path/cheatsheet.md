# M155 · LSM read path: newest run wins: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there
(R2 is the lemmas `FirstAt` and `AllSmall`). Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `while` loops with invariants,
sequences and slices `s[i..]`, datatypes with `match`, maps with `k in m` and `m[k]` (E113 reads one
key through a memtable). **New here:** the LSM read path over a whole stack of runs; what the
verifier knows of a ghost function defined from the front on a suffix `F(s[i..])`; a lemma proved
by induction on an index that shrinks with the sequence, and why Dafny does not find that induction
alone; how to read a map comprehension at one key; the invariant "nothing found so far"; a lemma
call that turns it into a fact about the spec; and `return` from inside a loop.

**The LSM read path.** An LSM tree (log-structured merge tree) never overwrites data in place.
Writes go to the *memtable*, an in-memory map; when it fills, it is frozen and written to disk as an
immutable sorted *run*, and background compaction later merges runs. (In LevelDB and RocksDB a
level-0 file is one run; below level 0 a whole level, many files with disjoint key ranges, is one
run.) So at any moment a key may have entries in several runs, and the newest one is the truth. A
delete writes a *tombstone* (`Del`), because the older runs cannot be changed. The read path
therefore looks in the memtable first, then in the runs from newest to oldest, and stops at the
first run that has an entry for the key: a `Put(v)` answers `v`, a `Del` answers "not found".
LevelDB's `DBImpl::Get` does this (memtable, immutable memtable, then the files level by level),
and a deletion marker found there returns `NotFound` without reading further. In the model a run is
a `map<int, Entry>`, the stack is `runs` with `runs[0]` the newest, and "newer" is position in the
sequence; real stores also keep per-entry sequence numbers, Bloom filters (E114) and sorted files,
which this problem leaves out. `Logical(runs)` is what the store means: the runs laid over the
empty map from the oldest (applied first) to the newest (applied last, so it wins).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M155` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that return does not imply that `ensures`; one `ensures` is reported once, at one return, even if several returns miss it | in a lemma: the induction call (R2); in a method: the lemma call before that return (R5) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at a lemma call, that `requires` is not known for these arguments | an invariant that records it (R4), or other arguments (R2) |
| this invariant could not be proved to be maintained by the loop | the invariant and the guard, then one pass, do not give the invariant back | a missing `return` on a pass that decides the answer (R6) |
| index out of range | `runs[j]` inside an invariant where `j < \|runs\|` is not known | the bound invariant `i <= \|runs\|` |
| lower bound out of range / value does not satisfy the subset constraints of 'nat' | a recursive call `L(s[1..], i - 1)` where `s` may be empty or `i` may be 0 | make the call only in the case `i > 0` |
| cannot prove termination; try supplying a decreases clause | a recursive call on arguments that are not smaller | shrink the sequence or the index |
| element might not be in domain | a map lookup `m[k]` where `k in m` is not known, e.g. `runs[i][k]` | the test `k in runs[i]` first |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| missing case in match statement: Del | a `match` on an `Entry` with no `case Del` | a case per constructor |
| a call to a ghost function is allowed only in specification contexts | code calls `Logical` or `Apply`, e.g. `return Some(Logical(runs)[k]);` | compute the answer from `runs` in code; use `Logical` only in specs, asserts and lemma calls |

---

## Part 1 · `SkipMisses`

Statement: if `i <= |runs|` and none of the runs `runs[..i]` has an entry for `k`, then `k` is in
`Logical(runs)` exactly when it is in `Logical(runs[i..])`, and then the two values at `k` are
equal. The newer runs that miss `k` change nothing at `k`.

### What the verifier knows about `Logical` on a suffix

**R1 · `F(s[i..])` for a function defined from the front** changes the **context**, with no step.
`Logical(runs)` peels off `runs[0]` and recurses on `runs[1..]`, and on a suffix the verifier
unfolds it one level by itself: `Logical(runs[i..])` is `Apply(Logical(runs[i + 1..]), runs[i])`.
It also knows `runs[0..] == runs`, that `runs[|runs|..]` is empty (so `Logical` of it is `map[]`),
and how a slice of a slice relates to the original, both element by element and as a whole slice.
What it does *not* know is how `F(s)` relates to `F(s[i..])` when `i > 1`: that takes the induction
of R2. Placeholders: `FirstBig(s)`, the first element of `s` above 100 or `-1`, defined from the
front like `Logical`; `s: seq<int>`, `i: nat` with `0 < i < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert FirstBig(s[i..]) == (if s[i] > 100 then s[i] else FirstBig(s[i + 1..]));` | ✓ known |
| probe `assert s[0..] == s;` | ✓ known |
| probe `assert FirstBig(s[\|s\|..]) == -1;` | ✓ known |
| probe `assert s[1..][i - 1] == s[i];` | ✓ known |
| probe `assert s[1..][i - 1..] == s[i..];` | ✓ known |
| probe `assert FirstBig(s) == FirstBig(s[i..]);` | ✗ unknown |

### Induction

**R2 · a recursive lemma call on a smaller instance** changes the **context**: it is the induction
hypothesis, the lemma's own `ensures` at the smaller arguments. When the lemma talks about an index
`i` into `s`, the index shrinks with the sequence: element `i` of `s` is element `i - 1` of
`s[1..]`, so the caller's `requires` give the call's (R1). The call needs the case `i > 0`, and
its arguments must be smaller (Dafny checks termination). Dafny does **not** find this induction by
itself: `FirstAt` fails with an empty body. It does find simpler ones: `AllSmall` (one sequence, no
index) verifies with an empty body, by Dafny's automatic induction. `SkipMisses` is of the first
kind, so its empty body fails and the call is yours to write. Which smaller instance you call is
your choice: any whose `requires` hold and that Dafny sees is smaller. Placeholders: `FirstAt(s, i)`
says that if `s[i]` is big and `s[..i]` has nothing big, `FirstBig(s) == s[i]`; `AllSmall(s)` says
that if nothing in `s` is big, `FirstBig(s) == -1`.

| Experiment | Verifier |
|---|---|
| probe `assert FirstBig(s) == FirstBig(s[1..]);` | ✓ known |
| probe `FirstAt(s[1..], i);` | ✗ precondition `requires i < \|s\| && s[i] > 100` · ✗ precondition `requires forall j :: 0 <= j < i ==> s[j] <= 100` |
| off R2 `FirstAt(s[1..], i - 1);` | ✗ postcondition `ensures FirstBig(s) == s[i]` |

### What the verifier knows about `Apply`

**R3 · a map comprehension `map x | x in A && P(x) :: E(x)`** changes the **context**, with no
step: at any key `k`, `k` is in it exactly when `k in A && P(k)`, and its value at `k` is `E(k)`.
`Apply(m, run)` is such a map, so at key `k` all three cases are known: a `Put(v)` in `run` puts
`k` in with value `v`, a `Del` takes `k` out, and a key `run` lacks keeps its membership and value
in `m`. The last case is the step of `SkipMisses`; the first two are the returns of `Get`. A `Del`
takes the key out even when `m` has it; the size of the result is not known. Placeholders:
lockers, `roster: map<int, int>` (locker to owner), `notes: map<int, Notice>`,
`Notice = Assign(owner: int) | Vacate`, and `Patch(roster, notes)` laid like `Apply`.

| Experiment | Verifier |
|---|---|
| probe `assert k in notes && notes[k].Assign? ==> k in Patch(roster, notes) && Patch(roster, notes)[k] == notes[k].owner;` | ✓ known |
| probe `assert k in notes && notes[k].Vacate? ==> k !in Patch(roster, notes);` | ✓ known |
| probe `assert k !in notes ==> (k in Patch(roster, notes) <==> k in roster);` | ✓ known |
| probe `assert k !in notes && k in roster ==> Patch(roster, notes)[k] == roster[k];` | ✓ known |
| probe `assert k in roster ==> k in Patch(roster, notes);` | ✗ unknown |
| probe `assert \|Patch(roster, notes)\| <= \|roster\| + \|notes\|;` | ✗ unknown |

## Part 2 · `Get`

Statement: return `Some(Logical(runs)[k])` when `k` is in the store's contents and `None` when it
is not, by reading the runs newest first and stopping at the first run that has `k`. A `Put(v)`
there answers `Some(v)`; a `Del` answers `None` at once, even when an older run has a value. If no
run has `k`, the answer is `None`. `Apply` and `Logical` are ghost: invariants, asserts and lemma
calls may use them, code may not.

### The loop

**R4 · `invariant forall j :: 0 <= j < i ==> Q(s[j])`** ("nothing found so far") changes the **goal
list**. At `i = 0` there is no `j` to check; a pass that does not stop adds `j = i`, which the
branch's failed test gives. It is exactly what a lemma like `FirstAt` or `SkipMisses` requires of
the part already read, `s[..i]`. The bound `i <= |s|` is needed as well: without it `s[j]` inside
the invariant may be out of range. Placeholders: `FirstBig`, `FirstAt`, `s: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall j :: 0 <= j < i ==> s[j] <= 100` | ✗ precondition `FirstAt(s, i);` |

**R5 · a lemma call `L(x);`** changes the **context**: `L`'s `requires` at `x` become goals at that
point, and after the call its `ensures` at `x` are known. That is how a fact the loop recorded about
`s` (R4) becomes a fact about the ghost function in the `ensures`. Before the call the fact is not
known. In `Get` the call moves from `Logical(runs)` to `Logical(runs[i..])`, which R1 unfolds over
`runs[i]` and R3 reads at `k`. Placeholders: `FirstAt`, `s`, `i` with the lemma's `requires`.

| Experiment | Verifier |
|---|---|
| probe `assert FirstBig(s) == s[i];` | ✗ unknown |
| off R5 `FirstAt(s, i);` | ✗ postcondition `ensures r == FirstBig(s)` |

**R6 · `return e;` inside a loop** changes the **goal list**. It ends the method, so every
`ensures` is a goal at that point, and the invariant is not checked on that pass. Without the
`return`, control falls through to `i := i + 1` with `s[i]` big, and "nothing found so far" breaks.
In the exercise both `case Put(v)` and `case Del` return: a tombstone decides the answer just as a
value does. Placeholders: as in R4.

| Experiment | Verifier |
|---|---|
| off R6 `return s[i];` | ✗ invariant maintained `invariant forall j :: 0 <= j < i ==> s[j] <= 100` |

### Worked combination

**W1 · R4 + R5 + R6:** the first big element of `s`, read from the front with the full `ensures
r == FirstBig(s)`. The invariant records that nothing big was read. Each exit calls the lemma that
turns this into a fact about `FirstBig`: `FirstAt` at the return inside the loop, `AllSmall` after
it, where `i = |s|`. `Get` has the same two exits, with one lemma for both.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall j :: 0 <= j < i ==> s[j] <= 100` | ✗ precondition `FirstAt(s, i);` · ✗ precondition `AllSmall(s);` |
| off W1 `AllSmall(s);` | ✗ postcondition `ensures r == FirstBig(s)` |

## Traps

- **`SkipMisses` needs its induction call.** Dafny's automatic induction does not prove it (an
  empty body fails on both `ensures`), unlike `AllSmall` in R2. A call that shortens the stack but
  keeps `i` fails its `requires`; a call outside the case `i > 0` gives "lower bound out of range"
  and "value does not satisfy the subset constraints of 'nat'"; a call on the same arguments gives
  "cannot prove termination".
- **A tombstone ends the read.** Treating `Del` as "not here, keep looking" brings an older,
  deleted value back. The verifier reports it as "this invariant could not be proved to be
  maintained by the loop" on the "no run read so far" invariant: after the pass, `runs[i]` has `k`.
- **Call the lemma at every exit.** Without the call inside the loop the `Put` return fails
  (once per `ensures`); without the call after the loop the final `return None` fails.
- **Ask `k in runs[i]` before `runs[i][k]`.** Without the test: "element might not be in domain".
  The `match` needs both cases ("missing case in match statement: Del").
- **`Apply` and `Logical` are ghost.** `return Some(Logical(runs)[k]);` is rejected before
  verification ("a call to a ghost function is allowed only in specification contexts"), and
  branching on `k in Logical(runs)` in code gives "return statement is not allowed in this context
  (because it is guarded by a specification-only expression)". The code reads only `runs`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a function defined from the front, on a suffix | `F(s[i..])` unfolds to `s[i]` and `F(s[i + 1..])` by itself | R1 |
| slices of slices | `s[1..][j] == s[j + 1]`, `s[1..][i - 1..] == s[i..]`: known | R1 |
| an induction Dafny does not find | `if i > 0 { L(<smaller arguments>); }` | R2 |
| read one key of a map comprehension | `k in (map x \| x in A && P(x) :: E(x))` is `k in A && P(k)`; the value is `E(k)` | R3 |
| nothing found in the part read so far | `invariant forall j :: 0 <= j < i ==> Q(s[j])` | R4 |
| keep `s[j]` legal in an invariant | `invariant i <= \|s\|` | R4 |
| turn the loop's facts into a fact about the spec | `L(s, i);` before the `return` | R5 |
| stop as soon as the answer is known | `return e;` inside the loop | R6 |
| one case per entry kind | `if k in run { match run[k] case Put(v) => … case Del => … }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
