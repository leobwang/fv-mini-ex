# H145 · fsck: clone multiply-claimed blocks: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sequences
and slices `s[i..]`, `s[..k]`, `x in s` on sequences and sets, datatypes and their fields, ghost
predicates with `exists`. M256 (nested loops over a list of lists) helps.
**New here:** one predicate as the invariant of two nested loops, a method call as a proof
boundary, a compiled set as the record of an `exists`, a budget that counts what is left, nested
sequence updates, keeping a sequence pairwise distinct, and stating an `exists` on the positive
side.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H145` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the method the context does not give that `ensures`. For a method whose `ensures` is `Inv(…)`, one conjunct of `Inv` is missing or too weak | a conjunct in `Inv`, or a missing update in the code |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again. Often the step inside the body forgot something (a callee without `ensures`, R2) | a stronger invariant, or the callee's `ensures` |
| this loop invariant could not be proved on entry | the invariant is false before the first pass; for an inner loop, the outer invariant does not give it at `k = 0` | make the inner invariant the outer one at `k = 0` (R1) |
| index out of range | an index is not known to be in range, e.g. `pool[s.p]` without the budget | the bound in `Inv` |
| lower bound out of range | a slice `tbl[i..]` with `i <= \|tbl\|` not known | the row bound in `Inv` |
| upper bound below lower bound or above length of sequence | a slice `pool[..s.p]` with `s.p <= \|pool\|` not known | the cursor bound in `Inv` |
| Verification out of resource (ScanInode) (or CheckBlock, CloneDups) | the verifier gave up within its limit. Here: too much in one proof (the split of R2 undone), or an `exists` on the negative side of a quantified fact in `Inv` | split the proof into methods (R2); turn the fact around (Traps) |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | an `if` tests a ghost predicate (`ClaimedBefore`), so its branches are ghost and may not assign compiled variables | test the compiled record `b in s.seen` instead (R3) |
| out-parameter 's'', which is subject to definite-assignment rules, might be uninitialized at this return point | the stub's empty body never assigns the result | write the body |
| Warning: unusual indentation in left-hand operand of ==> (which starts at line …, column …); do you perhaps need parentheses? · then: Compilation failed because warnings were found and --allow-warnings is false | `./check` treats a warning as a failure, so the problem stays TODO even after "9 verified, 0 errors". Dafny warns when the left side of `==>` starts on the `::` line, runs onto a line indented less than where it started, and the line ends with `==>` | put `==>` at the start of its own line, start the body on a new line after `::`, or put the left side in parentheses (Traps) |

---

## Part 1 · `CloneDups` (and the milestones `Scan`, `Inv`, `ScanInode`, `CheckBlock`)

Statement: scan the block pointers of the inode table `tbl` in order (inode by inode, front to
back: `Before(i1, k1, i, k)`). The first pointer to a block keeps it. A later pointer to a block
already claimed (`ClaimedBefore(tbl, b, i, k)`, a ghost `exists` over the earlier pointers) gets
an unused block of `pool`, after the contents `data[b]` are copied there. The result has the same
shape, every pointer reads its old contents, no two pointers share a block, first claimants and
blocks outside the pool are untouched, and changed pointers name pool blocks. `pool` holds at
least `Pointers(tbl)` blocks (the number of pointers, a ghost count that recurses on the front),
so it never runs out.

The milestones split the proof by loop level: `CheckBlock` does one pointer, `ScanInode` one
inode, `CloneDups` the inodes. The state of the scan is a datatype `Scan(tbl2, data2, seen, p)`,
and one predicate `Inv(tbl, data, pool, s, i, k)` says "right up to position `(i, k)`".

### One invariant for both loops

**R1 · one predicate as the invariant of both nested loops** changes the **goal list**. The
predicate takes the position `(r, s)` of the next item. The outer loop keeps it at `(r, 0)`, the
inner loop at `(r, s)`. The inner loop's first state `(r, 0)` is exactly the outer invariant, so
its entry is free. Its last state `(r, |bags[r]|)` is the outer invariant at `r + 1`: the order
`Earlier(r1, s1, r, |bags[r]|)` holds for exactly the items of `Earlier(r1, s1, r + 1, 0)`, and the
verifier sees that by itself (the probe). So nothing is needed between the loops. In the exercise
the order is `Before` and the predicate is `Inv`. Placeholders: `bags: seq<seq<int>>` (mail bags of
parcel weights), `Clamped(bags, out, r, s)` (parcels before `(r, s)` clamped at 0, later ones
untouched).

| Experiment | Verifier |
|---|---|
| off R1 `invariant Clamped(bags, out, r, 0)` | ✗ postcondition `ensures Clamped(bags, out, \|bags\|, 0)` · ✗ invariant on entry `invariant Clamped(bags, out, r, s)` |
| off R1 `invariant Clamped(bags, out, r, s)` | ✗ invariant maintained `invariant Clamped(bags, out, r, 0)` · ✗ index `if out[r][s] < 0` |
| probe `assert Clamped(bags, out, r + 1, 0);` | ✓ known |

### One method per loop level

**R2 · a method call** changes the **context**: after `out2 := R2_step(…);` the caller knows
`R2_step`'s `ensures` and nothing about its body. So the call is a proof boundary. The step is
proved once, inside the callee, against its `requires`, and the caller's loop proof sees one fact.
This is how a large proof stays inside the verifier's resource limit. In the exercise every
conjunct of `Inv` must be re-proved after each pointer, and doing that inside `ScanInode`'s loop
body, next to the loop's own obligations, runs out of resources (Traps). So `CheckBlock` is its own
method with `ensures Inv(…, s', i, k + 1)`. A callee without that `ensures` tells the caller
nothing. Placeholders: `R2_step` (one parcel), `R2_row` (one bag).

| Experiment | Verifier |
|---|---|
| off R2 `ensures Clamped(bags, out2, r, s + 1)` | ✗ invariant maintained `invariant Clamped(bags, out2, r, s)` |
| probe `assert out2[r][s] == Clamp(bags[r][s]);` | ✓ known |

### What seen records

**R3 · a compiled set as the record of an `exists`** changes the **context**. The invariant
`forall x: int :: x in seen <==> Met(bags, x, r, s)` lets the code test `bags[r][s] in seen`
(compiled) where the spec means "some earlier item has this number" (a ghost `exists`). Adding the
current number keeps it. For the new position `(r, s + 1)` the verifier finds the witness `(r, s)`
by itself (the first probe), and it splits an old witness off by itself too. In the exercise
`seen` holds MORE than the claimed blocks: every used pool block goes in too. Then a pool block
already handed out is in `seen`, and so is every block a pointer done so far names. Placeholders:
`Met(bags, x, r, s)` (some parcel before `(r, s)` has number `x`).

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall x: int :: x in seen <==> Met(bags, x, r, 0)` | ✗ postcondition `ensures forall x: int :: x in seen <==> Met(bags, x, \|bags\|, 0)` · ✗ invariant on entry `invariant forall x: int :: x in seen <==> Met(bags, x, r, s)` |
| off R3 `invariant forall x: int :: x in seen <==> Met(bags, x, r, s)` | ✗ invariant maintained `invariant forall x: int :: x in seen <==> Met(bags, x, r, 0)` |
| probe `assert Met(bags, bags[r][s], r, s + 1);` | ✓ known |
| probe `assert bags[r][s] in seen <==> Met(bags, bags[r][s], r, s);` | ✓ known |

### The pool budget

**R4 · a budget that counts what is left** changes the **goal list**. `Size` (like the exercise's
`Pointers`) recurses on the FRONT, so the verifier unfolds `Size(bags[r..])` one bag by itself (the
probe), with no slice assert. The outer loop's entry needs none either: `Pointers(tbl[0..])`
against the requires' `Pointers(tbl)` closes by itself. The cursor `p` plus what is left never exceeds the roll, with `s`
items of the current bag done: `p + Size(bags[r..]) <= |roll| + s`. A taken ticket `roll[p]` is
then in range, because `s < |bags[r]| <= Size(bags[r..])`. Placeholders: `roll: seq<int>` (a
ticket roll), one ticket per negative parcel.

| Experiment | Verifier |
|---|---|
| off R4 `invariant p + Size(bags[r..]) <= \|roll\|` | ✗ postcondition `ensures p <= \|roll\|` · ✗ invariant on entry `invariant p + Size(bags[r..]) <= \|roll\| + s` |
| off R4 `invariant p + Size(bags[r..]) <= \|roll\| + s` | ✗ invariant maintained `invariant p + Size(bags[r..]) <= \|roll\|` · ✗ index `var ticket := roll[p];` |
| probe `assert Size(bags[r..]) == \|bags[r]\| + Size(bags[r + 1..]);` | ✓ known |

### Rewriting one pointer

**R5 · a nested update `t[r := t[r][s := v]]`** changes the **context**: cell `(r, s)` is now `v`,
and every other row, every other cell of row `r`, and all the lengths keep their values. It needs
no step. In the exercise the clone builds one new `Scan` with this update for the table, `data2[c
:= data2[b]]` for the disk, `seen + {c}` and `p + 1`. A claim changes one field only:
`s.(seen := s.seen + {b})` (datatype update: the other fields are `s`'s). Placeholders:
`t: seq<seq<int>>`, `r`, `s` in range.

| Experiment | Verifier |
|---|---|
| probe `assert u[r][s] == v;` | ✓ known |
| probe `assert \|u\| == \|t\| && \|u[r]\| == \|t[r]\|;` | ✓ known |
| probe `assert forall r1: nat :: r1 < \|t\| && r1 != r ==> u[r1] == t[r1];` | ✓ known |
| probe `assert forall s1: nat :: s1 < \|t[r]\| && s1 != s ==> u[r][s1] == t[r][s1];` | ✓ known |

### No two pointers share a block

**R6 · "pairwise distinct so far"** changes the **goal list**, and needs a partner. The invariant
`forall a: nat, b: nat :: a < b < |out| ==> out[a] != out[b]` is kept by adding a value only if
it differs from EVERY element already there. The loop learns that from a record: `seen` holds
exactly the elements of `out`, so `v !in seen` says `v` is new. In the exercise the pairs range
over positions `(i1, k1)`, `(i2, k2)` with `Before(i1, k1, i2, k2)` and `Before(i2, k2, i, k)`. A
new pointer's block is fresh because it is not in `seen` (a claim), or because it is the next pool
block (a clone). Placeholders: `xs: seq<int>`, the result `out`.

| Experiment | Verifier |
|---|---|
| off R6 `invariant forall x: int :: x in seen <==> x in out` | ✗ invariant maintained `invariant forall a: nat, b: nat :: a < b < \|out\| ==> out[a] != out[b]` |
| off R6 `invariant forall a: nat, b: nat :: a < b < \|out\| ==> out[a] != out[b]` | ✗ postcondition `ensures forall a: nat, b: nat :: a < b < \|out\| ==> out[a] != out[b]` |

### Worked combination

**W1 · R1 + R3 + R6:** the parcel numbers in the order they first appear, each once. One predicate
`Firsts` serves both loops (R1). It says that `seen` records the numbers met so far (R3), that `out`
holds exactly the numbers in `seen`, and that `out` is pairwise distinct (R6). The result is a new
list. Nothing is rewritten in place, and nothing is moved to a spare.

| Experiment | Verifier |
|---|---|
| off W1 `invariant Firsts(bags, out, seen, r, 0)` | ✗ postcondition `ensures forall a: nat, b: nat :: a < b < \|out\| ==> out[a] != out[b]` · ✗ postcondition `ensures forall x: int :: x in out <==> Met(bags, x, \|bags\|, 0)` · ✗ invariant on entry `invariant Firsts(bags, out, seen, r, s)` |
| off W1 `invariant Firsts(bags, out, seen, r, s)` | ✗ invariant maintained `invariant Firsts(bags, out, seen, r, 0)` |

The exercise combines all six. `Inv` is a bigger `Firsts`. Its `seen` also records the pool blocks
handed out (R3), the budget conjunct is R4's, and the pairwise conjunct is R6's over positions. The
clone is R5, and `CheckBlock`/`ScanInode` are R2's step and row methods.

## Traps

- **One big method runs out of resources.** With `CheckBlock`'s body pasted into `ScanInode`'s loop:
  "Verification out of resource (ScanInode)". With everything in `CloneDups`, the same in
  `CloneDups`. Each of the three methods verifies quickly on its own (R2).
- **State the `exists` on the positive side.** The spec says "not `ClaimedBefore` ==> unchanged".
  Copied into `Inv` in that form, `!ClaimedBefore(tbl, tbl[i1][k1], i1, k1) ==> s.tbl2[i1][k1] ==
  tbl[i1][k1]`, it makes `CheckBlock`'s proof expensive and unstable. A negated `exists` under a
  `forall` makes the verifier build new terms at every use. Measured on the solution: over 12
  solver seeds `CheckBlock` costs 0.5M to 8M of the 10M limit in that form, and 0.45M to 0.8M
  turned around. With one more true but unneeded conjunct, `(i < |tbl| ==> k <= |tbl[i]|)`, the
  spec's form gives "Verification out of resource (CheckBlock)" and the turned-around form still
  verifies. Write "changed ==> `ClaimedBefore`"; `CloneDups` turns it back into the spec's form
  by itself. The turned-around conjunct h has a second job: with e it shows that pointer
  `(i, k)` is still unchanged in `CheckBlock`'s claim branch (were it changed, h would make
  `b` claimed before `(i, k)`, and e would put `b` in `s.seen`). So `Inv` needs no extra
  "pointers not yet scanned are unchanged" conjunct.
- **`seen` must also hold the used pool blocks.** A clone adds its pool block to `seen`, so that
  later pointers cannot be given it and every block a pointer names is recorded. Conjunct e
  without `|| x in pool[..s.p]`: "a postcondition could not be proved on this return path" at
  `CheckBlock`'s `ensures Inv(…)`.
- **The copy and the cursor.** A clone that forgets `data2[c := data2[b]]` breaks the contents
  conjunct. One that forgets `p + 1` hands out the same pool block twice. Both show as "a
  postcondition could not be proved on this return path" at `CheckBlock`'s `ensures Inv(…)`.
- **`ClaimedBefore` is ghost.** `if ClaimedBefore(tbl, b, i, k) { … }` is rejected before
  verification: "assignment to non-ghost variable is not allowed in this context, because the
  statement is in a ghost context". Test the record `b in s.seen` (R3).
- **`Inv` restates the requires.** `CheckBlock` and `ScanInode` see only their own `requires`, so
  the four facts about `tbl` and `pool` must be inside `Inv` (conjunct a). Without "every pointer
  is below `|data|`", three errors: "index out of range" at `data[tbl[i1][k1]]` in `Inv`, "a
  postcondition could not be proved on this return path" at `CheckBlock`'s `ensures Inv(…)`, and
  "index out of range" at `s.data2[b]` in the clone's update in `CheckBlock`. Without "every pool
  block is below `|data|`": one error, "index out of range" at `s.data2[c := …]` in the clone's
  update in `CheckBlock`.
- **A warning fails the check.** A long conjunct laid out as
  `forall … :: A && B &&` / `C ==>` / `D` (the body begins on the `::` line, the next line is
  indented less, and a line ends with `==>`) gives "Warning: unusual indentation in left-hand
  operand of ==>" and "Compilation failed because warnings were found and --allow-warnings is
  false": TODO with 0 errors. Measured fixes: `==>` at the start of its own line, the body on a
  new line after `::`, or parentheses around the left side.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one invariant for two nested loops | `invariant P(…, i, 0)` outer, `invariant P(…, i, k)` inner, with the order `Before` inside `P` | R1 |
| the row change `(i, \|tbl[i]\|)` to `(i + 1, 0)` | nothing: the verifier sees it | R1 |
| a step proved once, outside the loop | `method Step(…) returns (s') requires P(…, k) ensures P(…, k + 1)`; body of the loop `s := Step(…);` | R2 |
| a compiled test for a ghost `exists` | `invariant forall x: nat :: x in seen <==> Claimed(…, x, i, k) \|\| …`; test `b in seen` | R3 |
| a cursor that never runs out | `invariant p <= \|pool\| && p + Pointers(tbl[i..]) <= \|pool\| + k` | R4 |
| change one cell of a seq of seqs | `t[i := t[i][k := v]]` | R5 |
| change one field of a datatype | `s.(seen := s.seen + {b})` | R5 |
| pairwise distinct so far | `forall … :: … Before(i1, k1, i2, k2) && Before(i2, k2, i, k) ==> t[i1][k1] != t[i2][k2]`, kept by a record set | R6 |
| a fact with an `exists` in a big invariant | put the `exists` on the positive side: `changed ==> ClaimedBefore(…)` | Traps |
| a long `==>` over several lines, with no warning | `==>` at the start of its own line (or parentheses around the left side) | Traps |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
