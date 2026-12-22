# M273 · Voxel-grid downsampling: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, datatypes, sequences, `for` loops with
invariants, `forall` and `exists` in specs. **New here:** a compiled `set` used as a "seen" set
next to a sequence that grows by appending, a `ghost var` that names an old value, restating the
old part of a sequence after an append, naming the witness of an `exists`, a membership
invariant that ties a set to a sequence, and why a spec wraps an `exists` in a ghost predicate
(the spec's `FirstIn` and `Covers`).

**The domain in one paragraph.** A LiDAR or depth camera returns a point cloud with far more
points than a planner or a scan matcher needs. A voxel-grid filter thins it: it cuts space into
cubes (voxels) of side `s` and keeps one point per cube that holds any. The result has at most
one point per voxel (points in neighbouring voxels may still be close: for `s = 10`, `x = 9` and
`x = 10` lie in different voxels), and every voxel the sensor hit is still represented. The
model: a point is `Pt(x, y, z)` in integer millimetres, `Key(p, s)` is the voxel of `p` (each
coordinate divided by `s`, rounded down: Dafny's `/` on `int` rounds down for a positive
divisor, so `-1 / 10 == -1` and the voxels tile the negative side too), `FirstIn(pts, p, s)` says
`p` is the first input point in its voxel, and `Covers(out, v, s)` says some output point lies in
voxel `v`. All four are new here; this problem uses no grid definitions from the topic's earlier
problems (`Cell`, `Adj4` and `Free` are 2-D occupancy-grid objects). Not modelled: the centroid
(PCL, the Point Cloud Library, has a `VoxelGrid` filter that replaces a voxel's points by their
average; here the first point met is kept, so every output is a real measurement), a separate
leaf size per axis, floating-point coordinates, and the hash table a real filter keys voxels by
(here a Dafny `set`).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M273` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and for a predicate such as `HasDigit` also the line of its body) | what the verifier knows at the end does not imply that `ensures`. A method with no `return` reports it at the body's opening brace `{` | a missing invariant (R1, R4), or a missing witness or restatement (R2, R3) |
| this invariant could not be proved to be maintained by the loop | one pass of the body, from an invariant that holds at `i`, does not give it at `i + 1` | in this exercise: the seen invariant after an append lacks the R2 or R3 assert, or `seen` was not updated |
| assertion might not hold | the asserted fact is not known there (a probe that fails) | the step that would supply it |
| Verification out of resource (Downsample) | the verifier gave up within its time budget; it did not find a proof or a counterexample | in this exercise: the wrong value in the set test (`pts[i] !in seen`, see Traps) |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context; e.g., it may be guarded by a specification-only expression | an `if` whose condition calls a ghost predicate (`if !Covers(out, key, s) { … }`): the whole `if` is ghost, so it may not change `out` or `seen` | test the compiled set instead: `if key !in seen { … }` |

---

## Part 1 · `Downsample`

Statement: return `out` with three properties. Every output is the first input point met in its
voxel (`FirstIn(pts, out[k], s)`: `out[k] == pts[i]` for some `i`, and no `pts[j]` with `j < i`
has the same `Key`); no two outputs share a voxel (`Key(out[k], s) != Key(out[l], s)` for
`k < l`); every input's voxel is covered (`Covers(out, Key(pts[i], s), s)`). The first rules out
keeping any other point of a voxel (the last one, say), the second rules out `out := pts` (it may
repeat voxels), the third rules out `out := []`. `Covers` is a ghost predicate around an
`exists`, so the code cannot ask it "is this voxel new?". The code keeps a compiled `set` of the
voxels already used instead, and an invariant says the set and `Covers` agree. The invariants
are in index form, not over slices `pts[..i]`. The first two are the first two postconditions as
they stand; the seen invariant ranges over voxels `q`; the last, `forall j :: 0 <= j < i ==> …`,
is the coverage postcondition with the bound `|pts|` replaced by `i` (and `Covers` replaced by
`in seen`), so at `i = |pts|` it matches clause for clause. The last invariant also gives
`FirstIn` for a newly appended `pts[i]`: its voxel is not in `seen`, so no earlier point has it.

### The seen set

**R1 · `seen := seen + {x}` on a compiled `set`** changes the **context**: afterwards `x in seen`,
and every element that was in `seen` still is. A loop that adds each scanned element keeps the
invariant "every element before `i` is in `seen`", the postcondition with `|a|` replaced by `i`.
Placeholders: `a: seq<int>`, the result `seen: set<int>`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant forall j :: 0 <= j < i ==> a[j] in seen` | ✗ postcondition `ensures forall j :: 0 <= j < \|a\| ==> a[j] in seen` |
| probe `assert a[i] in seen;` | ✓ known |
| probe `assert forall j :: 0 <= j < i + 1 ==> a[j] in seen;` | ✓ known |

The second probe is the invariant for the next pass, already known right after the update.

### Appending: the old part and the new witness

**R2 · `ghost var prev := t;`, then `t := t + [v];`, then
`assert forall k :: 0 <= k < |prev| ==> t[k] == prev[k];`** changes the **context**. After the
append the verifier knows `|t| == |prev| + 1` and `t[|prev|] == v`, and it works out `t[k]` for
an old index `k` only when the term `t[k]` comes up in the proof. A fact with an `exists` about
the old part (here hidden in `HasDigit`) has a witness `k` that no line of code names, so `t[k]`
never comes up and the fact is lost. The forall assert restates every old element in the new
sequence. `prev` is a `ghost var`: a name for the value `t` had before the append, used by the
proof only; it costs nothing at run time. Placeholders: `b: seq<int>`, `v: int`,
`HasDigit(t, d)` = some element of `t` ends in digit `d`.

| Experiment | Verifier |
|---|---|
| probe `assert \|t\| == \|prev\| + 1 && t[\|prev\|] == v;` | ✓ known |
| off R2 `assert forall k :: 0 <= k < \|prev\| ==> t[k] == prev[k];` | ✗ postcondition `ensures HasDigit(t, 7)` |

**R3 · `assert P(w);` names the witness of an `exists`.** It changes the **goal** of a later
`exists k :: P(k)`: the verifier proves an `exists` by finding a term `w` with `P(w)`, and it
tries only terms that already appear. An assert of `P` at the term gives it one. After an append
the witness is the new last element. Placeholders: `b: seq<int>`, `v: int`, the goal
`HasDigit(t, Digit(v))`.

| Experiment | Verifier |
|---|---|
| probe `assert t[\|t\| - 1] == v;` | ✓ known |
| off R3 `assert Digit(t[\|t\| - 1]) == Digit(v);` | ✗ postcondition `ensures HasDigit(t, Digit(v))` |

The probe is the point of R3: the value of the last element is known, and the `exists` still
fails without the step. The assert must have the shape inside the `exists`, `Digit(t[…])`. In
the exercise the shape is `Key(out[…], s)`.

### Tying the set to the sequence

**R4 · a membership invariant `forall q :: q in seen <==> HasDigit(out, q)`** changes the
**context**. Read left to right: every member of `seen` is the digit of some element of `out`.
Read right to left: a digit not in `seen` belongs to no element of `out`. So the cheap test
`x !in seen` tells the verifier something about every element of `out`, which is what keeps
"no two outputs share a key" true when an element is appended. Placeholders: `out: seq<int>`,
`seen: set<int>`, a digit `x`.

| Experiment | Verifier |
|---|---|
| off R4 `requires forall q :: q in seen <==> HasDigit(out, q)` | ✗ postcondition `ensures forall k :: 0 <= k < \|out\| ==> Digit(out[k]) != x` |
| probe `assert !HasDigit(out, x);` | ✓ known |

**R5 · a ghost predicate around an `exists`** changes the **goal** of a "for every `i` there
is a `k`" fact. R5 has no step: it explains why the spec states coverage with `Covers` (and
first occurrence with `FirstIn`) instead of an `exists` written out. The lemma assumes the fact
in predicate form, and the two probes ask for the same fact. Written with the predicate, the goal
at `i` is one term, `HasDigit(t, Digit(a[i]))`, and the assumption matches it at once. Written
out, `forall i :: … ==> exists k :: …` is not proved: to use the assumption at some `i`, the
verifier needs a term like `a[i]` for that `i`, and in the goal that term sits inside the
`exists`, where the verifier does not look. In this exercise your own invariants may use
`Covers` and `FirstIn` or spell the `exists` out: both verify. Placeholders: `a t: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert forall i :: 0 <= i < \|a\| ==> HasDigit(t, Digit(a[i]));` | ✓ known |
| probe `assert forall i :: 0 <= i < \|a\| ==> exists k :: 0 <= k < \|t\| && Digit(t[k]) == Digit(a[i]);` | ✗ unknown |

The second probe is the definition of `HasDigit` spelled out, so it is true; the verifier just
cannot connect it to the `requires`.

### Worked combinations

**W1 · R2 + R3:** appending `v` to `t` keeps every digit `t` had and adds `Digit(v)`, as a
`<==>` over all digits `d`. Restate the old part (R2; `t` is a parameter and keeps its value, so
it needs no ghost name), then name the new witness (R3). This is the body of the exercise's
loop when the voxel is new.

| Experiment | Verifier |
|---|---|
| off W1 `assert forall k :: 0 <= k < \|t\| ==> u[k] == t[k];` | ✗ postcondition `ensures forall d :: HasDigit(u, d) <==> HasDigit(t, d) \|\| d == Digit(v)` |
| off W1 `assert Digit(u[\|u\| - 1]) == Digit(v);` | ✗ postcondition `ensures forall d :: HasDigit(u, d) <==> HasDigit(t, d) \|\| d == Digit(v)` |

**W2 · R1 + R4:** the distinct values of `a`, each once, in order of first appearance. A compiled
set `seen` of the values already output sits next to `out`. Invariants: `out` comes from `a`,
`out` has no repeats, `seen` is exactly the values in `out` (R4, with Dafny's own `in` on
sequences in place of a predicate), every value before `i` is in `seen` (R1). With the built-in
`in`, the verifier knows `x in t + [v] <==> x in t || x == v` by itself, so W2 needs no R2 or R3
step.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall q :: q in seen <==> q in out` | ✗ postcondition `ensures forall i :: 0 <= i < \|a\| ==> a[i] in out` · ✗ invariant maintained `invariant forall k, l :: 0 <= k < l < \|out\| ==> out[k] != out[l]` |
| off W2 `invariant forall j :: 0 <= j < i ==> a[j] in seen` | ✗ postcondition `ensures forall i :: 0 <= i < \|a\| ==> a[i] in out` |

The exercise is W2's loop with voxels in place of values: the set holds `Key(pts[i], s)`, the
seen invariant uses `Covers` in place of `in`, and `Covers` is an `exists`, so the body needs
W1's two asserts after the append. W2's first postcondition `out[k] in a` becomes
`FirstIn(pts, out[k], s)`, which needs no extra step.

## Traps

- **`seen` holds voxels, not points.** `Key` returns a `Pt`, so `if pts[i] !in seen` type-checks.
  The verifier then gives up: "Verification out of resource (Downsample)". Compute
  `key := Key(pts[i], s)` and test and add `key`.
- **`Covers` is ghost.** `if !Covers(out, key, s) { … }` is rejected before verification:
  "assignment to non-ghost variable is not allowed in this context, because the statement is in
  a ghost context", at the append and at the update of `seen`. The ghost call makes the whole
  `if` ghost. Test the compiled set.
- **The error lands on the invariant, not on the append.** Without the R2 or the R3 assert (or
  both, or without `seen := seen + {key};`), Dafny says "this invariant could not be proved to be
  maintained by the loop" on the seen invariant. The missing line is in the body.
- **The first point, not any point.** Running the same loop backwards (`for i := |pts| downto 0`,
  with `i <= j < |pts|` in the last invariant) keeps the last point of each voxel. It fails with
  "this invariant could not be proved to be maintained by the loop" on the `FirstIn` invariant.
- **The last invariant does two jobs.** Without `forall j :: 0 <= j < i ==> Key(pts[j], s) in seen`
  the coverage postcondition fails, and so does the `FirstIn` invariant: only this invariant says
  that an earlier point's voxel would already be in `seen`.
- **Rounding.** `/` on `int` rounds down for a positive divisor, also below zero
  (`-1 / 10 == -1`), so points at `x = -1` and `x = 1` lie in different voxels for `s = 10`. The
  requires `s > 0` is what makes `Key` defined.
- **A test without the set skips the exercise.** `if !(exists k :: 0 <= k < |out| &&
  Key(out[k], s) == key)` is a compiled test (its range is bounded), and with the invariant
  `forall j :: 0 <= j < i ==> Covers(out, Key(pts[j], s), s)` and the same two asserts it also
  verifies, with no set at all. It is correct but scans `out` for every point. The spec cannot
  require the set: write the loop with `seen`.
- **Not "points far apart".** At most one output per voxel does not mean outputs are a voxel
  apart: two points 1 mm apart across a voxel face are both kept. The spec says only that no two
  outputs share a voxel.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a compiled "seen" set | `var seen: set<T> := {};` … `if x !in seen { …; seen := seen + {x}; }` | R1 |
| "every element before `i` is in `seen`" | `invariant forall j :: 0 <= j < i ==> F(a[j]) in seen` | R1 |
| name a variable's old value for the proof | `ghost var prev := t;` before changing `t` | R2 |
| keep facts about the old part after `t := t + [v]` | `assert forall k :: 0 <= k < \|prev\| ==> t[k] == prev[k];` | R2 |
| prove `exists k :: P(k)` | `assert P(w);` at a concrete term `w` (after an append: `t[\|t\| - 1]`) | R3 |
| a set that mirrors a sequence | `invariant forall q :: q in seen <==> Has(out, q)` | R4 |
| read a spec's "for every `i` some `k`" | a ghost predicate around the `exists` is one term the verifier matches; the inline form is not | R5 |
| distinct-by-key scan | W2's loop, with `key := Key(x)` in place of `x`, and W1's two asserts after the append | W1, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
