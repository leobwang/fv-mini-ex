# M203 · Consistent hashing: a join moves only the new arc: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method or lemma whose name
starts with **Rn** there (R1 is `R1_scan`, R2 `R2_prefix`, R3 `R3_later`, R4 `R4_insert`, R5
`R5_wait`, R6 `R6_after`, W1 `W1_add`). Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and functions, `requires`/`ensures`, `while` loops with
invariants, sequences and slices `s[..k]`, sets, ghost predicates (E046). **New here:** a scan
whose guard reads the sequence (`i < |s| && s[i] < x`); the "everything passed is below x"
invariant; what a strictly increasing sequence gives for free; inserting into a sorted sequence
with slices; a clockwise distance on a ring in case-split form; a wraparound written as a default
plus an override.

**Symbols.** Consistent hashing places the servers (**nodes**) of a distributed cache, and the
keys, on a **ring** of `R = 64` positions: `Pos` is the subset type of ints `0..63`, read clockwise
and wrapping from 63 back to 0. A key arrives already hashed to a position `h` (the hash function is
abstract). The frozen definitions:

| Name | Meaning |
|---|---|
| `Dist(h, n)` | clockwise distance from `h` to `n`: `n - h` if `n >= h`, else `n - h + R`; in `0..63`, and `0` only when `n == h` |
| `Elems(nodes)` | the set of elements of the sequence `nodes` |
| `Incr(nodes)` | `nodes` is strictly increasing: `nodes[i] < nodes[j]` whenever `i < j` |
| `IsOwner(S, h, n)` | `n` is the **owner** of `h` among the node positions `S`: `n` is in `S` and no node of `S` is closer to `h` clockwise. So the owner is the first node at or after `h`, wrapping past 63 |
| `InArc(lo, m, h)` | `h` is on the arc `(lo, m]`: `0 < Dist(lo, h) <= Dist(lo, m)`, past `lo`, up to and including `m` |

A **join** adds a node at a new position `m`. Its ring **predecessor** `lo` is the node just before
`m` counter-clockwise, and its **successor** `hi` the node just after `m`. Before the join `hi`
owned every key on `(lo, m]`; afterwards `m` does, and no other key changes owner. That is the point
of consistent hashing: adding one of `k` nodes moves only one arc of keys, not almost all of them,
as `h mod k` placement would. (How evenly the arcs split the keys is a probability fact, out of scope.)

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

A step can be a `requires` line (R3, R4): commenting it out removes that assumption. Error kinds
are the messages under *Reading the verifier output*. The clause can be the line of a related
location, such as the body of the predicate that failed. Every row is a result the verifier really
gives on `guide.dfy`; `tools/guide_sync.py dafny M203` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that carries the fact out of the loop (R2), or a different answer (R6) |
| Related location: this proposition could not be proved | points into a predicate's body (`IsOwner`, `Incr`): the part that does not hold | ask what the loop forgot about the elements it passed |
| index out of range | `s[i]` with `i` not known to be in `0 .. \|s\| - 1` | a bound invariant (R1), or a case for the wrapped index (R6) |
| upper bound below lower bound or above length of sequence | a slice `s[..i]` with `0 <= i <= \|s\|` not known | the bound invariant (R1) |
| out-parameter 'n', which is subject to definite-assignment rules, might be uninitialized at this return point | some path ends without assigning an out-parameter (the stub's empty body) | assign every out-parameter on every path |
| assertion might not hold | the asserted fact is not known there | the line that would supply it |
| Verification out of resource | the verifier gave up within its limit | here: keep distances in case-split form, never `%` (R5) |

---

## Part 1 · `Lookup`

Statement: for a nonempty, strictly increasing `nodes` and a key position `h`, return the owner of
`h`: `IsOwner(Elems(nodes), h, n)`. The owner is the first node at or past `h`; when every node is
before `h`, the ring wraps and the owner is the first node of all. No loop-free trick works:
`n :| n in nodes && …` and `var i :| …` both need a proof that such a value exists, which the
verifier cannot find by itself. Write the scan.

### The scan

**R1 · `while i < |s| && s[i] < x` with `invariant 0 <= i <= |s|`** changes the **goal list**.
`&&` reads left to right, so the left operand `i < |s|` makes `s[i]` safe in the right one, and in
the body the whole guard is known. The invariant becomes three goals: it holds at the start, one
pass keeps it, and after the loop it is known together with the negated guard,
`i == |s| || s[i] >= x`. The verifier works out `i >= 0` for a counter that only grows, but never
`i <= |s|`: without the invariant, every later `s[i]`, `s[j]` or `s[..i]` is unsafe. Placeholders:
`s: seq<Hour>`, `x: Hour`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant 0 <= i <= \|s\|` | ✗ postcondition `ensures 0 <= i <= \|s\|` |
| probe `assert s[i] < x;` | ✓ known (in the body) |
| probe `assert i == \|s\| \|\| s[i] >= x;` | ✓ known (after the loop) |

**R2 · `invariant forall j :: 0 <= j < i ==> s[j] < x`** changes the **goal list**: every element
already passed is below `x`. The guard holds in the body, so one pass keeps it. After the loop it is
all the verifier knows about the passed elements. Invariants are checked in order, each assuming
the ones above it, so R1's bound goes first (it makes `s[j]` safe). Placeholders: as R1.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall j :: 0 <= j < i ==> s[j] < x` | ✗ postcondition `ensures forall j :: 0 <= j < i ==> s[j] < x` |

**R3 · a strictly increasing sequence (`requires Ascending(s)`)** changes the **context**: a
forall over pairs of indices, which the verifier applies to the pairs that occur in the proof. From
one element at or past `x` it gives every later element, with no step. It says nothing about the
elements **before** that one: that is R2's invariant, and a sorted sequence does not replace it.
In `Lookup` this is why the first node at or past `h` is the closest one clockwise.
Placeholders: `s: seq<Hour>` ascending, `i` an index with `s[i] >= x`.

| Experiment | Verifier |
|---|---|
| off R3 `requires Ascending(s)` | ✗ postcondition `ensures forall j :: i < j < \|s\| ==> s[j] > x` |
| probe `assert forall j :: 0 <= j < i ==> s[j] < x;` | ✗ unknown |

### Distance and wraparound

**R5 · a clockwise distance in case-split form** (`if d >= t then d - t else d - t + DAY`)
changes the **context**: each use unfolds into two linear cases, which the verifier decides by
itself, on literals and on symbolic positions. The exercise's `Dist` has this form. This entry has
no step: it is background for why `Lookup` and `Join` need no distance reasoning of your own. The
one gap it shows is the **direction**: `Wait(t, d)` is not `Wait(d, t)` (the failing probe). The
owner of `h` minimises `Dist(h, ·)`, the distance **from** `h`; `m`'s predecessor `lo` is the node
closest **to** `m`, the other direction, which is why `lo` wraps the other way (Join step 4).
Written with `%`, the distance has the same value (the last probe). The cost of `%` does not show on
these small goals; it shows on `Join` (measured, see Traps). Placeholders: `t d: Hour` on a 24-hour
clock, `Wait(t, d)` the hours from `t` until a departure at `d`.

| Experiment | Verifier |
|---|---|
| probe `assert Wait(22, 1) == 3;` | ✓ known |
| probe `assert Wait(5, 5) == 0;` | ✓ known |
| probe `assert 0 <= Wait(t, d) < DAY;` | ✓ known |
| probe `assert Wait(t, d) == Wait(d, t);` | ✗ unknown |
| probe `assert t != d ==> Wait(t, d) + Wait(d, t) == DAY;` | ✓ known |
| probe `assert (d - t) % DAY == Wait(t, d);` | ✓ known |

**R6 · a wraparound as a default plus an override** changes the **context**. Assign the wrapped
case first (`a := s[0];`), then overwrite it when the index is in range
(`if i < |s| { a := s[i]; }`); after the two lines both cases are known. Reading `s[i]` with no
check fails when the scan ran off the end (`i == |s|`). Placeholders: `s: seq<Hour>` nonempty,
`0 <= i <= |s|`.

| Experiment | Verifier |
|---|---|
| off R6 `if i < \|s\| { a := s[i]; }` | ✗ postcondition `ensures i < \|s\| ==> a == s[i]` |
| probe `var bad := s[i];` | ✗ index `var bad := s[i];` |

`Lookup` is R1 + R2 for the scan, then R6 for the answer; R3 and R5 are what the verifier does by
itself to prove the answer is the closest node.

## Part 2 · `Join`

Statement: for a new position `m` (`m !in Elems(nodes)`), return `nodes'`, strictly increasing
with the elements of `nodes` plus `m`; `lo` and `hi`, both nodes of the old ring; and the frozen
movement clause: for every key `h`, with `a` its owner before and `b` its owner after,
`b == m` exactly when `h` is on `(lo, m]`, then `a == hi`, and otherwise `b == a`. That pins
`nodes'` (one sorted sequence has those elements), `lo` (m's predecessor) and `hi` (m's
successor). Once they are right, the verifier proves the movement clause by itself: no step, no
lemma.

### Inserting into a sorted sequence

**R4 · `s[..i] + [x] + s[i..]`** changes the **context**: its length, its element at every index
and its set of elements are known with no step. It is strictly increasing when everything before
`i` is below `x` and everything from `i` on is above `x`; the verifier proves that from those two
facts and `Ascending(s)`. Placeholders: `s: seq<Hour>` ascending, `0 <= i <= |s|`, `x: Hour`.

| Experiment | Verifier |
|---|---|
| off R4 `requires forall j :: 0 <= j < i ==> s[j] < x` | ✗ postcondition `ensures Ascending(s[..i] + [x] + s[i..])` · ✗ postcondition `forall p, q :: 0 <= p < q < \|s\| ==> s[p] < s[q]` |
| off R4 `requires forall j :: i <= j < \|s\| ==> s[j] > x` | ✗ postcondition `ensures Ascending(s[..i] + [x] + s[i..])` · ✗ postcondition `forall p, q :: 0 <= p < q < \|s\| ==> s[p] < s[q]` |
| probe `assert \|s[..i] + [x] + s[i..]\| == \|s\| + 1;` | ✓ known |
| probe `assert (s[..i] + [x] + s[i..])[i] == x;` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R4:** add a new departure `x` to an ascending timetable. The scan stops at the
first departure above `x` (`x` is not a departure). R2's invariant is R4's first `requires`;
`Ascending(s)` with the negated guard gives the second (R3). Then insert with slices: nothing after
the loop.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall j :: 0 <= j < i ==> s[j] < x` | ✗ postcondition `ensures Ascending(t)` · ✗ postcondition `forall p, q :: 0 <= p < q < \|s\| ==> s[p] < s[q]` |
| probe `assert i < \|s\| ==> s[i] > x;` | ✓ known |

`Join` is W1 on the ring (with `m` for `x`), then R6 twice: `hi` wraps forward past the end, as in
`Lookup` (or call `Lookup(nodes, m)`: its `ensures` are all the proof needs), and `lo` wraps the
other way. Work out which node is before `m` when `i == 0`.

## Traps

- **`lo` when `i == 0`.** `nodes[i - 1]` is "index out of range" there. No node is below `m`, so the
  node before `m` on the ring is the one before the wrap. Choosing `nodes[0]` (or `hi`) instead
  fails the movement `ensures`, with no related location inside a predicate.
- **The bound invariant goes first.** Without `0 <= i <= |nodes|` in `Join`, the forall
  invariant's `nodes[j]` is "index out of range", and the line `nodes' := nodes[..i] + [m] +
  nodes[i..];` gets one more error, "upper bound below lower bound or above length of sequence",
  at the first slice (2 errors in all).
- **A sorted sequence does not replace the forall invariant** (R3). `Incr(nodes)` gives facts about
  later elements from one known element; it says nothing about what the loop passed.
- **Keep the distance in case-split form.** The frozen `Dist` is
  `if n >= h then n - h else n - h + R`. With `(n - h) % R` instead, `Lookup` still verifies but
  `Join` runs out of resources (measured on the solution). Helpers you add should use `Dist`,
  not `%`.
- **No loop-free shortcut.** `n :| n in nodes && forall x :: x in nodes ==> Dist(h, n) <= Dist(h, x);`
  runs out of resources, and `var i :| …` with the scan's facts gives "cannot establish the
  existence of LHS values". Both need a proof that the value exists, which is what the loop gives.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| scan to the first element at or past `x` | `while i < \|s\| && s[i] < x invariant 0 <= i <= \|s\| … { i := i + 1; }` | R1 |
| everything passed is below `x` | `invariant forall j :: 0 <= j < i ==> s[j] < x` | R2 |
| after the scan | `i == \|s\| \|\| s[i] >= x` (the negated guard), known with no step | R1 |
| later elements of a sorted seq | from `Incr`/`Ascending`, with no step | R3 |
| insert `x` at index `i` | `s[..i] + [x] + s[i..]` | R4 |
| clockwise distance on a ring of size `R` | `if n >= h then n - h else n - h + R` (no `%`) | R5 |
| next element, wrapping past the end | `a := s[0]; if i < \|s\| { a := s[i]; }` | R6 |
| previous element, wrapping before the start | the same pattern the other way round | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
