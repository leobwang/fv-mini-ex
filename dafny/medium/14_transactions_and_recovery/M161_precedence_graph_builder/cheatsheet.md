# M161 · Build the precedence graph: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sequences
and slices `s[..k]`, datatypes with destructors (`h[i].t`) and discriminators (`a.Write?`).
**New here:** sets of pairs (`set<(nat, nat)>`), set comprehensions over positions, accumulating a
set in a loop with `g := g + {x}`, a set-valued spec function at a growing prefix, a helper ghost
function with a `requires`, and the invariant of an inner loop (also in M158).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M161` checks that. To try a SKELETON
checkpoint, copy `problem.dfy`, edit the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows after the loops does not imply `g == PrecEdges(h)` | an outer invariant that says what `g` is (R2) |
| this invariant could not be proved to be maintained by the loop, on the OUTER invariant | the inner loop changed `g`, and its invariant does not say what `g` is at its end | an inner invariant that restates the outer part (R4) |
| this invariant could not be proved to be maintained by the loop, on the inner invariant | one pass adds an element the invariant's set does not have (or misses one it has) | compare the added element with the comprehension's `:: F(a)` (R1) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass. On the inner invariant there are two causes: it lacks the outer part (at `i = 0` the helper is `{}`, so the rest must already be `g`), or it has the outer part but the outer invariant is missing, so nothing says what `g` is when the inner loop starts (this comes with the postcondition error) | the outer part in the inner invariant (R4); the outer invariant (R2) |
| index out of range (in a helper function's body) | an index `h[a]` or `h[j]` is not known to be in range there | a `requires` on the helper (R3) |
| function precondition could not be proved (related location: the helper's `requires`) | a use of the helper at arguments where its `requires` is not known | loop bounds that give it, or a different argument |

---

## Part 1 · `BuildPrecedence`

The domain. A history is a sequence of operations of several transactions,
run one at a time. Two operations conflict when they are of different transactions, on the same
key, and at least one writes. A serial order runs the same transactions one after another, and it is
conflict-equivalent to the history when it keeps every conflicting pair in the history's order; the
history is conflict-serializable when such a serial order exists. If an operation of `Ti` comes
before a conflicting operation of `Tj`, every conflict-equivalent serial order must run `Ti` before
`Tj`: that is the edge `(Ti, Tj)` of the precedence (or serialization) graph. A database tests
conflict serializability by building this graph and looking for a cycle. This exercise builds it; later problems use it.

Statement: return the set `g` of edges `(h[i].t, h[j].t)`, one for every pair of positions
`i < j` whose operations conflict. `g` is a `set`: an edge found twice is in it once, and the order
in which edges are added does not matter. `PrecEdges` is a `ghost function`, so the code computes
`g` with loops, calling the compiled `Conflict`, and `PrecEdges` appears only in invariants.

### Accumulating a set

**R1 · `g := g + {x}` under `invariant g == (set a | 0 <= a < i && P(a) :: F(a))`** changes the
**goal list**: the invariant says that `g` holds exactly the values `F(a)` of the positions `a`
already scanned that pass the test `P`. Set equality is proved member by member with no step, so
"the comprehension up to `i + 1` is the comprehension up to `i`, plus `F(i)` if `P(i)`" is known,
and adding `F(i)` when `P(i)` holds keeps the invariant. At `i = |s|` the invariant is the
postcondition. Placeholders: `s: seq<int>`, `P(a)` is `s[a] > 0`, `F(a)` is `s[a]`. In the
exercise, `F(a)` is a pair, the edge `(h[a].t, h[j].t)`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant g == (set a \| 0 <= a < i && s[a] > 0 :: s[a])` | ✗ postcondition `ensures g == Pos(s)` |
| probe `assert (set a \| 0 <= a < i + 1 && s[a] > 0 :: s[a]) == g + (if s[i] > 0 then {s[i]} else {});` | ✓ known |
| probe `assert s[i] in g;` | ✗ unknown |
| probe `assert s[i] > 0 ==> s[i] in g;` | ✓ known |

The first probe is the whole proof of one pass: the verifier sees it without help. The last two
show what the `if` changed: `s[i]` is in `g` only when it passed the test.

**R2 · `invariant g == Pos(s[..i])`** (a set-valued spec function at a growing prefix) changes the
**goal list** like R1, with the spec's own function in place of a written-out comprehension:
"`g` is the answer for the part already scanned". For a function whose body is a set
comprehension over positions, the verifier relates `Pos(s[..i + 1])` to `Pos(s[..i])` by itself,
and after the loop it knows `s[..|s|]` is `s`. No extensionality step is needed, unlike a
recursive function such as M020's `Sum` (`assert s[..i + 1][..i] == s[..i];`). Placeholders:
`s: seq<int>`, the spec function `Pos`. The two entries give the same error but differ in where
the bound lives: in R1 it is inside the comprehension (`a < i`, the shape of the inner helper), in
R2 it is a slice of the argument (`s[..i]`, the shape of the outer invariant, since `PrecEdges` is
fixed). In the exercise this is the outer invariant, with `PrecEdges` and the prefix `h[..j]`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant g == Pos(s[..i])` | ✗ postcondition `ensures g == Pos(s)` |
| probe `assert Pos(s[..i + 1]) == Pos(s[..i]) + (if s[i] > 0 then {s[i]} else {});` | ✓ known |
| probe `assert g == Pos(s[..\|s\|]);` | ✓ known |
| probe `assert s[..\|s\|] == s;` | ✓ known |

### A helper set for the inner loop

**R3 · `requires i <= |s| && j < |s|` on a helper ghost function** changes the **goal list**. The
body indexes `s[a]` and `s[j]`, and every index must be proved in range from what is known in the
body: the comprehension's range gives `a < i`, and the `requires` gives `i <= |s|` and `j < |s|`.
In exchange every use of the helper (in an invariant, an assert, an `ensures`) must prove the
`requires` at its arguments. Inside `for j := 0 to |s|` and `for i := 0 to j` the loop bounds give
it. Placeholders: `s: seq<int>`; `R3_Above(s, i, j)` pairs each of the first `i` values that is
larger than `s[j]` with `s[j]`.

| Experiment | Verifier |
|---|---|
| off R3 `requires i <= \|s\| && j < \|s\|` | ✗ index `set a \| 0 <= a < i && s[a] > s[j] :: (s[a], s[j])` |
| probe `ghost var bad := R3_Above(s, \|s\|, \|s\|);` | ✗ precondition `ghost var bad := R3_Above(s, \|s\|, \|s\|);` · ✗ precondition `requires i <= \|s\| && j < \|s\|` |

### Two loops

**R4 · the inner loop's invariant** changes the **goal list**. The inner loop assigns `g`, so at
its head the verifier forgets everything the outer invariant said about `g`. The inner invariant
must say what *all* of `g` is: the outer part, plus the inner progress. At the end of the inner
loop the progress is complete, and the result is the outer invariant one step on (known with no
step, as in R1). Without it, the error is reported on the **outer** invariant. Placeholders:
`s u: seq<int>`, the spec function `Cross(s, u)` (every pair of a value of `s` and a value of `u`),
the inner progress `set c | 0 <= c < b :: (s[i], u[c])`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant g == Cross(s[..i], u) + (set c \| 0 <= c < b :: (s[i], u[c]))` | ✗ invariant maintained `invariant g == Cross(s[..i], u)` |
| probe `assert g == Cross(s[..i + 1], u);` | ✓ known |

The probe is the seam between the two loops: right after the inner loop, the verifier already
knows the outer invariant at `i + 1`.

### Worked combination

**W1 · R1 + R3:** the inner loop on its own. One loop over the positions `i < j` collects the pairs
into the fixed position `j`. Its invariant is the R3 helper with the scanned bound `i` (the R1
shape), and the loop bounds (`0 <= i <= j`, with `requires j < |s|`) give the helper's `requires`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant g == R3_Above(s, i, j)` | ✗ postcondition `ensures g == R3_Above(s, j, j)` |

The exercise nests a W1-style loop (the edges into operation `j`, with `Conflict` as the test)
inside an R2-style loop over `j`, joined by an R4 inner invariant.

## Traps

- **The inner invariant must contain the outer part.** `g == (edges into j so far)` alone is false
  at `i = 0` unless `g` was empty ("could not be proved on entry"), and it loses the outer
  invariant ("maintained" on the outer one). Write `g == PrecEdges(h[..j]) + …`.
- **Edges point forward in time.** The edge is `(h[i].t, h[j].t)` with `i < j`: the earlier
  operation's transaction first. The reversed pair fails "maintained" on the inner invariant.
- **The helper needs a `requires`.** Without one its body's `h[a]` and `h[j]` are "index out of
  range". With `requires i <= j < |h|` every use inside the two loops is in range by the loop
  bounds.
- **`PrecEdges` is ghost.** `g := PrecEdges(h);` is rejected before verification ("a call to a
  ghost function is allowed only in specification contexts"). Call the compiled `Conflict` in code.
- **Copying the comprehension skips the exercise.** `g := set i, j | 0 <= i < j < |h| &&
  Conflict(h[i], h[j]) :: (h[i].t, h[j].t);` is compiled code (its range is bounded by positions)
  and verifies with no loop. The spec cannot ask for loops, so the GOAL's REVIEW RULE does: that
  line is not a solution. Write the two loops, as a builder that receives operations one at a time
  must.
- **No assert is needed, and that is not a mistake.** Unlike sums over prefixes (M020) or
  sequences built at the back (M158), set comprehensions over positions split at the last
  position by themselves. If something fails, the invariant is wrong, not a step missing.
- **Ranges in a comprehension must be bounded by positions.** `set t: nat | … :: t` over all
  transaction ids does not resolve ("the result of a set comprehension must be finite"). Range over
  positions `a` and project `h[a].t`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a set of edges | `set<(nat, nat)>`, start `g := {};` | R1 |
| add one edge | `g := g + {(x, y)};` | R1 |
| "g is exactly the values found so far" | `invariant g == (set a \| 0 <= a < i && P(a) :: F(a))` | R1 |
| "g is the answer for the prefix" | `invariant g == Spec(h[..j])` | R2 |
| a helper set with indices in range | `ghost function H(h: seq<T>, i: nat, j: nat): set<…> requires i <= j < \|h\| { set a \| 0 <= a < i && … :: … }` | R3 |
| the inner loop's invariant | `invariant g == (outer part) + (inner progress)` | R4 |
| one inner loop on its own | `for i := 0 to j invariant g == H(h, i, j) { if … { g := g + {…}; } }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
