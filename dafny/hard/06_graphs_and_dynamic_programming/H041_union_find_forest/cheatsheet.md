# H041 · Union-find with ranks and path compression: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `modifies`, loops with
invariants, arrays, sequences, `a[..]`, `old`, initializer lambdas `new T[n](i => e)`, ghost
predicates. From M020: a recursive function that peels off the last element. From M075: the
union-find model and the partition join `Join`. **New here:** ghost parameters and ghost
out-parameters, building a ghost sequence with `seq(n, i requires … => e)`, an induction lemma
with `{:induction false}`, a loop measure `decreases B - h[k]` from a ghost upper bound, and what a
caller knows after a call that modifies an array.

**The union-find forest model.** The elements are the naturals `0 .. n - 1`, split into disjoint
classes, as in M075. Here the classes are trees, stored in two arrays of length `n`:
`parent[x]` is `x`'s parent, and `x` is a **root** when `parent[x] == x`. Each tree is one class,
named by its root. `rank[x]` is a natural number that grows strictly from a child to its parent.
`root` is a **ghost** sequence (it exists only for the verifier): `root[x]` is the root of `x`'s
tree, so `x` and `y` are in the same class exactly when `root[x] == root[y]`.
`Valid(parent, rank, root)` holds when, for every `i < n`: `parent[i]` and `root[i]` are `< n`; `i`
has its parent's root (`root[parent[i]] == root[i]`); `root[i]` is its own parent; a node that is
its own parent is its own root; and `rank[parent[i]] > rank[i]` when `parent[i] != i`. The rank
condition rules out cycles, and it is what makes the walk up to a root stop. **Find** returns
`root[x]` and **compresses**: afterwards `parent[x]` is the root itself, so the next walk from `x`
takes one step. The ghost `root` does not change. **Union** merges the two classes and returns
the new ghost map `root'`. `Join(root, root', a, b)` says the classes of `root'` are those of
`root` with `a`'s and `b`'s merged. Union *should* link by rank (the root of lower rank goes
under the other, which keeps trees shallow), but the spec checks only `Valid` and `Join`: it
states correctness only and says nothing about running time (see Traps).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H041` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant, a lemma call, or the missing assignment |
| Related location: this proposition could not be proved (pointing into `Valid`) | the failing goal is `Valid(…)`; the part shown is its `forall` | find the one entry your code changed and check each condition there (rank, root) |
| cannot prove termination; try supplying a decreases clause for the loop | the guard (`parent[r] != r`) is not a comparison, so Dafny guessed no measure | `decreases B - rank[r]` with a ghost bound `B` (R4) |
| decreases expression must be bounded below by 0 at end of loop iteration | the measure is not known to be `>= 0` at the start of a pass | the bound lemma, called once before the loop (R4) |
| result of operation might violate subset type constraint for 'nat' | a difference of two `nat`s is used where a `nat` is expected and may be negative | a measure whose bound is proved (R4); see Traps |
| cannot prove termination; try supplying a decreases clause | a recursive call (a recursive `Find`) shrinks no measure; the frozen signature has no `decreases` | use a loop instead (Traps) |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` (here: `ra != rb` for `Link`, or a `Valid` the callee's `ensures` did not restate) | handle the case first, or add the fact to the callee's `ensures` (R5) |
| index out of range | an index, often `s[i]` inside a `seq(…)` lambda, is not known to be in range | `i requires 0 <= i < \|s\| => …` (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| out-parameter 'r', which is subject to definite-assignment rules, might be uninitialized at this return point | some path returns without assigning `r` (the empty stubs show it) | assign every out-parameter, ghost ones included |
| ghost variables such as root are allowed only in specification contexts | compiled code reads the ghost `root` (`r := root[x];`, `parent[x] := root[x];`); reported before verification | compute the value in code (walk to the root); keep `root` for specs and ghost lines (R1) |

---

## Part 1 · `MakeSets`

Statement: return fresh arrays `parent` and `rank` of length `n` (two different arrays) and a ghost
`root` with `Valid` and `root[i] == i` for every `i < n`: every element is its own class. The
ranks may start at any values, since a forest of roots has no parent-child pair to order.

### Ghost parameters and out-parameters

**R1 · `ghost s` / `returns (…, ghost t)`** changes the **goal list**. A ghost parameter is passed
by the caller and a ghost out-parameter returned to it, but neither exists at run time. Specs and
ghost code may read them; compiled code may not: `v := s[j];` is rejected before verification
("ghost variables such as s are allowed only in specification contexts"). An assignment to a
ghost out-parameter is ghost code, and ghost code may read compiled values (here `v`). A ghost
out-parameter must be assigned like any other. In the exercise, `root` is a ghost parameter of
`Find` and `Union`, a ghost out-parameter of `MakeSets`, and `root'` one of `Union`. Placeholders:
`a: array<nat>`, its contents as the ghost `s`, an index `j`.

| Experiment | Verifier |
|---|---|
| probe `assert v == s[j];` | ✓ known |
| off R1 `t := t + [v];` | ✗ postcondition `ensures v == s[j] && t == s + [v]` |

The probe works because `s == a[..]` is a `requires`: a ghost value can be tied to the array, and
compiled code reads the array.

### Building a ghost sequence in one line

**R2 · `seq(n, i requires R(i) => e)`** changes the **context**: afterwards the length is `n` and
element `i` is `e` for every `i < n`, with no loop. The lambda is checked on its own, so `s[i]`
inside it needs the `requires`, which must then hold for every `i < n`. `seq(n, i => i)` needs
none. In the exercise, `MakeSets` builds `root` this way, and `Link` builds `root'` from `root`.
Placeholders: a ghost `s: seq<nat>`, values `u`, `v` (rename every `u` to `v`).

| Experiment | Verifier |
|---|---|
| off R2 `requires 0 <= i < \|s\|` | ✗ index `=> if s[i] == u then v else s[i]);` |
| probe `assert forall i :: 0 <= i < \|s\| && s[i] != u ==> t[i] == s[i];` | ✓ known |

`new nat[n](i => i)` is the same idea for a compiled array (initializer lambdas, in
`ANNOTATION_EFFECTS.md`).

## Part 2 · `MaxRank` (milestone)

Statement: `MaxRank(s)` is the largest entry of `s`, and `0` for the empty sequence. Write it like
M020's `Sum`: compare the last element with `MaxRank` of the rest. It is a ghost function: it is
used only in a `decreases` clause and in a lemma. Dafny has no built-in `max`; write an `if`.

## Part 3 · `MaxRankBound` (milestone)

Statement: every entry of `s` is at most `MaxRank(s)`. With `{:induction false}` the induction is
yours: one recursive call.

### A bound by induction

**R3 · the recursive call `L(s[..|s| - 1]);`** changes the **context**: the lemma's `ensures` for
the prefix becomes known (the induction hypothesis). `{:induction false}` turns off Dafny's own
induction, so without the call the `ensures` fails. The verifier unfolds the function one level by
itself (the probe) and needs nothing else: an index `i < |s| - 1` of the prefix is the same element
of `s`. Placeholders: `Total(s)`, the sum of `s`, defined from `Total(s[..|s| - 1])`.

| Experiment | Verifier |
|---|---|
| off R3 `R3_below_total(s[..\|s\| - 1]);` | ✗ postcondition `ensures forall i :: 0 <= i < \|s\| ==> s[i] <= Total(s)` |
| probe `assert Total(s) == Total(s[..\|s\| - 1]) + s[\|s\| - 1];` | ✓ known |

State the bound for every index at once (`ensures forall i :: …`) and call it once, before the
loop that needs it (R4).

## Part 4 · `Climb` (milestone)

Statement: walk from `x` up the parent pointers to `x`'s root, changing nothing, and return it.
The second `ensures` (`r == x || rank[r] > rank[x]`) is what `Find`'s compression needs.

### A measure from a ghost bound

**R4 · `decreases B - h[k]`** changes the **goal list** of a loop: every pass must make the measure
smaller and keep it `>= 0`. A guard such as `up[k] != k` is not a comparison, so Dafny guesses no
measure and reports "cannot prove termination". Along the table, `h[k]` grows on every move, so
`Total(h) - h[k]` shrinks, and the R3 lemma, called once before the loop, says `h[k] <= Total(h)`
for every `k`, which keeps it `>= 0`. The bound may be ghost: `h` is a ghost parameter here.
In the exercise the heights are `rank`, and the bound is `MaxRank(rank[..])`. Placeholders: a
hill-climbing table `up` with heights `h` (`Climbs(up, h)`: moving from `i` to `up[i]` goes
strictly higher, unless `up[i] == i`, a peak).

| Experiment | Verifier |
|---|---|
| off R4 `R3_below_total(h);` | ✗ termination `decreases Total(h) - h[k]` |
| off R4 `decreases Total(h) - h[k]` | ✗ termination `while up[k] != k` |
| probe `assert h[up[k]] > h[k];` | ✓ known |

The probe is the "decreases" half, and it comes from `Climbs` with no step. Only the "bounded
below" half needs the lemma. The loop writes nothing, so every fact about the arrays (in the
exercise: `Valid`) stays known inside it with no invariant. W1 below adds the strict invariant.

## Part 5 · `Find`

Statement: return `root[x]` and compress (`parent[x] == r` afterwards), keeping `Valid` with the
same ghost `root`. It modifies `parent` only; `rank` is a different array (`parent != rank`), so it
keeps its contents.

### Writing one cell, and what a caller learns

**R5 · a call `M(a, …);` to a method that `modifies a`** changes the **context**: afterwards the
caller knows `M`'s `ensures` and nothing else about `a`, not even cells `M` did not write. Values
outside the heap (locals, ghost parameters) keep everything known about them. Inside the callee,
writing one cell makes `a[..]` equal to `old(a[..])` with that cell replaced (the first probe), and
a predicate over `a[..]` is re-proved from that. In the exercise: after `parent[x] := r`, `Valid`
is re-proved by itself, given `Climb`'s rank fact for the one changed entry. `Union` calls `Find`
twice: the second call keeps `Valid` and `root` only because `Find`'s `ensures` restates them,
and `ra == root[a]` survives (`ra` is a local, `root` a ghost value), while `parent[a] == ra`
does not. Placeholders: `Clear(a, j)` sets `a[j] := 0`; `AllBelow(s, n)`: every entry is below
`n`.

| Experiment | Verifier |
|---|---|
| off R5 `ensures AllBelow(a[..], a.Length)` | ✗ postcondition `ensures AllBelow(a[..], a.Length)` · ✗ precondition `Clear(a, k);` |
| probe `assert a[..] == old(a[..])[j := 0];` | ✓ known |
| probe `assert w == 0;` | ✓ known |
| probe `assert a[j] == 0;` | ✗ unknown |

`w` is a local copy of `a[j]` taken between the two calls: it keeps its value. The cell itself is
forgotten by the second call, although `Clear(a, k)` writes it only when `j == k`.

## Part 6 · `Link` (milestone)

Statement: given two different roots `ra` and `rb` (`root[ra] == ra`, `root[rb] == rb`), put the
root of lower rank under the other, add 1 to the upper root's rank when the ranks are equal, and
return `root'`: every element whose root was the lower root now has the upper one. Order the two
roots with a simultaneous assignment `lo, hi := hi, lo` (two separate assignments do not swap).
Then `Valid` and `Join` need no step: the verifier checks every condition of `Valid` at the one
changed parent and the one changed rank by itself. W2 below shows the shape: one compiled write,
one ghost line for the whole class.

## Part 7 · `Union`

Statement: merge the classes of `a` and `b` and return `root'` with `Valid` and
`Join(root, root', a, b)`. Two `Find` calls give the roots (R5). Equal roots: nothing to link,
`root' := root`, and `Join` holds because merging a class with itself changes nothing. Different
roots: `Link`. `Link`'s `Join` speaks of `ra` and `rb`; `Union`'s of `a` and `b`. The verifier
connects the two by itself, from `root[a] == ra` and `root[ra] == ra`.

### Worked combinations

**W1 · R3 + R4: climb and say how high the peak is.** The `ensures` `k == x || h[k] > h[x]` says
the peak is the start, or strictly higher. The invariant has the same shape. `h[k] >= h[x]`
would also hold, but it cannot tell "moved" from "stayed", and the strict fact is what a
compression needs: `parent[x] := r` keeps the rank condition only if `rank[r] > rank[x]` or
nothing changed.

| Experiment | Verifier |
|---|---|
| off W1 `invariant k == x \|\| h[k] > h[x]` | ✗ postcondition `ensures k == x \|\| h[k] > h[x]` |
| probe `assert h[k] > h[x];` | ✗ unknown |

The probe fails because `k` may be `x` (when `x` is a peak).

**W2 · R1 + R2: one compiled write, one ghost line.** The array gets one new cell,
`b[x] := v`; the ghost view `t` renames every entry equal to `x`'s old value. The old values are
read into compiled locals first (M075's snapshot); the ghost line reads them. In the exercise,
`Link` writes `parent[lo]` (and maybe `rank[hi]`), and the ghost `root'` moves the whole class of
`lo`.

| Experiment | Verifier |
|---|---|
| probe `assert u == s[x];` | ✓ known |
| off W2 `t := seq(\|s\|, i requires 0 <= i < \|s\| => if s[i] == u then v else s[i]);` | ✗ postcondition `ensures \|t\| == \|s\| && forall i :: 0 <= i < \|s\| ==> t[i] == (if s[i] == s[x] then s[y] else s[i])` |
| probe `assert t[x] == b[x];` | ✓ known |

The exercise combines them: R3 and R4 for the walk (`MaxRankBound`, `Climb`), W1's strict
invariant for compression, R5 for the two `Find` calls in `Union`, and R1, R2 and W2 for `Link`'s
`root'`.

## Traps

- **The nat-subtraction trap in the measure.** `decreases rank[root[x]] - rank[r]` looks natural,
  but nothing says `rank[r] <= rank[root[x]]`: Dafny reports "decreases expression must be bounded
  below by 0 at end of loop iteration" and "result of operation might violate subset type
  constraint for 'nat'". A global bound (`MaxRank(rank[..])`, R3 + R4) is proved once and works
  for every `r`.
- **Call the bound lemma once, before the loop.** Without it: "decreases expression must be
  bounded below by 0 at end of loop iteration", on the `decreases` line. State it for every index
  at once (`ensures forall i :: …`), so one call covers every `r` the loop visits.
- **`rank[r] >= rank[x]` is too weak.** Compression sets `parent[x] := r`, and `Valid` then needs
  `rank[r] > rank[x]` unless `r == x`. With the weak invariant, `Climb`'s second `ensures` fails
  (W1).
- **The ghost `root` cannot be read by code.** `r := root[x];` or `parent[x] := root[x];` is
  rejected before verification ("ghost variables such as root are allowed only in specification
  contexts"). Code finds the root by walking up; `root` is there so the spec can say which root.
- **No recursive `Find`.** A recursive call `Find(parent, rank, root, parent[x])` fails with
  "cannot prove termination; try supplying a decreases clause", and the frozen signature has no
  room for one. Walk in a loop (`Climb`).
- **`{:induction false}` on `MaxRankBound`.** Without it Dafny supplies the induction by itself and
  the lemma verifies with its recursive call deleted, so R3 is never practiced. Keep it.
- **Same roots first.** `Link` needs `ra != rb`. Calling it when `a` and `b` are already in one
  class fails with "a precondition for this call could not be proved". Handle `ra == rb` with
  `root' := root`.
- **The rank bump and the order both matter.** In the SKELETON's `Link` (bump only on a tie),
  dropping the bump or dropping the ordering of the roots makes `Link`'s `Valid` `ensures` fail:
  the new child would not be strictly lower than its parent.
- **Swap with one statement.** `lo, hi := hi, lo;` swaps. `lo := hi; hi := lo;` makes both equal
  to the old `hi`; then `Link` fails on its `Join` ensures.
- **The spec does not force union by rank or log-depth trees.** It requires only that ranks grow
  strictly toward a root, which is what termination needs. Any `Link` that keeps the new parent
  strictly above its new child verifies: always putting `ra` under `rb` and raising `rank[rb]` to
  `rank[ra] + 1` when it is not already above; even the exact inverse policy, the *higher*-rank
  root under the other with `rank[hi] := rank[lo] + 1` every time. Ranks can then climb to
  `n - 1` and trees become chains. A spec could force the policy (an `ensures` on how `rank`
  changes, or the classic `2^rank[r] <=` size of `r`'s class inside `Valid`); this one does
  not, so link by rank as the SKELETON says.
- **Compressing the whole path is optional.** The spec asks only that `parent[x]` points to the
  root afterwards. A second walk that resets every node on the path is the classic version and
  needs its own loop invariants.
- **`MakeSets`'s ranks can be anything.** A forest of single roots has no parent-child pair, so
  `rank := new nat[n];` with no initializer also verifies. `parent` needs `i => i`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a ghost parameter / out-parameter | `method M(…, ghost s: seq<nat>) returns (…, ghost t: seq<nat>)` | R1 |
| a whole ghost sequence in one line | `t := seq(\|s\|, i requires 0 <= i < \|s\| => if s[i] == u then v else s[i]);` | R2 |
| an array of `0, 1, …, n - 1` | `new nat[n](i => i)` | R2 |
| the largest entry of `s` | `if s[\|s\| - 1] > M(s[..\|s\| - 1]) then s[\|s\| - 1] else M(s[..\|s\| - 1])` | |
| a bound for every entry, by induction | `lemma {:induction false} L(s) ensures forall i :: … decreases \|s\| { if \|s\| > 0 { L(s[..\|s\| - 1]); } }` | R3 |
| a loop whose guard is not a comparison | `decreases B - h[k]`, with `B` a ghost bound and its lemma called before the loop | R4 |
| walk up to a root | `r := x; while parent[r] != r … { r := parent[r]; }` | R4 |
| "the end is the start, or strictly higher" | `invariant r == x \|\| rank[r] > rank[x]` | W1 |
| compress one node | `parent[x] := r;` after the walk | R5 |
| what a caller knows after `M(a, …)` | `M`'s `ensures` only; locals and ghost values keep their facts | R5 |
| order two values | `if rank[lo] > rank[hi] { lo, hi := hi, lo; }` | |
| one compiled write, a whole ghost class moved | `parent[lo] := hi;` then `root' := seq(…)` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
