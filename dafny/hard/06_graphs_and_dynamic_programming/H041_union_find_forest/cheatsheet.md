# H041 · Union-find with ranks and path compression: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `modifies`, loops with
invariants, arrays, sequences, `a[..]`, `old`, initializer lambdas `new T[n](i => e)`, ghost
predicates. From M020: a recursive function that peels off the last element. From M075: the
union-find model and the partition join `Join`. **New here:** ghost parameters and ghost
out-parameters (in the callee and at the call), building a ghost sequence with
`seq(n, i requires … => e)`, an induction lemma with `{:induction false}`, a measure
`decreases B - h[k]` from a ghost upper bound, for a loop and for a recursive lemma, what a
caller knows after a call that modifies an array, a declared type on a walk variable
(`var y: nat := x;`), and a loop that writes the array it walks (frame invariants, a ghost
trail).

**The union-find forest model.** The elements are the naturals `0 .. n - 1`, split into disjoint
classes, as in M075. Here the classes are trees, stored in two arrays of length `n`:
`parent[x]` is `x`'s parent, and `x` is a **root** when `parent[x] == x`. Each tree is one class,
named by its root. `rank[x]` is a natural number that grows strictly from a child to its parent.
`root` is a **ghost** sequence (it exists only for the verifier): `root[x]` is the root of `x`'s
tree, so `x` and `y` are in the same class exactly when `root[x] == root[y]`.
`Valid(parent, rank, root)` holds when, for every `i < n`: `parent[i]` and `root[i]` are `< n`; `i`
has its parent's root (`root[parent[i]] == root[i]`); `root[i]` is its own parent; a node that is
its own parent is its own root; and `rank[parent[i]] > rank[i]` when `parent[i] != i`. The rank
condition rules out cycles, and it is what makes every walk up to a root stop.

**Find** returns `r == root[x]` and **compresses the whole path**: every node on the way from `x`
up to `r` points at `r` afterwards, so the next walk from any of them takes one step. To say
"every node on the way", `Find` also returns a ghost sequence `path`, and
`PathUp(P, path, x, r)` says it is the walk `x, P[x], P[P[x]], …, r` in `P = old(parent[..])`, the
array before the call. Since a walk in `P` from `x` has no choice at any step, `path` must contain
every node on the way. Every node off `path` keeps its old parent. The ghost `root` does not
change.

**Union** merges the two classes and returns the new ghost map `root'`.
`Join(root, root', a, b)` says the classes of `root'` are those of `root` with `a`'s and `b`'s
merged. **Union by rank** puts the root of lower rank under the other and raises a rank only on
a tie. `ByRank(r0, r1, A, B)` states the rank half of it: between the ranks `r0` before and `r1`
after, a rank changes only when the old roots `A` and `B` differ and had equal ranks, and then
only at `A` or `B`, by exactly 1. The last `ensures` says every parent `Union` changes points at
the element's old root (a compression in `Find`) or its new root (the link). Together with
`Valid`, these leave one choice: the lower root goes under the higher one (on a tie, either one
goes under the other, whose rank goes up by 1).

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
| Related location: this proposition could not be proved (pointing into `Valid`, `PathUp` or `ByRank`) | the failing goal is that predicate; the part shown is the conjunct that failed | find the one entry your code changed and check each condition there |
| this invariant could not be proved to be maintained by the loop | the invariant holds on entry, but one pass of the body breaks it, or breaks it as far as the verifier knows | the lemma call or the other invariant that supplies the missing fact (in `Find`: `RankBelowRoot`, or the rank invariant) |
| Verification out of resource (`Name`) | the verifier spent its whole budget (`--resource-limit`) without finding a proof. It did **not** find the claim false. Here it usually means a missing invariant in `Find`'s second loop (the frame), or a `root'` or link that makes `Join` or `Valid` false in a way the solver cannot refute quickly | compare your invariants with the SKELETON's list; check the `root'` you build and which root goes under which. The reference solution verifies far below the limit |
| cannot prove termination; try supplying a decreases clause for the loop | the guard (`parent[r] != r`, `y != r`) is not a comparison Dafny can use, so it guessed no measure | `decreases B - rank[r]` with a ghost bound `B` (R4) |
| cannot prove termination; try supplying a decreases clause | a recursive call (in `RankBelowRoot`, or a recursive `Find`) shrinks no measure Dafny knows | a `decreases` clause on the lemma (R5); for `Find`, use a loop (Traps) |
| decreases expression must be bounded below by 0 (at end of loop iteration) | the measure is not known to be `>= 0` at the next pass or the recursive call | the bound lemma, called before the loop or the recursive call (R4, R5) |
| decreases expression might not decrease | the measure is not known to shrink: here, `y` is not known to be a non-root in range, so Valid gives no rank step | the invariant `y < parent.Length && root[y] == r`, with `y` declared `var y: nat := x;` (R7) |
| result of operation might violate subset type constraint for 'nat' | a difference of two `nat`s is used where a `nat` is expected and may be negative | a measure whose bound is proved (R4); see Traps |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` (here: `ra != rb` for `Link`, or a `Valid` the callee's `ensures` did not restate) | handle the case first, or add the fact to the callee's `ensures` (R6) |
| index out of range | an index, often `s[i]` inside a `seq(…)` lambda, is not known to be in range | `i requires 0 <= i < \|s\| => …` (R2) |
| index out of range, although an invariant says `y < parent.Length` | the walk variable was declared `var y := x;`, and Dafny inferred `int` for it: nothing says `y >= 0` (in `Find`: at `root[y]` in the invariant) | declare it `var y: nat := x;` (R7) |
| value does not satisfy the subset constraints of 'nat' | an `int` value is passed or stored where a `nat` is expected: here, an inferred-`int` walk variable passed to `PathUp` in an invariant | declare the local `: nat` (R7) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| out-parameter 'r', which is subject to definite-assignment rules, might be uninitialized at this return point | some path returns without assigning `r` (the empty stubs show it) | assign every out-parameter, ghost ones included |
| the method returns 2 values but is assigned to 1 variable (all return values must be assigned) | `var ra := Find(…);`: `Find` also returns the ghost `path`; reported before verification | `var ra, _ := Find(…);` (R1) |
| actual out-parameter 1 is required to be a ghost variable | the ghost `path` is assigned to a compiled variable declared earlier (`var p; r, p := Find(…);`) | declare it in the call (`var r, p := Find(…);`) or as `ghost var p;` (R1) |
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
ghost out-parameter is ghost code, and ghost code may read compiled values. A ghost
out-parameter must be assigned like any other. At the call, every out-parameter gets a name:
`w, u := Pick(…)`, or `var w2, _ := Pick(…)` to drop one. A name declared in the call for a ghost
out-parameter is a ghost local. The caller knows about it only what the callee's `ensures` say
(the step). In the exercise, `root` is a ghost parameter of every method, a ghost out-parameter
of `MakeSets`, and `root'` one of `Link` and `Union`; `Find` returns the ghost `path`, which
`Union` drops with `_`. Placeholders: `a: array<nat>`, its contents passed as the ghost `s`, an
index `j`; `Pick` returns `a[j]` and the ghost `s + [a[j]]`.

| Experiment | Verifier |
|---|---|
| off R1 `ensures t == s + [v]` | ✗ postcondition `ensures \|u\| == a.Length + 1 && u[a.Length] == w` |
| probe `var w2, _ := Pick(a, a[..], j);` | ✓ known |
| probe `assert w == a[j];` | ✓ known |

Without the step, `Pick` still verifies, but `R1_ghost` learns nothing about `u`. The second
probe works because `s == a[..]` is a `requires` of `Pick`: a ghost value can be tied to the
array, and compiled code reads the array.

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
used only in `decreases` clauses and in lemmas. Dafny has no built-in `max`; write an `if`.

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
loop or the recursive call that needs it (R4, R5).

## Part 4 · `Climb` (milestone)

Statement: walk from `x` up the parent pointers to `x`'s root, changing nothing, and return it.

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
exercise: `Valid`) stays known inside it with no invariant.

## Part 5 · `RankBelowRoot` (milestone)

Statement: a node that is not a root has a strictly smaller rank than its root:
`i == root[i] || rank[i] < rank[root[i]]`. `Valid` says this only for a node and its parent; the
root may be many steps up, so this is an induction along the path, and the path has no length
that shrinks.

### The same measure on a recursive lemma

**R5 · `decreases B - h[i]` on a lemma** changes its **goal list**: the recursive call must make
the measure smaller and keep it `>= 0`, exactly as a loop pass in R4. Without a `decreases`
clause Dafny tries the parameters themselves, and `up[i]` is not smaller than `i` in any sense it
knows. The bound lemma is called before the recursive call. The recursive call is the induction
hypothesis for `up[i]`; one more step up, from `Climbs`, gives the `ensures` for `i`. The lemma
walks to the peak by recursion instead of a loop and returns it (a lemma's out-parameter is
ghost). Its `ensures` has the shape "the start itself, or strictly higher", the shape
`RankBelowRoot` has too. Placeholders: the table `up` with heights `h`, as in R4.

| Experiment | Verifier |
|---|---|
| off R5 `decreases Total(h) - h[i]` | ✗ termination `k := R5_peak(up, h, up[i]);` |
| off R5 `R3_below_total(h);` | ✗ termination `k := R5_peak(up, h, up[i]);` |
| probe `assert h[k] > h[up[i]];` | ✗ unknown |
| probe `assert h[k] > h[i];` | ✓ known |

The first probe fails because the peak may be `up[i]` itself; the second holds either way, since
`h[up[i]] > h[i]`. In the exercise, `RankBelowRoot` recurses on `parent[i]` with
`decreases MaxRank(rank) - rank[i]`, and it needs no `{:induction false}`: Dafny's automatic
induction does not prove it.

## Part 6 · `Find`

Statement: return `r == root[x]` and the ghost `path` from `x` to `r` in the old array, make every
node of `path` point at `r`, keep every other parent, and keep `Valid` with the same ghost
`root`. It modifies `parent` only; `rank` is a different array (`parent != rank`), so it keeps its
contents.

### Writing cells, and what a caller learns

**R6 · a call `M(a, …);` to a method that `modifies a`** changes the **context**: afterwards the
caller knows `M`'s `ensures` and nothing else about `a`, not even cells `M` did not write. Values
outside the heap (locals, ghost values) keep everything known about them. Inside the callee,
writing one cell makes `a[..]` equal to `old(a[..])` with that cell replaced (the first probe), and
a predicate over `a[..]` is re-proved from that. A loop that writes `a` is the same: after the
loop, only its invariants are known about `a`. In the exercise: after `parent[y] := r`, `Valid`
is re-proved by itself, given `rank[r] > rank[y]` from `RankBelowRoot` for the one changed entry.
`Union` calls `Find` twice: the second call keeps `Valid` (with the same `root`) only because
`Find`'s `ensures` restates it, and `ra == root[a]` survives because `ra` is a local and `root` a
ghost value. Placeholders: `Clear(a, j)` sets `a[j] := 0`; `AllBelow(s, n)`: every entry is
below `n`.

| Experiment | Verifier |
|---|---|
| off R6 `ensures AllBelow(a[..], a.Length)` | ✗ postcondition `ensures AllBelow(a[..], a.Length)` · ✗ precondition `Clear(a, k);` |
| probe `assert a[..] == old(a[..])[j := 0];` | ✓ known |
| probe `assert w == 0;` | ✓ known |
| probe `assert a[j] == 0;` | ✗ unknown |

`w` is a local copy of `a[j]` taken between the two calls: it keeps its value. The cell itself is
forgotten by the second call, although `Clear(a, k)` writes it only when `j == k`.

### A declared type on a walk variable

**R7 · `var j: nat := x;`** changes the **context**: `j >= 0` is known at every point, the loop
head included. Without the type, Dafny infers one from **all** the uses of `j`, not only from
`x`. A comparison with `|up|` or `a.Length` (both `int`) or a walk `j := up[j]` makes `j` an
`int`, even though `x` and every value assigned to it are naturals. A loop forgets `j`'s value,
so inside it nothing says `j >= 0`, and `up[j]` is "index out of range" although the invariant
says `j < |up|`. The error does not mention the type. In the guide the step is the `: nat` line
alone: commented out, the declaration reads `var j := x;`. In the exercise the walk variable is
`Find`'s `y` (`Climb`'s `r` is an out-parameter, already declared `nat`). Placeholders: the
table `up`, with `AllBelow(up, |up|)`; the loop takes `n` steps.

| Experiment | Verifier |
|---|---|
| off R7 `: nat` | ✗ index `j := up[j];` · ✗ index `v := up[j];` |
| probe `assert 0 <= j;` | ✓ known |

With the step off, the probe fails too: that is the missing fact. An invariant `0 <= j` would
also supply it, but the type is shorter and holds everywhere.

`Find` is `Climb`, then a second walk that compresses as it goes: W1 below shows its shape on a
table that the loop does not write. In `Find` the loop writes the very array it walks, which
adds three invariants: `Valid` itself, "`y` still has its old parent" (so `next` is the old
parent), and "every path node has rank `<= rank[y]`" (so `next`, which is higher, is not on the
path, and the frame invariant still covers it).

## Part 7 · `Link` (milestone)

Statement: given two different roots `ra` and `rb` (`root[ra] == ra`, `root[rb] == rb`), put the
root of lower rank under the other, add 1 to the upper root's rank when the ranks are equal, and
return `root'`: every element whose root was the lower root now has the upper one. Order the two
roots with a simultaneous assignment `lo, hi := hi, lo` (two separate assignments do not swap).
Then every `ensures` (`Valid`, `Join`, `ByRank`, and "a changed parent points at the new root")
needs no step: the verifier checks each condition at the one changed parent and the one changed
rank by itself. W2 below shows the shape: one compiled write, one ghost line for the whole
class.

## Part 8 · `Union`

Statement: merge the classes of `a` and `b` and return `root'` with `Valid`,
`Join(root, root', a, b)`, `ByRank` for the old roots `root[a]` and `root[b]`, and every changed
parent pointing at an old or new root. Two `Find` calls give the roots: `var ra, _ := Find(…);`
(R1, R6). Equal roots: nothing to link, `root' := root`, and `Join` holds because merging a class
with itself changes nothing. Different roots: `Link`. `Link`'s `ensures` speak of `ra` and `rb`;
`Union`'s of `a` and `b`. The verifier connects the two by itself, from `root[a] == ra` and
`root[ra] == ra`, and `Find`'s `ensures` account for the compressions.

### Worked combinations

**W1 · R1 + R4 + R6: walk, mark, and keep a ghost trail.** Walk from `x` to a peak as in R4,
set `seen[k] := true` at every position passed, and extend the ghost trail `t` by a ghost line.
The loop writes `seen`, so after it only the invariants are known about `seen`: one says the
trail positions before `k` are marked, and a **frame invariant** says every cell off the trail
has its old value (`old(seen[i])`). Each is needed for its `ensures`. `Follows(up, t)` says the
trail follows the table. Placeholders: `up`, `h` as in R4, an array `seen: array<bool>`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall j :: 0 <= j < \|t\| - 1 ==> seen[t[j]]` | ✗ postcondition `ensures forall j :: 0 <= j < \|t\| - 1 ==> seen[t[j]]` |
| off W1 `invariant forall i :: 0 <= i < seen.Length && i !in t ==> seen[i] == old(seen[i])` | ✗ postcondition `ensures forall i :: 0 <= i < seen.Length && i !in t ==> seen[i] == old(seen[i])` |
| probe `assert seen[x];` | ✗ unknown |
| probe `assert x == k \|\| seen[x];` | ✓ known |

The first probe fails because `x` may be the peak, which is never marked (in `Find`, `r` keeps
its parent). In `Find`, `seen[k] := true` becomes `parent[y] := r`, the trail is `path`, and
`Follows` with its two ends is `PathUp`.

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

The exercise combines them: R3 and R4 for the walk up (`MaxRankBound`, `Climb`), R5 for
`RankBelowRoot`, W1 plus `RankBelowRoot` and R7 for `Find`'s compression, R1 and R6 for the two `Find`
calls in `Union`, and R2 and W2 for `Link`'s `root'`.

## Traps

- **The nat-subtraction trap in the measure.** `decreases rank[root[x]] - rank[r]` looks natural,
  but nothing says `rank[r] <= rank[root[x]]`: Dafny reports "decreases expression must be bounded
  below by 0 at end of loop iteration" and "result of operation might violate subset type
  constraint for 'nat'". A global bound (`MaxRank(rank[..])`, R3 + R4) is proved once and works
  for every `r`.
- **Call the bound lemma before the loop, or before the recursive call.** Without it: "decreases
  expression must be bounded below by 0", on the `decreases` line of `Climb` and `Find`'s loop,
  or at `RankBelowRoot`'s recursive call. State it for every index at once
  (`ensures forall i :: …`), so one call covers every node visited.
- **`Valid` gives the rank step for a parent only.** `parent[y] := r` keeps `Valid` only if
  `rank[r] > rank[y]`, and `r` may be many steps above `y`. Without the `RankBelowRoot` call in
  the loop: "this invariant could not be proved to be maintained by the loop" on `Valid`.
- **A loop that writes `parent` forgets `parent`.** Only its invariants survive a pass. That is why
  `Find`'s second loop restates `Valid`, says which cells are already compressed, and needs a
  frame invariant for the rest. Without the frame invariant: "Verification out of resource
  (Find)". Without the rank invariant, `next` might be on the path already, and "y still has its
  old parent" is not maintained.
- **Compressing `x` alone is not enough.** `parent[x] := r` with `path := [x, r]` fails the
  `PathUp` `ensures`: the old parent of `x` need not be `r`. Every node on the way must be
  compressed, and the ghost `path` must name them.
- **The ghost `root` cannot be read by code.** `r := root[x];` or `parent[x] := root[x];` is
  rejected before verification ("ghost variables such as root are allowed only in specification
  contexts"). Code finds the root by walking up; `root` is there so the spec can say which root.
- **Bind both results of `Find`.** `var ra := Find(…);` is rejected before verification ("the
  method returns 2 values but is assigned to 1 variable"). Write `var ra, _ := Find(…);`. A
  compiled variable declared earlier cannot receive the ghost `path` ("actual out-parameter 1 is
  required to be a ghost variable").
- **`var y := x;` is not a `nat`.** Dafny infers a local's type from all its uses, and in
  `Find`'s second loop (`y < parent.Length`, `next := parent[y]; y := next;`) it infers `int`.
  Then "index out of range" at `root[y]` in the invariant `y < parent.Length && root[y] == r`,
  which looks impossible. Write `var y: nat := x;` (R7).
- **No recursive `Find`.** A recursive call `r, p := Find(parent, rank, root, parent[x])` fails
  with "cannot prove termination; try supplying a decreases clause", and the frozen signature has
  no room for one. Walk in loops (`Climb`, then the compression loop).
- **`{:induction false}` on `MaxRankBound`.** Without it Dafny supplies the induction by itself and
  the lemma verifies with its recursive call deleted, so R3 is never practiced. Keep it.
- **Same roots first.** `Link` needs `ra != rb`. Calling it when `a` and `b` are already in one
  class fails with "a precondition for this call could not be proved". Handle `ra == rb` with
  `root' := root`.
- **The rank bump and the order both matter.** In the SKELETON's `Link` (bump only on a tie),
  dropping the bump or dropping the ordering of the roots makes `Link`'s `Valid` `ensures` fail:
  the new child would not be strictly lower than its parent.
- **The spec checks the rank policy.** A `Link` that keeps the new parent above its new child by
  another rule fails `ByRank`: for example, always putting `ra` under `rb` and raising `rank[rb]`
  to `rank[ra] + 1` when needed, or putting the higher-rank root under the other with the new
  parent's rank set to the child's + 1. When the two ranks differ, each raises a rank by 2 or
  more. The
  spec does not state the classic consequence (a root of rank `k` has at least `2^k` elements, so
  trees have logarithmic height); that is a theorem about this policy, not part of it.
- **Swap with one statement.** `lo, hi := hi, lo;` swaps. `lo := hi; hi := lo;` makes both equal
  to the old `hi`; then `Link` ends with "Verification out of resource (Link)".
- **`MakeSets`'s ranks can be anything.** A forest of single roots has no parent-child pair, so
  `rank := new nat[n];` with no initializer also verifies. `parent` needs `i => i`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: look for the missing fact, not a bug in the statement. "Verification out of resource"
  means the same, after a longer search.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a ghost parameter / out-parameter | `method M(…, ghost s: seq<nat>) returns (…, ghost t: seq<nat>)` | R1 |
| call it, dropping the ghost result | `var v, _ := M(…);` (or `var v, t := M(…);`: `t` is a ghost local) | R1 |
| a whole ghost sequence in one line | `t := seq(\|s\|, i requires 0 <= i < \|s\| => if s[i] == u then v else s[i]);` | R2 |
| an array of `0, 1, …, n - 1` | `new nat[n](i => i)` | R2 |
| the largest entry of `s` | `if s[\|s\| - 1] > M(s[..\|s\| - 1]) then s[\|s\| - 1] else M(s[..\|s\| - 1])` | |
| a bound for every entry, by induction | `lemma {:induction false} L(s) ensures forall i :: … decreases \|s\| { if \|s\| > 0 { L(s[..\|s\| - 1]); } }` | R3 |
| a loop whose guard is not a comparison | `decreases B - h[k]`, with `B` a ghost bound and its lemma called before the loop | R4 |
| walk up to a root | `r := x; while parent[r] != r … { r := parent[r]; }` | R4 |
| induction along a path up | `decreases B - h[i]` on the lemma; bound lemma, then `L(…, up[i]);` | R5 |
| "the end is the start, or strictly higher" | `ensures k == i \|\| h[k] > h[i]` | R5 |
| what a caller knows after `M(a, …)` | `M`'s `ensures` only; locals and ghost values keep their facts | R6 |
| a loop that writes an array | invariants for the written cells, plus a frame: `forall i :: … && i !in t ==> a[i] == old(a[i])` | W1 |
| a ghost trail of a walk | `t := [x];` before, `t := t + [next];` in the body | W1 |
| a walk variable | `var y: nat := x;` (the type: without it `y` may be inferred `int`) | R7 |
| compress the whole path | second walk from `var y: nat := x;`: `next := parent[y]; parent[y] := r; path := path + [next]; y := next;` | W1, R7 |
| order two values | `if rank[lo] > rank[hi] { lo, hi := hi, lo; }` | |
| one compiled write, a whole ghost class moved | `parent[lo] := hi;` then `root' := seq(…)` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
