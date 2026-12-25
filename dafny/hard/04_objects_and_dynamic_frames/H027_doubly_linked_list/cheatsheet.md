# H027 · Doubly linked list with removal by handle: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, constructors, methods, lemmas, `requires`/`ensures`,
`modifies`, `old(e)`, `fresh(o)`, sequences and slices, recursive functions; and H026's spine
shape: a ghost sequence of the chain's nodes, a footprint `Repr` that contains them, an invariant
that reads only `this, Repr`, ghost updates, a fresh node added to `Repr`, nullable references
(`DNode?`). **New here:** a predicate whose frame is a sequence of objects (`reads N`), links in
both directions, a ghost parameter that says where a handle sits, naming a neighbour so that Dafny
applies a link fact to it, why "no node occurs twice" keeps the other links when one node is
written, the sequence without one element, `N[..i] + N[i + 1..]`, a field frame over a sequence
(``reads N`val``), and induction on a sequence for a function that reads the heap.

**Terms.** A `DNode?` is a reference that is either a `DNode` or `null`; reading or writing a field
through it needs it to be known non-null. The **spine** `Nodes` is the ghost `seq<DNode>` of the
list's nodes, front first; `Contents` is the ghost `seq<int>` of their values, what a client reasons
about; `Repr` is the ghost **footprint**, a `set<object>` holding the list object and every node it
owns. `Vals(N)` is the sequence of the values of the nodes of `N`: `Vals([]) == []` and otherwise
`Vals(N) == [N[0].val] + Vals(N[1..])`. Its **field frame** `` N`val `` means it reads the `val`
field of the nodes of `N` and no other field. A **handle** is a node reference that a caller keeps
(`PushFront` and `PushBack` return one) and later passes back to `Remove`. A **ghost parameter**
(`ghost i: nat`) is an argument that exists only for the verifier: contracts and asserts may use
it, compiled code may not branch on it. The **neighbours** of `N[i]` are `N[i - 1]` (in front) and
`N[i + 1]` (behind). **O(1)** means a fixed number of steps whatever the list's length: no loop and
no recursive method. A **milestone** is a helper lemma below the class: its statement is given, its
body is a hole, and you may change or delete it.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H027` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, then "this proposition could not be proved" on one conjunct of `Valid()` or `Linked`) | at the end of the method, that part of the invariant is false or unknown | the pointer write or ghost update that re-establishes it; for the links part in `PopFront` and `Remove`, also the neighbour facts (R2); for the values part in `PushBack` and `Remove`, a milestone call (R6, W3) |
| the same, in a lemma, on its own `ensures` | the lemma's statement does not follow from its body | the missing case, sequence equation or lemma call (R6, R7) |
| assignment might update an object not in the enclosing context's modifies clause | a write through `p` (or `q`, or the new head) that `modifies Repr` does not cover, because `p` is not known to be a node of the list | name the neighbour first: `assert p == (if k == 0 then null else C[k - 1]);` (R2) |
| target object might be null | a field read or write through a `DNode?` that is not known to be non-null | a case split on `null` (W2) |
| insufficient reads clause to read field | a predicate reads a field of an object outside its `reads` frame | `reads C` for a sequence `C` of objects (R1); in the exercise the frames are frozen |
| assertion might not hold | the asserted fact is not known at that point | the step that would supply it |
| Verification out of resource | the verifier gave up within the resource limit, usually while searching for a sequence fact nobody named | the lemma call or sequence equation that names it (in `ValsSplit`: the `ValsAppend` call) |
| out-parameter 'n', which is subject to definite-assignment rules, might be uninitialized at this return point | the method returns without assigning its result (the stub's empty bodies) | assign it (`n := new DNode(x);`) |
| assignment to non-ghost field is not allowed in this context, because the statement is in a ghost context | compiled code branches on the ghost parameter `i` (`if i == 0 { head := q; }`) | branch on a real value: `if p == null` |

---

## Part 1 · the constructor

Statement: `ensures Valid() && fresh(Repr) && Contents == [] && Nodes == []`. Set `head` and `tail`
to `null`, then every ghost field: `Nodes` and `Contents` empty, `Repr := {this}`. `this` is new, so
`fresh(Repr)` holds. An empty `Nodes` makes all three parts of `Linked` hold at once (no two nodes
to compare, no consecutive pair, and the `N == []` branch of the ends part), and `Vals([])` is `[]`
by one unfolding. The SKELETON names the parts of `Valid` and `Linked` that the checkpoints use;
the checkpoints are measured on the solution.

## Part 2 · `PushFront` and `PushBack`

Statement: add `x` at the front (at the back) and return the new node `n`; afterwards `Valid()`,
`fresh(Repr - old(Repr))`, `Contents == [x] + old(Contents)` and `Nodes == [n] + old(Nodes)` (the
mirror for `PushBack`). The body is H026's `Enqueue` with one more pointer: the old end node gets a
link back to `n`. The case split on an empty list is the one W2 uses (Part 3). `PushFront` gets the
values part for free; `PushBack` needs the milestone `ValsAppend` (Part 5).

### A frame that is a sequence of objects

**R1 · `reads C`** on a predicate, with `C` a sequence of objects, changes the **goal list** and the
**context**. The goal: the body may read fields only of the objects in `C`. The context:
`Coupled(C)` depends only on the cars of `C`, so a write to an object that is not in `C` keeps it.
A car from `new` is in no sequence the method was given, so writing its fields keeps `Coupled(C)`
with no `requires`, and `[n] + C` has no repeated car. In the exercise `Linked(N, head, tail)` has
the frame `reads N`, and `Valid()` may call it because its footprint part puts every node of
`Nodes` in `Repr` first. Placeholders: a `Car` with fields `w: int`, `fore: Car?` (the car in
front), `aft: Car?` (the car behind); `Coupled(C)` says consecutive cars point at each other both
ways and the ends are `null`; `Unique(C)` says no car occurs twice.

| Experiment | Verifier |
|---|---|
| probe `ghost predicate NoFrame(C: seq<Car>) { forall k :: 0 <= k < \|C\| ==> C[k].w == 0 }` | ✗ unknown |
| off R1 `requires x !in C` | ✗ postcondition `ensures Coupled(C)` |
| probe `assert n !in C;` | ✓ known |
| probe `assert Unique([n] + C);` | ✓ known |

`NoFrame` has no `reads` clause, and Dafny rejects it with "insufficient reads clause to read field".
Without `x !in C`, `x` may be a car of the train, and writing `x.aft` may break a coupling. The
probes in `R1_fresh` show what freshness gives for free: `n` is in no given sequence, so `[n] + C`
keeps "no repeats". That is why `PushFront` needs no assert for `Linked`'s distinctness part.

### A field frame over a sequence

**R5 · `` reads C`w ``** on a function, with `C` a sequence of objects, changes the **context**:
the function depends only on the `w` field of the cars of `C`. After a write to any other field
(`aft`, `fore`) of any car, even a car of `C`, `Weight(C)` keeps its value with no step. The
whole-object frame `reads C` forgets the value after any write to a car of `C`. Writing `w` itself
changes `Weight(C)`, as it should. Placeholders: `Weight(C)` is the total load of the cars of `C`,
by recursion from the front car, with the frame `` C`w ``; `WeightWide(C)` is the same total with
the frame `reads C`.

| Experiment | Verifier |
|---|---|
| probe `assert WeightWide(C) == old(WeightWide(C));` | ✗ unknown |
| probe `C[j].w := C[j].w + 1;` | ✗ postcondition `ensures Weight(C) == old(Weight(C))` |

In the exercise `Vals(N)` has the frame `` N`val ``, so every link write in every method leaves
`Vals` of every spine unchanged. That is why `PushFront`'s values part needs no lemma:
`Vals([n] + Nodes)` unfolds once to `[n.val] + Vals(Nodes)`, and `Vals(Nodes)` survived
`head.prev := n`. Measured on a scratch copy of the solution with `Vals`'s frame widened to
`reads N`: 3 errors, postconditions on `Valid`'s values part in `PushBack`, `PopFront` and
`Remove`. `PushFront` still verifies: its only write to an old node is to `Nodes[0]`, and
`Vals(Nodes)` unfolds into `Nodes[0].val` (not written) and `Vals(Nodes[1..])`, whose frame does
not contain `Nodes[0]` because no node occurs twice (R3).

## Part 3 · `PopFront`

Statement: return `x == old(Contents)[0]` and remove the first node; `Contents` and `Nodes` lose
their first element. Read `head.val`, name the node behind `head` (R2), follow it, and fix the new
front: `tail := null` when the list became empty, otherwise `head.prev := null`.

### Naming a neighbour

**R2 · `assert p == (if k == 0 then null else C[k - 1]);`** changes the **context**. The ghost
parameter `k` says where the handle `c` sits (`C[k] == c`). `Coupled` holds the fact "`c.fore` is
`C[k - 1]`" as a `forall` over all positions, but Dafny uses a `forall` only on terms that occur in
the proof, and the code reads `c.fore`, which does not have the `forall`'s shape `C[j + 1].fore`.
The assert names `C[k - 1]`; from then on `p` is known to be a car of `C`, so `p` is in `R`.
Placeholders: method `R2_name` with a train `C`, ghost index `k`, the handle `c`, and a ghost set `R`
that holds every car of `C` (as `Repr` does in the exercise).

| Experiment | Verifier |
|---|---|
| probe `assert p == null \|\| p in R;` | ✗ unknown |
| off R2 `assert p == (if k == 0 then null else C[k - 1]);` | ✗ postcondition `ensures p == null \|\| p in R` |

The probe is the gap: right after `p := c.fore`, Dafny does not know `p` is in `R`. In the exercise
this gap shows as "assignment might update an object not in the enclosing context's modifies
clause" at the first write through the neighbour (`head.prev := null` in `PopFront`, `p.next := q`
and `q.prev := p` in `Remove`). The `null` case comes from the ends part, not the links part: the
front car's `fore` is `null` (in the exercise, `head.prev == null` and `tail.next == null`).

### No node occurs twice

**R3 · `Unique(C)`** (no repeated object) changes the **context**: writing a field of `C[j]` changes
that field of no other `C[k]`, because `C[k] != C[j]`. Without it, `C[j]` might also be a later car
of the train, and the write would break that car's link too. A different field is never affected.
Placeholders: method `R3_unique` writes `C[j].aft := null` with `modifies C[j]`.

| Experiment | Verifier |
|---|---|
| off R3 `requires Unique(C)` | ✗ postcondition `ensures forall k :: j < k < \|C\| - 1 ==> C[k].aft == C[k + 1]` |
| probe `assert C[j + 1].fore == C[j];` | ✓ known |

In the exercise this is `Linked`'s distinctness part, `forall a, b :: 0 <= a < b < |N| ==> N[a] !=
N[b]`. It is frozen, and it is load-bearing. Measured on a scratch copy of the solution with that
part replaced by `true`: 3 errors, postconditions on `Linked`'s links part, one in `PopFront` and
two in `Remove`. `PushFront` and `PushBack` still verify: their only writes to old nodes are to an
end node, and the new node is fresh (R1).

### Worked combination

**W2 · R2 + a case split on `null`:** a train object drops its last car. The car in front of the
last one is named first (R2, an ordinary line here); it becomes the new back car, and its `aft` must
be cleared, but only when it exists: with one car the train becomes empty and both ends become
`null`. Placeholders: class `W2_Train` with `front`, `back`, ghost `Cars` and `Repr`, and the
invariant `Inv()` (footprint, `Coupled(Cars)`, `Unique(Cars)`, and the ends).

| Experiment | Verifier |
|---|---|
| off W2 `front := null;` | ✗ postcondition `(if Cars == [] then front == null && back == null` |
| off W2 `p.aft := null;` | ✗ postcondition `(C != [] ==> C[0].fore == null && C[\|C\| - 1].aft == null)` |
| probe `p.aft := null;` | ✗ unknown |

The probe writes `p.aft` without the case split; it fails with "target object might be null".
Measured on a scratch copy: without the naming assert, `DropLast` gives 2 errors, "assignment might
update an object not in the enclosing context's modifies clause" at `p.aft := null;` and a
postcondition on `Coupled`'s links part. `PopFront` is the same shape at the front end.

## Part 4 · `Remove`

Statement: `requires Valid() && i < |Nodes| && Nodes[i] == n`; afterwards `Valid()`,
`fresh(Repr - old(Repr))`, and `Contents` and `Nodes` without element `i`
(`old(Nodes)[..i] + old(Nodes)[i + 1..]`). No search: the ghost `i` tells the verifier where `n` is,
and the code finds the neighbours through `n.prev` and `n.next`. Name both neighbours before any
write (R2), unlink with two case splits (W2's shape), do the ghost updates, and call the milestone
`ValsDrop` for the values part (Part 5).

### The sequence without one element

**R4 · `C[..k] + C[k + 1..]`** changes the **context** with no step: its length is `|C| - 1`, index
`j < k` is `C[j]`, index `j - 1` for `j > k` is `C[j]`, it has no repeats when `C` has none, and
`C[k]` is not in it. Placeholders: lemma `R4_drop` over a train `C` with no repeats and `k < |C|`.

| Experiment | Verifier |
|---|---|
| probe `assert \|C[..k] + C[k + 1..]\| == \|C\| - 1;` | ✓ known |
| probe `assert forall j :: 0 <= j < k ==> (C[..k] + C[k + 1..])[j] == C[j];` | ✓ known |
| probe `assert forall j :: k < j < \|C\| ==> (C[..k] + C[k + 1..])[j - 1] == C[j];` | ✓ known |
| probe `assert Unique(C[..k] + C[k + 1..]);` | ✓ known |
| probe `assert C[k] !in C[..k] + C[k + 1..];` | ✓ known |

So the links of the new spine need no `forall` statement in `Remove`. For a consecutive pair `k`,
`k + 1` of the new spine there are three cases: both before `i` (an old pair), the pair that
straddles the gap (`N[i - 1]`, `N[i + 1]`, linked by the two writes), and both after `i` (an old
pair, shifted by one). Dafny works out all three by itself once the neighbours are named (R2) and
no node occurs twice (R3). These facts are about positions only. The VALUES are another matter:
`Vals` is recursive, so `Vals(N[..i] + N[i + 1..])` needs the milestones (Part 5).

### Worked combination

**W1 · R2 + R3 + R4:** put a fresh car `n` behind the car `c`, which sits at ghost index `k`. Name
the car behind `c` before any write (R2), couple `n` both ways, then `c.aft` and (when there is
one) the next car's `fore`. Every other coupling survives because the train has no repeats (R3),
and the new train `D` is two slices with `n` in between (R4).

| Experiment | Verifier |
|---|---|
| off W1 `n.aft := q;` | ✗ postcondition `ensures Coupled(D) && Unique(D)` |
| off W1 `q.fore := n;` | ✗ postcondition `ensures Coupled(D) && Unique(D)` |

Both point at `Coupled`'s links part. Measured on a scratch copy: without the naming assert
`assert q == (if k == |C| - 1 then null else C[k + 1]);`, 3 errors: "assignment might update an
object not in the enclosing context's modifies clause" at `q.fore := n;`, and postconditions on
`Coupled`'s links part and on its ends part. `Remove` is the reverse operation: two neighbours named,
two writes that bridge the gap, and the spine loses one element instead of gaining one.

## Part 5 · the milestones `ValsAppend`, `ValsSplit`, `ValsDrop`

Statements: `ValsAppend(A, B)`: `Vals(A + B) == Vals(A) + Vals(B)`. `ValsSplit(N, k)` (for
`k <= |N|`): `Vals(N[..k]) == Vals(N)[..k]` and `Vals(N[k..]) == Vals(N)[k..]`. `ValsDrop(N, i)`
(for `i < |N|`): `Vals(N[..i] + N[i + 1..]) == Vals(N)[..i] + Vals(N)[i + 1..]`. `PushBack` calls
`ValsAppend` with `B == [n]`; `Remove` calls `ValsDrop`. All three are facts about sequences and
the `val` fields; no method body is involved, and each fails with an empty body (`ValsSplit`'s
runs out of resources).

### Induction on a sequence

**R6 · induction on `A`** for a function defined by recursion from the front changes the **goal
list**: two cases, `A == []` and `A != []`; in the second the lemma's own statement for `A[1..]` is
available by a recursive call. Each case also needs a sequence equation said out loud: Dafny does
not see that `[] + B` is `B`, or that `(A + B)[1..]` is `A[1..] + B`, until an assert names it.
The guide lemma carries `{:induction false}`, which turns off Dafny's automatic induction, so that
the recursive call is a step you can toggle. Placeholders: lemma `R6_append` about `Weight`.

| Experiment | Verifier |
|---|---|
| off R6 `assert A + B == B;` | ✗ postcondition `ensures Weight(A + B) == Weight(A) + Weight(B)` |
| off R6 `assert (A + B)[1..] == A[1..] + B;` | ✗ postcondition `ensures Weight(A + B) == Weight(A) + Weight(B)` |
| off R6 `R6_append(A[1..], B);` | ✗ postcondition `ensures Weight(A + B) == Weight(A) + Weight(B)` |

In the exercise `ValsAppend` has no `{:induction false}`, and the measured result differs in one
place: with the two asserts in place, Dafny's automatic induction makes the recursive call by
itself, so the solution's explicit call is not needed (it is there for clarity). Without either
assert: 1 postcondition error.

### A sequence as two slices

**R7 · `assert C == C[..k] + C[k..];`** changes the **context**: a lemma about a concatenation (R6)
now applies to `C` itself, because `Weight(C)` and `Weight(C[..k] + C[k..])` become the same term.
Placeholders: lemma `R7_split`.

| Experiment | Verifier |
|---|---|
| off R7 `assert C == C[..k] + C[k..];` | ✗ postcondition `ensures Weight(C) == Weight(C[..k]) + Weight(C[k..])` |
| off R7 `R6_append(C[..k], C[k..]);` | ✗ postcondition `ensures Weight(C) == Weight(C[..k]) + Weight(C[k..])` |

In `ValsSplit` the length `ensures` of `Vals` (`|Vals(N)| == |N|`) then cuts `Vals(N)` at `k`.
Measured on a scratch copy: without the slice equation, 1 postcondition error; without the
`ValsAppend` call, "Verification out of resource".

### Worked combination

**W3 · R6 + R7:** the weight of the train without car `k`. R6 on the two slices around `k`, and R7
at `k`; the piece `C[k..]` then unfolds once by itself into `C[k].w` and the rest, `C[k + 1..]`.
Placeholders: lemma `W3_drop`.

| Experiment | Verifier |
|---|---|
| off W3 `R6_append(C[..k], C[k + 1..]);` | ✗ postcondition `ensures Weight(C[..k] + C[k + 1..]) == Weight(C) - C[k].w` |
| off W3 `R7_split(C, k);` | ✗ postcondition `ensures Weight(C[..k] + C[k + 1..]) == Weight(C) - C[k].w` |

`ValsDrop` has the same shape over sequences of values instead of sums. Measured on the solution:
a second `ValsSplit` at `i + 1` is not needed, for the same reason (one unfolding of `Vals(N[i..])`).

## Traps

- **O(1) is a rule.** `while`, `for` and `decreases` are BANNED, which rules out loops. A
  recursive method is ruled out only by the card: Dafny infers its `decreases` from the
  parameters, so the checker cannot catch it. `Remove` must not search for `n`: the ghost `i` is
  there so that it need not. Lemmas may recurse; they never run.
- **The ghost `i` is for the proof only.** `if i == 0 { head := q; }` is rejected before
  verification ("assignment to non-ghost field is not allowed in this context, because the
  statement is in a ghost context"). Test the real pointer: `if p == null`.
- **Name the neighbours before you write.** Without the asserts, Dafny does not know that `n.prev`
  and `n.next` are nodes of the list, so it does not know they are in `Repr`, and every write
  through them is "assignment might update an object not in the enclosing context's modifies
  clause" (R2). Name them right after reading them: moved after the writes, the asserts come too
  late (measured: 2 errors, the modifies errors at `p.next := q` and `q.prev := p`).
- **Which part gives which neighbour.** A neighbour that exists comes from `Linked`'s links part;
  a `null` neighbour comes from its ends part (`head.prev == null`, `tail.next == null`). The
  assert covers both in one `if … then null else …`.
- **Both directions.** Every relink writes two fields: `PushFront` sets `n.next` and the old
  head's `prev`, `Remove` sets `p.next` and `q.prev`. Forgetting one fails `Linked`'s links part.
- **The ends.** `Linked` wants `head.prev == null` and `tail.next == null`. `PopFront` must clear
  the new head's `prev`; an emptied list needs both `head` and `tail` null.
- **Vals peels from the front.** `Vals([n] + N)` and `Vals(N[1..])` are one unfolding away, so
  `PushFront` and `PopFront` need no lemma. `Vals(N + [n])` and `Vals(N[..i] + N[i + 1..])` are
  not: they need induction, which is what the milestones are for.
- **Link writes keep `Vals`.** Its frame is `` N`val `` (R5), so a milestone call about `Vals` may
  stand before or after the pointer writes; in `Remove` the solution calls `ValsDrop` last.
- **Removed nodes and `Repr`.** The solution leaves `n` in `Repr`. `Repr := Repr - {n};` also
  verifies, because no node occurs twice, so `n` is in no position of the new `Nodes`. Either way the
  handle is no longer in `Nodes`, and `Remove` cannot be called with it again.
- **Distinctness is frozen and needed.** It is what keeps every other link when one node is
  written (R3). New nodes keep it by freshness (R1); `Remove` keeps it because a slice of a
  sequence with no repeats has none (R4).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a predicate over a sequence of objects | `ghost predicate P(C: seq<Car>) reads C { … }` | R1 |
| a new object is in no old sequence | `n := new Car(x);` (no assert needed) | R1 |
| say where a handle sits | a ghost parameter: `method M(ghost k: nat, c: Car) requires C[k] == c` | R2 |
| the object in front of a handle, named | `p := c.fore; assert p == (if k == 0 then null else C[k - 1]);` | R2 |
| writing one object keeps the others' links | no object occurs twice: `forall a, b :: 0 <= a < b < \|C\| ==> C[a] != C[b]` | R3 |
| a sequence without element `k` | `C[..k] + C[k + 1..]` (positions known, no step) | R4 |
| a function that ignores link writes | a field frame: `` reads C`w `` | R5 |
| a lemma about `F(A + B)`, `F` recursive from the front | cases `A == []` / `A != []`, asserts `A + B == B` and `(A + B)[1..] == A[1..] + B`, call on `A[1..]` | R6 |
| apply a concatenation lemma to `C` itself | `assert C == C[..k] + C[k..];` | R7 |
| relink around a removed node | `if p == null { front := q; } else { p.aft := q; }` and the mirror for `q` | W1 |
| a write through a nullable end | `if p == null { … } else { p.aft := null; }` | W2 |
| `F` of a sequence without element `k` | the concatenation lemma on the two slices, plus the split at `k` | W3 |
| keep the old spine | `ghost var N := Nodes;` (or `old(Nodes)`) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
