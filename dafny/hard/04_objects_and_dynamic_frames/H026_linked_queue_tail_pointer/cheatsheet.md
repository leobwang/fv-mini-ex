# H026 · Linked queue with a tail pointer and O(1) concat: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the class, method or lemma **Rn**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, constructors, methods, `requires`/`ensures`, `modifies`,
`old(e)`, `fresh(o)`, sequences and slices `s[1..]`; and M044/M045's dynamic-frames shape: a ghost
footprint `Repr`, an invariant that reads only `this, Repr`, ghost updates, and what a mutator's
`fresh(Repr - old(Repr))` gives a client. **New here:** describing a linked chain of objects by a
ghost sequence of its nodes (a **spine**), link facts between consecutive nodes, why a
null-terminated last node is no inner node, nullable references (`QNode?`), adding a new object to
a footprint, disjoint footprints (`!!`), handing one object's footprint to another, and a recursive
lemma with no `decreases` clause.

**Terms.** A `QNode?` is a reference that is either a `QNode` or `null`; reading a field through it
needs it to be known non-null. The **footprint** `Repr` is a ghost `set<object>` holding the queue
object and every node it owns. The **abstract state** `Contents` is a ghost `seq<int>`, front first:
what a client reasons about. The **spine** is the suggested ghost `seq<QNode>` of the chain's nodes,
front first; an **inner node** is any spine node but the last. `A !! B` means the sets `A` and `B`
are **disjoint** (no common element). `fresh(X)` in a method's `ensures` means every object in `X`
was allocated during the method. **O(1)** means a fixed number of steps whatever the queue's length:
here, no loop, no recursive method and no helper method or function.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H026` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" on one conjunct of `Valid()`) | at the end of the method, that part of the invariant is false or unknown | the ghost update that re-establishes it (`Spine`, `Contents`, `Repr`), or the missing pointer write (`tail := …`) |
| the same, pointing at `Repr !! other.Repr` | after `Concat`, some object is in both footprints | hand over `other.Repr - {other}`, not `other.Repr`, and reset `other.Repr := {other}` (R6) |
| insufficient reads clause to read field | `Valid()` reads a node's field, but no earlier conjunct put that node in `Repr` | put the footprint conjunct `forall i :: … ==> Spine[i] in Repr` first (R1) |
| assignment might update an object not in the enclosing context's modifies clause | a write to a node (`tail.next := …`) that `modifies Repr` does not cover, because `Valid()` does not say the node is in `Repr` | the footprint conjunct (R1) |
| target object might be null | a field read or write through a `QNode?` that is not known to be non-null | a case split (`if tail == null { … } else { … }`), or the `Valid()` part that says the end is non-null for a nonempty spine |
| index out of range | `Contents[i]` (or `Spine[i]`) with `i` not known to be below the length | the length tie `\|Spine\| == \|Contents\|` in `Valid()` |
| assertion might not hold | the asserted fact is not known at that point | the step that would supply it |
| call might violate context's modifies clause | in the `Client`: a call may write an object that the `Client` may not write (one that is not new) | the callee's `fresh(…)` promises; they are frozen in this exercise |
| out-parameter 'x', which is subject to definite-assignment rules, might be uninitialized at this return point | the method returns without assigning `x` | assign it (`x := head.val;`) |
| Warning: Could not find a trigger for this quantifier (then "0 errors" and "Compilation failed because warnings were found and --allow-warnings is false") | a `forall` (an expression, or a `forall` statement without `ensures`) states a fact with no term in its variable that Dafny can match; verification passes, but warnings count as errors, so `./check` prints TODO | give a `forall` statement an `ensures` line that states the fact in an indexable shape, e.g. `ensures Spine[0] != Spine[j]` (Part 5) |
| cannot prove termination; try supplying a decreases clause | a recursive call whose guessed `decreases` (the parameters, in order) does not shrink | put the shrinking `nat` parameter first (R7); `decreases` is BANNED here |

---

## Part 1 · `Valid`

Statement: `Valid()`'s signature is frozen (`reads this, Repr`, `ensures Valid() ==> this in Repr`);
its body is yours. It must tie `Contents` to the chain of nodes from `head` to `tail` so that the
methods can return real data, and it may use any ghost fields you add. The SKELETON suggests five
parts over a ghost `Spine: seq<QNode>`: footprint, length tie, values, links, ends. A recursive
per-node `Valid` (one invariant per node, as in a node-chain class) cannot work here: `Enqueue`
writes the last node, and a per-node invariant would have to be re-proved for every node in front
of it, which takes a loop or recursion. Moving the description into the container, as facts about
`Spine[i]`, lets one write be checked in one step.

### Describing a chain by its spine

**R1 · a ghost sequence of objects in an invariant** changes the **context**. A chain of objects is
not a value you can quantify over, but the ghost sequence of its objects is: every fact about the
chain becomes a fact about `Beads[i]` (in the exercise, `Spine[i]`). The footprint conjunct
`Beads[i] in Repr` comes first, because the invariant may read a bead's fields only if the bead is in
its frame (`reads this, Repr`). Then the values: bead `i` holds element `i` of `Ws`, so code that
reads `top.w` knows it read `Ws[0]`. Placeholders: class `R1_Strand`, a linked stack with first bead
`top`, ghost `Beads: seq<Bead>`, ghost `Ws: seq<int>`, ghost `Repr`, invariant `Inv()`; `Bead` has
fields `w: int` and `nxt: Bead?`.

| Experiment | Verifier |
|---|---|
| off R1 `(forall i :: 0 <= i < \|Beads\| ==> Beads[i].w == Ws[i]) &&` | ✗ postcondition `ensures x == Ws[0]` |
| probe `ghost predicate NoFootprint() reads this { forall i :: 0 <= i < \|Beads\| ==> Beads[i].w == 0 }` | ✗ unknown |
| probe `assert top != null;` | ✓ known |

The `NoFootprint` probe is a predicate that reads `Beads[i].w` with only `reads this`: Dafny rejects
it with "insufficient reads clause to read field". The probe `assert top != null;` in `Peek` is
known from the last conjunct (`if Beads == [] then top == null else top == Beads[0]`) and the length
tie: `|Ws| > 0`, so `Beads` is nonempty.

**R2 · a link conjunct `forall i :: 0 <= i < |Beads| - 1 ==> Beads[i].nxt == Beads[i + 1]`**
changes the **context**: following the pointer of bead `i` lands on bead `i + 1`. So after
`top := top.nxt` the new top is `Beads[1]`, or `null` when there was one bead (the last bead's `nxt`
is `null`, another conjunct), and `Beads[1..]` describes the strand again. Placeholders: class
`R2_Strand` with method `Pop`.

| Experiment | Verifier |
|---|---|
| off R2 `(forall i :: 0 <= i < \|Beads\| - 1 ==> Beads[i].nxt == Beads[i + 1]) &&` | ✗ postcondition `top == Beads[0]` |
| probe `var y := top.nxt.w;` | ✗ unknown |

Without the links, the new `top` is not known to be `Beads[1]`, so the last conjunct fails. The probe
fails with "target object might be null": with one bead, `top.nxt` is `null`.

**R3 · "the last node's next is null"** changes the **context**: a node that has a next node is not
the last one, so writing the last node's `nxt` breaks no other link. Dafny uses the link `forall`
only for terms of the shape `s[i].nxt` that occur in the proof. The `ensures` has none, so the
`assert` names `s[k].nxt`: it is `s[k + 1]`, not null, while the last node's `nxt` is null.
Placeholders: lemma `R3_last` over a sequence `s` of beads with links, and an index `k` of an inner
bead.

| Experiment | Verifier |
|---|---|
| off R3 `requires s[\|s\| - 1].nxt == null` | ✗ postcondition `ensures s[k] != s[\|s\| - 1]` |
| probe `assert s[k].nxt != null;` | ✓ known |
| off R3 `assert s[k].nxt == s[k + 1];` | ✗ postcondition `ensures s[k] != s[\|s\| - 1]` |

Without the `requires`, the last bead could be an inner bead too (a chain may loop back). This is
the milestone `TailNotInner`, with `Spine` for `s` and `tail` for the last node. `Enqueue` verifies
without calling it.

The other parts of `Valid` need no new construct. The length tie `|Spine| == |Contents|` keeps
`Contents[i]` in range, and the ends part is an `if` on `Spine == []`. No "the nodes are distinct"
part is needed: no method relies on it. The links and `tail.next == null` imply it, but only by an
induction that Dafny does not do by itself (milestone `SpineDistinct`, Part 7).

## Part 2 · the constructor

Statement: `ensures Valid() && fresh(Repr) && Contents == []`. Set `head` and `tail` to `null`, then
every ghost field: `Contents` and `Spine` empty, `Repr := {this}`. `this` is new, so `fresh(Repr)`
holds. Measured on the solution: without `Repr := {this};`, two errors, one on `Valid`'s
`this in Repr` and one on `fresh(Repr)`.

## Part 3 · `Enqueue`

Statement: add `x` at the back; afterwards `Valid()`, `fresh(Repr - old(Repr))` and
`Contents == old(Contents) + [x]`. The new node is linked with a case split: an empty queue makes it
the head, otherwise it goes after `tail` (`tail` is not null there, by `Valid`'s ends part).

**R4 · `b := new Bead(x);` then `Repr := Repr + {b};`** changes the **context**. `b` is fresh: it is
in no footprint and is no bead of the strand, so writing `b.nxt` needs no `modifies` clause and
changes nothing the invariant says about the old beads. The footprint does not grow by itself: add
`b` to `Repr`, and then `fresh(Repr - old(Repr))` holds, because `b` is the only newcomer and it is
new. Placeholders: class `R4_Strand` with `Push` at the front.

| Experiment | Verifier |
|---|---|
| probe `assert b !in Repr;` | ✓ known |
| off R4 `Repr := Repr + {b};` | ✗ postcondition `Beads[i] in Repr` |

In `Enqueue` the old nodes' links survive `tail.next := n` by themselves: `Valid` says
`tail.next == null` and every inner node's `next` is a node (R3).

## Part 4 · `Front`

Statement: return `x == Contents[0]`. One line, `x := head.val;`. It verifies only if `Valid` says
that a nonempty queue has `head == Spine[0]` and that `Spine[0].val == Contents[0]` (R1).

## Part 5 · `Dequeue`

Statement: return the front and remove it; `fresh(Repr - old(Repr))`. Read `head.val`, follow
`head.next` (R2), and set `tail := null` when the queue became empty. Then `Spine` and `Contents`
lose their first element. `Repr` keeps the removed node. Dropping it
(`Repr := Repr - {Spine[0]};` before `Spine := Spine[1..];`) gives one error, "a postcondition
could not be proved on this return path" on `Valid`'s footprint part: nothing Dafny knows without
an induction says that node is not also later in the spine. With milestone `SpineDistinct` it does.
As the first statement of `Dequeue` (while `Valid()` still holds), write

```dafny
forall j | 0 < j < |Spine| ensures Spine[0] != Spine[j] { SpineDistinct(|Spine| - 1 - j, this, 0); }
```

and the dropping version verifies with no warning (measured). Keep the `ensures` line. Without it,
Dafny concludes the lemma's own `ensures` at each `j`, `Spine[0] != Spine[|Spine| - 1 - (|Spine| -
1 - j)]`, which has no term in `j` to trigger on. It still reports "0 errors", but it also warns
"Could not find a trigger for this quantifier" on the `forall`; warnings count as errors here, so
`./check` prints TODO (measured). Quantifying over the lemma's own `k` instead, `forall k: nat | k <
|Spine| - 1 { SpineDistinct(k, this, 0); }`, is worse: the same warning plus the same one error as
without the `forall` (measured), since its fact is about `Spine[|Spine| - 1 - k]`, a term Dafny
does not match with the `Spine[i]` terms of `Valid`'s footprint part. The `ensures Spine[0] !=
Spine[j]` line states the fact in the shape `Valid` uses.

### Worked combination

**W1 · R1 + R2 + R4:** a strand with a constructor, `Push` and `Pop`, then a client with two
strands. `Push` puts a fresh bead in front and does the ghost updates (R4). `Pop` reads `top.w`
(R1), follows `top.nxt` (R2), and drops the first element of `Beads` and `Ws`. Both strands come
from the constructor, so their footprints are fresh and disjoint, and each `Push` and `Pop` keeps
them so (`fresh(Repr - old(Repr))`).

| Experiment | Verifier |
|---|---|
| off W1 `Beads := Beads[1..];` | ✗ postcondition `\|Beads\| == \|Ws\|` |
| probe `assert z == 9 && t.Inv() && t.Ws == [7] && u.Inv() && u.Ws == [8];` | ✓ known |

## Part 6 · `Concat`

Statement: move every node of `other` onto the end of this queue. It requires both invariants and
`Repr !! other.Repr`, may write both footprints (`modifies Repr, other.Repr`), and ensures both
invariants, `Contents == old(Contents) + old(other.Contents)`, `other.Contents == []`, and three
frame facts: `Repr !! other.Repr`, `fresh(Repr - old(Repr) - old(other.Repr))` (every object that
joined `Repr` is new or came from `other`), and `fresh(other.Repr - old(other.Repr))`.

### Writing one footprint, keeping the other

**R5 · `requires a.Repr !! c.Repr`** changes the **context**: a write to an object in `a`'s
footprint changes no object in `c`'s footprint. `c.Inv()` reads only `c` and `c.Repr`, so `c.Inv()`
and `c.Ws` survive the write. Without it the two footprints may share a bead. Placeholders: method
`R5_poke` writes `a.top.w`; `c` is another strand.

| Experiment | Verifier |
|---|---|
| off R5 `requires a.Repr !! c.Repr` | ✗ postcondition `ensures c.Inv() && c.Ws == old(c.Ws)` |
| probe `assert a.top !in c.Repr;` | ✓ known |

In `Concat`, `tail` is in `Repr` and `other`'s nodes are in `other.Repr`, so `tail.next := other.head`
changes none of `other`'s nodes. Dafny sees this by itself from a `Valid` that puts every node in
`Repr` (the probe above is the same fact), so `Concat` needs no assert for it.

### Handing over a footprint

**R6 · `Repr := Repr + (o.Repr - {o});` then `o.Repr := {o};`** changes the **context**: this
object now owns every object `o` owned except `o` itself, `o` owns only itself, and the two
footprints are disjoint again (`Repr !! o.Repr`). Placeholders: class `R6_Strand` with `Take(o)`,
which moves `o`'s chain into an empty strand.

| Experiment | Verifier |
|---|---|
| probe `Repr := Repr + o.Repr;` | ✗ postcondition `Repr !! o.Repr` |
| off R6 `o.Repr := {o};` | ✗ postcondition `Repr !! o.Repr` |

The probe takes `o` along: `o` is then in both footprints. The step resets `o`'s footprint; without
it, `o.Repr` still holds the beads that moved.

**W2 · R6 in both directions:** `Swap` gives each strand the other's chain. Each footprint is handed
over without its owner object, and each owner keeps itself.

| Experiment | Verifier |
|---|---|
| off W2 `Repr, o.Repr := {this} + (o.Repr - {o}), {o} + (Repr - {this});` | ✗ postcondition `Beads[i] in Repr` |
| probe `Repr, o.Repr := o.Repr, Repr;` | ✗ postcondition `this in Repr` |

Without the step, each strand's footprint still holds its old beads, not the ones it received
(two errors, one per strand). The probe swaps the whole sets, so each strand's footprint holds the
other strand and not itself: one error, on `this in Repr`.

`Concat` combines R5 and R6 with a guard: when `other` is empty there is nothing to do, and running
the steps anyway sets `tail` to `null` in a nonempty queue (measured: "a postcondition could not be
proved on this return path" on `Valid`'s ends part). The frozen `Client` needs all three frame facts.
Measured on scratch copies of the solution, deleting one of them from `Concat`'s `ensures`:

- without `Repr !! other.Repr`: 5 errors. "call might violate context's modifies clause" at
  `var y := s.Dequeue();`; three "a precondition for this call could not be proved" there (on
  `Valid`'s `this in Repr`, on its footprint part, and on `|Contents| > 0`); and one at
  `var f := b.Front();` on `Valid`'s `this in Repr`.
- without `fresh(other.Repr - old(other.Repr))`: 1 error, "call might violate context's modifies
  clause" at `s.Enqueue(5);`.
- without `fresh(Repr - old(Repr) - old(other.Repr))`: 1 error, the same at `b.Enqueue(6);`.

## Part 7 · the milestones

Statement: two lemmas outside the spec, yours to prove, change or delete. No method calls them.
`TailNotInner(q, i)`: an inner node `q.Spine[i]` is not `q.tail`; one assert names the link fact
(R3). `SpineDistinct(k, q, i)`: node `i` is not the node `k` places before the tail. It is an
induction on `k`: `k == 0` is `TailNotInner`, and for `k > 0` the call for `k - 1` at `i + 1` says
the next nodes differ, so these nodes, whose `next` are those, differ too. Measured on the
solution: with an empty body, one error, a postcondition on its `ensures`; without the base call,
or without the recursive call, the same.

**R7 · a recursive lemma with no `decreases` clause** changes the **context**: the call is the
induction hypothesis, here for `k - 1` at `i + 1`. It also adds a **goal**: the recursion
terminates. `decreases` is BANNED in this exercise, and without it Dafny guesses one from the
parameters in order (the first one that changes must shrink), so the shrinking `nat` goes first.
Placeholders: lemma `R7_up(k, s, i)`: if adjacent beads' `w` never decrease, `s[i].w <= s[i + k].w`.

| Experiment | Verifier |
|---|---|
| off R7 `R7_up(k - 1, s, i + 1);` | ✗ postcondition `ensures s[i].w <= s[i + k].w` |
| probe `lemma R7_bad(s: seq<Bead>, i: int, k: nat) requires 0 <= i && i + k < \|s\| ensures true { if k > 0 { R7_bad(s, i + 1, k - 1); } }` | ✗ unknown |

The probe has `i` first: `i` grows, so Dafny reports "cannot prove termination; try supplying a
decreases clause". `SpineDistinct` already has `k` first.

## Traps

- **O(1) is a review rule; `./check` does not enforce it.** BANNED stops `while`, `for` and
  `decreases` only. A helper method that walks to the last node by recursion still passes `./check`:
  with a ghost `nat` parameter, Dafny infers its `decreases` (R7) and proves it terminates. So does a
  compiled `seq<int>` copy of the queue, which makes every method a sequence operation and ignores
  the chain. Both are wrong answers: no recursive method, no helper method or function, no compiled
  fields besides `head` and `tail` (add ghost fields only). Recursive lemmas are fine.
- **`Valid` reads in order.** `&&` is short-circuit, and a conjunct may read `Spine[i].val` only
  after an earlier conjunct says `Spine[i] in Repr`. Put the footprint first, or Dafny reports
  "insufficient reads clause to read field" (R1).
- **Containment, not equality.** Write `Spine[i] in Repr`, not `Repr == {this} + …`: an equation
  makes every method prove a set equality, and `Dequeue` would have to remove the old head, which
  needs distinctness. A `Repr` that holds an extra, unused node is harmless.
- **`tail.next == null` is load-bearing.** Without it, `tail` might be an inner node, and
  `Enqueue` and `Concat` fail on the links part (R3).
- **Distinctness is not needed.** You may add "the spine's nodes are distinct", but the solution
  verifies without it, and every method would then have to re-establish it.
- **Keep `other` out of your footprint.** `Repr := Repr + other.Repr` puts `other` in both
  footprints and fails `Repr !! other.Repr` (R6). Hand over `other.Repr - {other}`, then
  `other.Repr := {other}`.
- **Two empty cases in `Concat`.** An empty `other`: do nothing (the guard). An empty `this`: the
  new head is `other.head` (there is no `tail` to link from; `tail.next := …` gives "target object
  might be null").
- **`Dequeue` keeps the removed node in `Repr`.** Dropping it fails `Valid`'s footprint part,
  unless you first call `SpineDistinct` for every later node, in a `forall` statement with an
  `ensures Spine[0] != Spine[j]` line (Part 5). Without that line the file verifies with 0 errors
  but warns "Could not find a trigger for this quantifier", and `./check` prints TODO.
- **Warnings are errors.** `./check` and `tools/check-file` fail on any warning, even when Dafny
  reports "0 errors": the run ends with "Compilation failed because warnings were found and
  --allow-warnings is false". Read the whole output, not just the last line.
- **`TailNotInner` needs its assert.** Dafny uses the link `forall` only when a term `Spine[i].next`
  appears; the lemma's `ensures` has none (R3).
- **Parameter order is the termination measure.** With `decreases` BANNED, a recursive lemma's
  shrinking `nat` must be its first parameter, as in `SpineDistinct(k, q, i)` (R7).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a chain of nodes as a ghost value | `ghost var Spine: seq<QNode>` | R1 |
| every node owned (first in `Valid`) | `(forall i :: 0 <= i < \|Spine\| ==> Spine[i] in Repr) &&` | R1 |
| node i holds element i | `(forall i :: 0 <= i < \|Spine\| ==> Spine[i].val == Contents[i])` | R1 |
| consecutive nodes are linked | `(forall i :: 0 <= i < \|Spine\| - 1 ==> Spine[i].next == Spine[i + 1])` | R2 |
| the last node is no inner node | `tail.next == null` in `Valid`; in a lemma, `assert s[k].nxt == s[k + 1];` | R3 |
| the ends of an empty or nonempty chain | `if Spine == [] then … else head == Spine[0] && …` | R1, R2 |
| a new node in the footprint | `var n := new QNode(x);` … `Repr := Repr + {n};` | R4 |
| write a nullable end | `if tail == null { head := n; } else { tail.next := n; }` | R4 |
| one footprint's write leaves the other | `requires A.Repr !! B.Repr` | R5 |
| take over another object's footprint | `Repr := Repr + (o.Repr - {o});` then `o.Repr := {o};` | R6 |
| induction with no `decreases` | `lemma L(k: nat, …) { if k > 0 { L(k - 1, …); } }` (shrinking nat first) | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
