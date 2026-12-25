# H031 · Mark phase of a mark-sweep collector: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, methods, lemmas, `requires`/`ensures`, `modifies`, `while`
loops with invariants, sets, sequences and slices `s[..k]`; and E087's field frames (``reads s`f``,
``modifies s`f``). **New here:** an opaque predicate with a field frame that survives writes, proving
an `exists` by `reveal` and a witness, using a known `exists` with `:|`, induction along a path, a
termination measure whose first part is a ghost set, and a worklist loop over objects.

**Terms.** A **mark-sweep garbage collector** frees the heap objects a program can no longer reach.
Its **mark phase** (this exercise) sets a mark bit on every object reachable from the **roots** (the
objects the program holds directly); the **sweep** phase, not part of this exercise, frees the
unmarked ones. Here the **heap** is a finite `set<Node>`, a node's **successors** are the nodes in its
`next`, and a **path** is a nonempty sequence of heap nodes, each a successor of the one before
(`IsPath`). `Reachable(roots, n, heap)`: some path starts at a root and ends at `n`. `Closed(heap)`:
every successor of a heap node is a heap node. A **worklist** is the set of nodes still to visit. A
**field frame** `` heap`next `` is one field (`next`) of every object of a set (`heap`). An **opaque**
predicate's body is hidden except after `reveal P();`. An **`older`** parameter `older p` is a
promise that Dafny checks: whenever the predicate is true, the objects in `p` were allocated no
later than those of the other arguments. An `exists` over sequences of objects needs it, and the
body must force it (in `IsPath`, `p[i] in heap` for every `i`).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H031` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end, the context does not imply that `ensures` | the lemma call or invariant that supplies it (in `Mark`: `ClosedMarked` for completeness, the soundness invariant for the converse) |
| a precondition for this call could not be proved (+ related location: one `requires` of the lemma) | a lemma is called where one of its `requires` is not known | the invariant that gives it (`n in heap` from `work <= heap`, reachability from the soundness invariant, the two closure facts from the nothing-lost invariants) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | the step before the loop (`RootsReach`), or the start value of a ghost variable |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass, do not give the invariant again | the lemma call in the body (`ReachAll`), or the ghost update (`unmarked := unmarked - {n};`) |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny found no measure for `while work != {}` | `decreases unmarked, \|work\|` (R5) |
| decreases expression might not decrease | some pass leaves the measure where it was, or makes it bigger | the ghost update of the first component, the bookkeeping invariant, or the `if !n.marked` test (R5) |
| assertion might not hold | the asserted fact is not known at that point | the step that would supply it |
| assignment might update an object not in the enclosing context's modifies clause | a write to `n.marked` where `n in heap` is not known, or a write to a field the frame does not name | the invariant `work <= heap`; write only `marked` |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` on a set or predicate not known to be nonempty or true | the loop guard `work != {}`, or `reveal` before taking a witness of an `exists` |
| a postcondition could not be proved on this return path, at a predicate's body (+ related location: "the 'older' parameter might be newer than the other parameter when the predicate returns 'true'") | the body of a predicate with an `older p` parameter does not tie the objects of `p` to the other arguments | add a conjunct that puts every element of `p` in a set argument, as `IsPath`'s `forall i :: 0 <= i < \|p\| ==> p[i] in heap` (Traps) |
| Verification out of resource | the verifier gave up within the limit | in this exercise: a `reveal Reachable();` outside a lemma, or marking on push (Traps) |

---

## Part 1 · `Mark`

Statement: given `roots <= heap`, `Closed(heap)` and no heap node marked, end with
`n.marked <==> Reachable(roots, n, heap)` for every heap node, writing only the `marked` fields of
heap nodes (`` modifies heap`marked ``). The graph may have cycles, so "visit each node once" is the
worklist's job: a node is marked the first time it is taken out of `work`, and a marked node is
skipped when it comes out again.

Two facts carry the proof. **Soundness:** every node in `work`, and every marked heap node, is
reachable. **Nothing lost:** every root, and every successor of a marked heap node, is marked or in
`work`. When `work` is empty the second says that the marks contain the roots and are closed under
`next`, and an induction along any path then shows every reachable node is marked.

### Facts that survive writing a mark

**R1 · a field frame `` reads s`doors `` on an opaque predicate** changes the **context**: after a
write to another field (`z.lit := true`), `Joined(x, y, s)` keeps its value, because the verifier
knows that nothing `Joined` reads has changed. With the whole-object frame `reads s`, the write to
`z` (a room of `s`) makes it forget `JoinedWide(x, y, s)`; the body is hidden, so it cannot re-check
it either. On the method side, `` modifies z`lit `` allows the write to `lit` and no other write to
`z`. Placeholders: `Room` with `doors: seq<Room>` and `lit: bool`; `Walk(w, s)` (a walk through the
rooms of `s`), `Joined(x, y, s)` (some walk goes from `x` to `y`, opaque, `` reads s`doors ``) and
its twin `JoinedWide` (`reads s`).

| Experiment | Verifier |
|---|---|
| probe `assert Joined(x, y, s);` | ✓ known |
| probe `assert JoinedWide(x, y, s);` | ✗ unknown |
| probe `z.doors := [];` | ✗ "assignment might update an object not in the enclosing context's modifies clause" |

In `Mark` this is why the soundness invariant needs no help: `Reachable` and `Closed` read only
`` heap`next ``, and the loop writes only `marked`. `Closed(heap)` holds at every pass with no
invariant of its own, and a node that was reachable stays reachable after any mark is set.

### Roots are reachable

**R2 · `reveal Joined();` and a witness** change the **context**, then the **goal**. `reveal` makes
the body of the opaque predicate known, so the goal `Joined(x, x, s)` becomes "exists `w` :: …".
The verifier never invents the walk: `assert Walk([x], s);` puts the one-room walk into the proof,
and the `exists` follows from it. Placeholders: lemma `R2_Here`, `x in s`.

| Experiment | Verifier |
|---|---|
| off R2 `reveal Joined();` | ✗ postcondition `ensures Joined(x, x, s)` |
| off R2 `assert Walk([x], s);` | ✗ postcondition `ensures Joined(x, x, s)` |

In the exercise: the milestone `RootsReach`, one `forall r | r in roots ensures … { … }` statement
with these two steps inside, with `IsPath([r], heap)` as the witness.

### Successors of a reachable node

**R3 · `var w :| P(w);`** changes the **context**: from a known `exists` (here `Joined(x, y, s)`,
revealed) it names one walk `w` with `P(w)`, and nothing else about `w`. Extending it by one room is
then the witness for the goal, `assert Walk(w + [z], s);`. The facts about `w + [z]` (its first
element is `w[0]`, its last is `z`, every earlier link is a link of `w`) need no step.
Placeholders: lemma `R3_OneMore`, `z in s`, `z in y.doors`.

| Experiment | Verifier |
|---|---|
| probe `assert Joined(x, z, s);` | ✗ unknown |
| off R3 `assert Walk(w + [z], s);` | ✗ postcondition `ensures Joined(x, z, s)` |

**W1 · R1 + R3:** light `y`, then go one door further. The write to `y.lit` does not change
`Joined(x, y, s)` (R1), so R3's lemma still applies after it.

| Experiment | Verifier |
|---|---|
| probe `assert Joined(x, y, s) && y.lit;` | ✓ known |
| off W1 `R3_OneMore(x, y, z, s);` | ✗ postcondition `ensures Joined(x, z, s) && y.lit` |

In the exercise: the milestone `ReachAll` gives, for a marked `n`, that every node of `n.next` is in
`heap` (from `Closed`) and reachable. Call it in the loop body before adding `n.next` to `work`;
without the call, the invariant "every node in `work` is reachable" is not maintained.

### Completeness after the loop

**R4 · a recursive lemma call on `w[..|w| - 1]`** changes the **context**: it is the induction
hypothesis, the lemma's `ensures` for the walk without its last room. Here: a set `t` that every door
of a room of `t` leads back into contains the last room of a walk whose first room is in `t`. The
call needs `Walk(w[..|w| - 1], s)`, which the verifier knows by itself. Dafny does not find this
induction alone. Placeholders: lemma `R4_Inside`, `t: set<Room>`.

| Experiment | Verifier |
|---|---|
| probe `assert Walk(w[..\|w\| - 1], s);` | ✓ known |
| off R4 `R4_Inside(w[..\|w\| - 1], s, t);` | ✗ postcondition `ensures w[\|w\| - 1] in t` |

**W2 · R3 + R4:** every room joined from `x` lies in `t`, if `t` contains `x` and is closed under
doors. For each such `y`: `reveal`, name a walk with `:|` (R3), then R4 along it.

| Experiment | Verifier |
|---|---|
| off W2 `R4_Inside(w, s, t);` | ✗ forall postcondition `forall y \| y in s && Joined(x, y, s) ensures y in t` |

In the exercise: `PathMarked` is R4 with "marked" for "in `t`" (the roots marked, and every
successor of a marked heap node marked), and `ClosedMarked` is W2 over all reachable heap nodes.
Call `ClosedMarked` after the loop: its two `requires` are the nothing-lost invariants with `work`
empty.

### Termination

**R5 · `decreases dark, |work|` with a ghost set `dark`** changes the **goal list**: each pass must
make the pair smaller: either `dark` shrinks (to a proper subset), or `dark` stays the same and `work`
gets smaller. In R5 `work` refills completely each time a room is lit, so `|work|` alone does not
go down; `dark`, the ghost set of the rooms still unlit, does. A ghost variable exists only for the
verifier, so a measure may use it, and it must be kept up to date by hand (`dark := dark - {r};`).
`var r :| r in work;` picks any element of a set; the loop guard `work != {}` says there is one.
Placeholders: method `R5_Flicker`, invariant `r in dark <==> !r.lit`.

| Experiment | Verifier |
|---|---|
| probe `var q :\| q in s;` | ✗ "cannot establish the existence of LHS values that satisfy the such-that predicate" |
| off R5 `decreases dark, \|work\|` | ✗ termination `while work != {}` |
| off R5 `dark := dark - {r};` | ✗ termination `while work != {}` |

In `Mark` the pass either marks `n` (then `unmarked` loses `n`, and `work` may grow by all of
`n.next`) or finds `n` already marked (then `unmarked` stays and `work` lost `n`). The bookkeeping
invariant `n in unmarked <==> !n.marked` over heap nodes is what tells the verifier, in the second
case, that `unmarked` did not change, and in the first, that `n` was in it.

## Part 2 · the milestones

Four lemmas after the `Client`, each a hole: `RootsReach` (R2), `ReachAll` (R3), `ClosedMarked`
(W2) and `PathMarked` (R4). Each starts its proof with `reveal Reachable();` where it needs the body
(`PathMarked` needs none: it is about `IsPath`, which is not opaque). You may change or delete them;
the solution's `Mark` calls `RootsReach`, `ReachAll` and `ClosedMarked`.

## Traps

- **Keep `reveal Reachable();` in lemmas.** Added at the top of `Mark`, it makes the solution run
  out of resources ("Verification out of resource"). With the body visible, Dafny unfolds the
  `exists` inside every invariant that mentions `Reachable`, and the proof search grows past the
  limit (the same solution with a non-opaque `Reachable` also runs out). That is why `Reachable`
  is opaque, and why the solution touches its body only inside the milestones.
- **Mark on pop, not on push.** Marking the roots before the loop and each successor as it is
  pushed is also a correct algorithm, but with the matching invariants it ran out of resources at
  the checker's limit in both variants we measured (an aggregate `forall` over the new
  successors, and an inner loop over `n.next`). Marking a node when it leaves `work` keeps the loop body short.
- **Skip the marked nodes.** Without the test `if !n.marked`, a node on a cycle is pushed again and
  again: "decreases expression might not decrease". It is also where termination comes from.
- **The measure needs a ghost variable.** `decreases set n | n in heap && !n.marked, |work|` gives
  "decreases expression might not decrease": the comprehension is recomputed in each heap, and the
  verifier does not relate the two sets by itself. Keep `unmarked` as a ghost set and update it
  by hand (R5).
- **`fresh` is a keyword.** `var fresh := …` is a parse error ("invalid Ident"); name the new
  successors something else.
- **`older` is required on a path predicate.** Without `older` on `IsPath`'s `p`, Dafny rejects
  `Reachable`: "a exists expression involved in a predicate definition is not allowed to depend on
  the set of allocated references, but values of 'p' (of type '`seq<Node>`') may contain references
  (see documentation for 'older' parameters)". Your own predicates over paths need it too, and
  Dafny checks it: the body must force every element of `p` into a set argument (here `p[i] in
  heap`). `` ghost predicate Bad(older p: seq<Node>, heap: set<Node>) reads heap`next { |p| > 0 } ``
  gives "a postcondition could not be proved on this return path" at `|p| > 0`, with the related
  location "the 'older' parameter might be newer than the other parameter when the predicate
  returns 'true'".
- **`work <= heap` is the frame invariant.** Without it, `n.marked := true` may write a node outside
  `heap`, which `` modifies heap`marked `` forbids.
- **The `Client` cannot see the garbage.** It proves `a.marked && b.marked` by a witness path and
  `next` unchanged by the frame, but `!c.marked` would need "no path from `a` reaches `c`", an
  induction over all paths; the frozen `Client` does not attempt it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a predicate that survives writes to another field | `` reads heap`next `` (and `opaque` when its body is an `exists`) | R1 |
| a method that writes one field only | `` modifies heap`marked `` | R1 |
| prove an opaque `exists` predicate | `reveal P();` then `assert Witness(t);` | R2 |
| the one-node path | `assert IsPath([r], heap);` | R2 |
| use a known `exists` | `reveal P(); var p :\| IsPath(p, heap) && …;` | R3 |
| extend a path by one node | `assert IsPath(p + [c], heap);` | R3 |
| induction along a path | `if \|p\| > 1 { L(…, p[..\|p\| - 1]); }` | R4 |
| a fact for every reachable node | `forall n \| … ensures … { reveal …; var p :\| …; L(p); }` | W2 |
| pick from a nonempty set | `var n :\| n in work;` under the guard `work != {}` | R5 |
| terminate a worklist loop that refills | `ghost var unmarked := heap;` … `decreases unmarked, \|work\|` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
