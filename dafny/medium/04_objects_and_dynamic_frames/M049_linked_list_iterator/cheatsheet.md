# M049 · Iterator over a linked list: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the class or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, constructors, methods, `requires`/`ensures`, `modifies`,
`old(e)`, `fresh(o)`, `while` loops with invariants, sequences and slices `s[1..]`; and
M044/M045's dynamic-frames shape: a ghost footprint `Repr`, an invariant `Valid()` that reads
`this, Repr`, ghost updates. M048's recursive per-node `Valid()` helps but is not needed.
**New here:** a `ghost const` field, an object whose invariant reads *another* object's footprint
(it watches the list without owning it), stepping down a recursive invariant one node at a time,
and a client loop that drives an object it made, with a bool guard refreshed by a query.

**Terms.** The **footprint** `Repr` is a ghost `set<object>` holding an object and every object it
owns: for `LinkedStack`, the stack and all its nodes. The **abstract state** `Contents` is a ghost
`seq<int>`, the list read from the head. An **iterator** walks a list it does not own: `cur` is
the node it will read next, `Visited` the values `Next` has returned, `Remaining` the values it
will return, so `Visited + Remaining == list.Contents`. A **ghost const** field is assigned once,
in the constructor, and never again; it exists only for the verifier. `Sum(s)` is the sum of the
elements of `s`, defined from the front: `Sum(s) == s[0] + Sum(s[1..])` for non-empty `s`. The
**loop head** is the point the verifier checks the invariants at, before each pass and after the
last one.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M049` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" on one conjunct of `Valid()`) | at the end of the constructor or method, that conjunct of the iterator's invariant is false or unknown | the assignment that makes it true: `list` (R1), `cur` (R3), or a ghost update of `Visited`/`Remaining` (W1) |
| the same, with a second "this proposition could not be proved" inside `list.Valid()` or `cur.Valid()` (`this in Repr`, `head == null ==> Contents == []`, …) | the verifier cannot even see the list's own invariant: `list` or `cur` is not the object it should be (unassigned) | assign `list := l` / `cur := l.head` (R1, R3) |
| field 'list', which is subject to definite-assignment rules, might be uninitialized at this point in the constructor body | the constructor never assigns the `ghost const` `list` | `list := l;` in the constructor, the one place it may be assigned (R1) |
| LHS of assignment must denote a mutable field | an assignment to a `ghost const` outside a constructor | none: it is fixed for good, and needs no assignment and no `old` afterwards (R1) |
| Warning: Argument to 'old' does not dereference the mutable heap, so this use of 'old' has no effect | `old(list)` on a `ghost const` (warnings fail the checker) | delete it: `list` never changes (R1) |
| out-parameter 'b', which is subject to definite-assignment rules, might be uninitialized at this return point | `HasNext` returns without assigning `b` | assign it from the real field `cur` |
| a ghost field is allowed only in specification contexts | compiled code (here `b := Remaining != [];`) reads a ghost field | read a real field instead: `cur` |
| target object might be null | `cur.val` (or `cur.next`) where `cur != null` is not known, e.g. after `cur` already moved | read `cur.val` before moving `cur`; `cur != null` follows from `Remaining != []` and `Valid()` |
| a precondition for this call could not be proved (at `it.Next()`, related location on a `Valid()` conjunct) | at the loop head the verifier forgot the iterator's fields, so `it.Valid()` is unknown | the loop invariant `it.Valid()` (R4) |
| the same, related location `requires Valid() && Remaining != []` and no conjunct | the loop does not know what `more == true` says about the iterator | the invariant `more <==> it.Remaining != []` (R4) |
| this invariant could not be proved to be maintained by the loop | one pass of the body does not give the invariant back | refresh the guard at the end of the body (`more := it.HasNext();`); for the sum, state it about `Remaining` (R5) |
| cannot prove termination; try supplying a decreases clause for the loop | the guard is a bool, so Dafny guesses no measure | `decreases \|it.Remaining\|` (R4) |
| expression is not allowed to invoke a method (with "method call is not allowed to be used in an expression context") | a method call such as `it.HasNext()` is used as the loop guard | call it into a bool local before the loop and at the end of the body (R4) |
| in the first division of the constructor body (before 'new;'), 'this' can only be used to assign to its fields | an `assert` or expression in the constructor mentions `this` (e.g. `assert this !in l.Repr;`) | leave it out: the conjunct `this !in list.Repr` is proved without it (R2) |

---

## Part 1 · the constructor `Iter(l)`

Statement (frozen): `Valid()` says the list is valid, the iterator is not one of the list's objects
(`this !in list.Repr`), `Visited + Remaining == list.Contents`, and `cur` is either `null` with
nothing remaining or a node of the list whose chain holds exactly `Remaining`. The constructor must
make `Valid()` true with `list == l`, `Visited == []` and `Remaining == l.Contents`: four
assignments. The entries say why nothing else is needed.

**R1 · `ghost const k: T`** (a ghost constant field) changes the **context**: it is assigned once,
in the constructor, and keeps that value for good. After any call (even one that `modifies` the
object) and at every loop head, `b.k` still has its value, with no `ensures` and no invariant. A
`ghost var` field of a modified object is forgotten instead. Never write `old(b.k)`: Dafny warns
that it "does not dereference the mutable heap", and warnings fail the checker. Placeholders:
class `R1_Box` with `ghost const Start`, a real field `w` and a `ghost var Tag`; `Bump` modifies
the box and promises `Tag == old(Tag)`; a loop calls `Bump` `n` times.

| Experiment | Verifier |
|---|---|
| off R1 `invariant b.Tag == old(b.Tag)` | ✗ postcondition `ensures b.Tag == old(b.Tag)` |
| probe `assert b.Start == s0;` | ✓ known |

The step is the invariant a `ghost var` needs and a `ghost const` does not: the probe on `Start`
passes with no invariant about it. Assigning it outside the constructor (`b.Start := 5;` in
`R1_loop`) is not a verification failure but a resolution error, reported before anything is
verified: "LHS of assignment must denote a mutable field". In `Iter`, `list` is such a field: `list := l;` in the
constructor is its only assignment, and `Next` and `SumAll` never need `it.list == l` restated.

**R2 · an invariant that reads another object's footprint**, `reads this, box, box.Repr` with the
conjunct `this !in box.Repr`, changes the **context** of every method that writes only `this`. The
object does not own the box, but its invariant includes `box.Inv()`. Writing a field of `this` can
change `box.Inv()` only if `this` is one of the objects `box.Inv()` reads, and `this !in box.Repr`
rules that out, so `box.Inv()` keeps its value by its reads clause (the frame). An object made by
`new` is never in an older footprint, so a constructor gets the conjunct for free. Placeholders:
class `R2_Box` with a one-slot array `cell`, ghost `Val` and `Repr`, and an `opaque` `Inv()` (its
body hidden, so the reads clause is all the verifier has); class `R2_Watch` with
`ghost const box` and a counter `seen`; `Look` writes only `seen`.

| Experiment | Verifier |
|---|---|
| off R2 `this !in box.Repr &&` | ✗ postcondition `box.Inv()` |
| probe `assert w !in b.Repr;` | ✓ known |

Without the conjunct, `Look` writes `this`, which might be in `box.Repr`, and the box's invariant is
lost. The probe stands after `w := new R2_Watch(b);`: a new object is not in the box's older
footprint. In the exercise the constructor's `this !in list.Repr` needs no step for the same
reason, and `Next` keeps `list.Valid()` because it writes only `this`. (In the constructor you
cannot even assert it: before `new;`, `this` may only be assigned to.)

**R3 · one step down a recursive invariant** changes the **context**: from `p.Inv()` and
`p.link != null` the verifier unfolds `Inv` by itself and knows `p.link.Inv()`, that `p.link`'s
footprint lies inside `p`'s, and that `p.link.Vals` is `p.Vals` without its first element. No step
is needed: a cursor that starts at a head, or moves from `p` to `p.link`, keeps everything it needs.
The unfolding stops after two levels, `p.Inv()` and `p.link.Inv()`. Placeholders: class `R3_Link`
with value `v`, `link: R3_Link?`, ghost `Vals` and `Repr`, an `Inv()` shaped like the exercise's
`Node.Valid()`; `R3_step` assumes `p.Inv()` and a chain of at least three links
(`p.link != null && p.link.link != null`).

| Experiment | Verifier |
|---|---|
| probe `assert p.link.Inv();` | ✓ known |
| probe `assert p.link.Repr <= p.Repr;` | ✓ known |
| probe `assert p.link.Vals == p.Vals[1..];` | ✓ known |
| probe `assert p.Vals[0] == p.v;` | ✓ known |
| probe `assert \|p.Vals\| >= 2;` | ✓ known |
| probe `assert \|p.Vals\| >= 3;` | ✗ unknown |
| probe `assert p.link.link.Inv() && \|p.Vals\| >= 3;` | ✓ known |

The chain has three links, so `|p.Vals| >= 3` is true; it is unknown only because of the depth.
`|p.Vals| >= 2` needs two unfoldings (`p.Vals == [p.v] + p.link.Vals`, then `p.link.Vals` is not
empty), and the verifier does both. `|p.Vals| >= 3` needs a third, `p.link.link.Vals != []` from
`p.link.link.Inv()`, which it does not do. Naming `p.link.link.Inv()` in the assert (a fact it
already knows) makes it unfold that one too, and the bound follows. (`assert p.link.Inv();` first
does not help: that node is already unfolded.) The exercise never needs more than one level below
a node it holds.

In the constructor, `cur := l.head;` gets its conjuncts from `l.Valid()` unfolded one level (it
says the same of `head`). Measured on the solution: without `list := l;` there are five errors
(four postcondition errors, two of them inside `list.Valid()`, and the definite-assignment error);
without `cur := l.head;` five postcondition errors on `cur`'s conjuncts; without either one of the
two ghost assignments one, on `Visited + Remaining == list.Contents`; without both, two (that one and
`cur.Contents == Remaining`).

## Part 2 · `HasNext`

Statement: return `b` with `b <==> Remaining != []`. A query: no `modifies`. `Remaining` is ghost, so
code may not read it; `cur` is real, and `Valid()` ties the two: `cur == null` gives
`Remaining == []`, and `cur != null` gives `cur.Contents == Remaining`, which is never empty
(`cur.Valid()` unfolded one level, R3). So `b := cur != null;` and no assert. An empty body gives
two errors: the postcondition and the out-parameter `b` uninitialized.

## Part 3 · `Next`

Statement: return `x == old(Remaining)[0]`, move one element from the front of `Remaining` to the
end of `Visited`, keep `Valid()`. `modifies this` only: `Next` never writes the list, so
`list.Valid()` and every node's `Valid()` survive by their reads clauses (R2), and `list` itself is
a ghost const (R1). The new cursor's facts come from the old cursor's `Valid()` unfolded once (R3).

**W1 · R2 + R3: a cursor over a chain it does not own.** Placeholders: `W1_Link` (as `R3_Link`)
and `W1_Cursor` with `ghost const top`, a cursor `at` and a ghost index `Done: nat` (how many links
it has skipped); `Peek` and `Skip` are a query and a step. Its invariant reads the chain's footprint
and says `this !in top.Repr` (R2); `at` points into the chain and holds the values from position
`Done` on, `at.Vals == top.Vals[Done..]` (R3). `Skip` reads the value at `at`, then moves `at` one
link along and adds 1 to `Done`: real move and ghost update.

| Experiment | Verifier |
|---|---|
| off W1 `at := at.link;` | ✗ postcondition `at.Vals == top.Vals[Done..]` |
| off W1 `Done := Done + 1;` | ✗ postcondition `at == null ==> Done == \|top.Vals\|` · ✗ postcondition `at.Vals == top.Vals[Done..]` |

Without the move, `at` still holds the old values; without the ghost update, `Done` points one
position too early. `Iter` keeps a different ghost model, two sequences instead of an index, so
its ghost updates are yours to work out from the frozen `Valid()`: which assignments to `Visited`
and `Remaining` keep `Visited + Remaining == list.Contents` and `cur.Contents == Remaining` true
after `cur` moves? Read `cur.val` before moving `cur`: swapped, `cur.val` reads the next node,
which may be `null` ("target object might be null").

Measured on the solution: without `cur := cur.next;` one postcondition error, on
`cur.Contents == Remaining`; without either one of the two ghost updates one, on
`Visited + Remaining == list.Contents`; without both, two, on `cur == null ==> Remaining == []` and
`cur.Contents == Remaining`.

## Part 4 · `SumAll`

Statement: `requires l.Valid()`, `ensures s == Sum(l.Contents)`, no `modifies`: `SumAll` may write
only objects it makes, here the iterator, so `it.Next()` is allowed because `it` is new.

**R4 · a loop that calls methods of an object made in this method** changes the **goal list**. At
the loop head the verifier forgets every field of every object allocated in the method (the loop
may write them), so the object's invariant, and every fact about its ghost fields, must be loop
invariants. A method call may not be a loop guard ("expression is not allowed to invoke a method"),
so the guard is a bool local that the body refreshes, tied to the ghost state by an invariant. Dafny
guesses no termination measure for a bare bool guard: name a ghost one with `decreases`.
Placeholders: class `R4_Tape` with a count `n`, ghost `Left`, `Inv()` (`|Left| == n`), a query
`More` and a step `Drop`; `R4_drain` drops everything.

| Experiment | Verifier |
|---|---|
| off R4 `invariant t.Inv()` | ✗ precondition `requires Inv() && Left != []` |
| off R4 `invariant more <==> t.Left != []` | ✗ precondition `requires Inv() && Left != []` |
| off R4 `decreases \|t.Left\|` | ✗ termination `while more` |

The first precondition error also points at `|Left| == n`, the conjunct of `Inv()` that was
forgotten. In `SumAll`, without `it.Valid()` there are five precondition errors at `it.Next()`, one
per `Valid()` conjunct that reads a field of `it`. `list.Valid()` is not among them: `l` is older
than `SumAll` and the loop writes only new objects, so `l`'s facts survive, and `it.list == l`
survives because `list` is a ghost const (R1).

**R5 · for a function that peels off the FIRST element, the loop invariant is about what is LEFT**:
`c + Pos(a[i..]) == Pos(a)` changes the **goal list**. It holds at `i = 0` (`a[0..]` is `a`); one pass
keeps it because `Pos(a[i..])` unfolds at its front by itself; at the end `a[|a|..]` is empty, so
`c == Pos(a)`. The other form, "c counts the part already scanned", needs `Pos(a[..i + 1])` unfolded
at its BACK, which the verifier cannot do without an induction lemma. Placeholders: `Pos(s)` counts
the positive elements of `s` and is defined from the front, like `Sum`; `R5_count` scans `a`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant c + Pos(a[i..]) == Pos(a)` | ✗ postcondition `ensures c == Pos(a)` |
| probe `assert Pos(a[i..]) == (if a[i] > 0 then 1 else 0) + Pos(a[i + 1..]);` | ✓ known |
| probe `assert Pos(a[..i + 1]) == Pos(a[..i]) + (if a[i] > 0 then 1 else 0);` | ✗ unknown |

`Next` takes from the front of `Remaining`, and `Sum` unfolds at the front, so in `SumAll` the
invariant is `s` plus the sum of `it.Remaining` equals the whole sum. With `s == Sum(it.Visited)`
instead (what was visited), measured on the solution: "this invariant could not be proved to be
maintained by the loop" on it, and the postcondition.

**W2 · R4 + R5: count the positive values of a chain with a cursor made in this method.** The guard
is a bool local refreshed by `Peek` (R4); invariants: the cursor's `Inv()`, the bool's meaning
(`more <==> k.Done < |t.Vals|`, R4), and the count of what is left,
`c + Pos(t.Vals[k.Done..]) == Pos(t.Vals)` (R5, the same shape as `R5_count` with `k.Done` for `i`);
`decreases |t.Vals| - k.Done` (R4). Placeholders: `W1_Link`, `W1_Cursor` from W1; `W2_count`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant c + Pos(t.Vals[k.Done..]) == Pos(t.Vals)` | ✗ postcondition `ensures c == Pos(t.Vals)` |
| probe `assert k.Done == \|t.Vals\|;` | ✓ known |

The probe after the loop: `more` is false, so the bool invariant gives `k.Done == |t.Vals|`, the
slice `t.Vals[k.Done..]` is empty, and `Pos([]) == 0` turns the count invariant into the
postcondition. In `SumAll` the iterator's model is `Remaining`, not an index, so each of the four
annotations has to be restated in its terms: what does `more` mean, what is left to add, and what
shrinks?

## Traps

- **Never write `old(list)`.** `list` is a ghost const: `old` on it is a warning ("does not
  dereference the mutable heap"), and warnings fail the checker. It needs no `ensures` either (R1).
- **`HasNext` must read `cur`, not `Remaining`.** `b := Remaining != [];` is rejected: "a ghost
  field is allowed only in specification contexts".
- **Read `cur.val` before moving `cur`.** Swapped, there are three errors: "target object might be
  null" at `x := cur.val`, and postconditions on `x == old(Remaining)[0]` and on
  `Visited + Remaining == list.Contents`.
- **A method call cannot be a loop guard.** `while it.HasNext()` gives "expression is not allowed to
  invoke a method"; use a bool `more`, refreshed as the last line of the body. Forgetting the refresh
  gives "this invariant could not be proved to be maintained by the loop" on the `more` invariant.
- **The sum invariant must be about `Remaining`.** `Sum` peels off the front; `s == Sum(it.Visited)`
  needs `Sum` unfolded at the back of `Visited + [x]`, which the verifier does not do (R5).
- **At the loop head the iterator's fields are forgotten.** `it` is new, and the loop may write it,
  so `it.Valid()` must be an invariant (R4). The list `l` is older and keeps its facts.
- **The iterator has no `Repr` of its own.** It does not own the list; `this !in list.Repr` is what
  keeps the two apart (R2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a field fixed at construction, for specs only | `ghost const list: LinkedStack` and `list := l;` in the constructor | R1 |
| keep an object you do not own valid while writing `this` | `reads this, list, list.Repr` and the conjunct `this !in list.Repr` | R2 |
| what a non-null node's `Valid()` gives one level down | nothing to write: `next.Valid()`, `next.Repr <= Repr`, `Contents == [val] + next.Contents` | R3 |
| a query on ghost state from code | read the real field: `b := cur != null;` | R3 |
| advance the cursor | read the value at the node first, then move: `y := at.v; at := at.link;` | W1 |
| keep the ghost model in step | one ghost assignment per ghost var, chosen so the invariant holds after the move (W1: `Done := Done + 1;`) | W1 |
| drive an object made in the method in a loop | `var more := it.HasNext(); while more … { …; more := it.HasNext(); }` | R4 |
| its loop invariants | `invariant it.Valid()`, `invariant more <==> it.Remaining != []` | R4 |
| termination for a bool guard | `decreases \|it.Remaining\|` | R4 |
| accumulate a front-recursive function | `invariant s + Sum(it.Remaining) == Sum(l.Contents)` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
