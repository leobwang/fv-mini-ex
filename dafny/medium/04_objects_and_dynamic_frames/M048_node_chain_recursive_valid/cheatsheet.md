# M048 · Linked nodes with a recursive Valid: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the class or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, constructors, methods, `requires`/`ensures`, `modifies`,
`old(e)`, `fresh(o)`, sequences; and the dynamic-frames shape of M044 and M045: a ghost footprint
`Repr`, an invariant `Valid()` that reads only `this, Repr`, ghost updates, and a mutator's
`fresh(Repr - old(Repr))`.
**New here:** nullable class types (`Node?`), a recursive `Valid()` with `decreases Repr`, a
constructor that puts a new object in front of an existing one, a recursive method with
`decreases Repr`, and restoring the footprint after a call that may grow a sub-object's.

**Terms.** A **chain** is a sequence of objects, each holding a reference `next` to the following
one, the last holding `null`. `Node?` is the **nullable** type (a `Node` or `null`); plain `Node`
excludes `null`. A node's **footprint** `Repr` is a ghost `set<object>` holding the node and every
node after it; its **abstract state** `Contents` is the ghost sequence of values from it to the end.
A **recursive** `Valid()` states its conditions for this node and then calls `next.Valid()` for the
rest of the chain. `decreases Repr` is a **termination measure**: each recursive call must be on a
strictly smaller footprint (`A < B` on sets is the strict subset). `s[1..]` is `s` without its
first element. A **`new;`** line divides a constructor body into the part that sets up the fields
of `this` and the part after it, where `this` is a finished object (R3).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M048` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" on one conjunct of `Valid()`) | at the end of the method, that conjunct of the invariant is false or unknown | the assignment that re-establishes it: a `Repr` update (R3, R4) or a ghost update of `Contents` (R4) |
| the same, on `next.Repr <= Repr` or `head.Repr <= Repr` | the sub-object's footprint is not known to lie inside this one: after a call that may have grown it (R4), or after adding `{n}` instead of `n.Repr` (R3) | `Repr := Repr + next.Repr;` after the call; `Repr := Repr + n.Repr;` after a `new` |
| target object might be null | a field access `p.f` where `p` has a nullable type and `p != null` is not known | an `if p != null`, or a fact that rules null out (R1) |
| decreases clause might not decrease | a recursive call (here inside `Valid()`) is not on a strictly smaller footprint | `this !in next.Repr` next to `next.Repr <= Repr` (R2); frozen in the exercise |
| cannot prove termination; try supplying a decreases clause | a recursive method has no `decreases`, and Dafny's default measure (built from its parameters) does not decrease | `decreases Repr` (R4); frozen on `Append` |
| call might violate context's modifies clause | the called method may write an object the caller may not write (in the `Client`: one that is not new) | the callee's `fresh(Repr - old(Repr))` |
| out-parameter 'x', which is subject to definite-assignment rules, might be uninitialized at this return point | the method returns without assigning `x` | assign it (in `Pop`, from `head.val`) |

---

## Part 1 · `Node`: `Valid` and the constructor

Statement (frozen): `Valid()` has a case for the last node (`next == null`: `Contents == [val]`)
and a case for a node with a successor: `next` is in `Repr`, its footprint lies inside `Repr`,
`this` is not in it, `next.Valid()`, and `Contents == [val] + next.Contents`. The hole is the
constructor `Node(x, nxt)`: a new node holding `x`, in front of the valid chain `nxt`, or alone when
`nxt` is `null`. It promises `Valid()`, the right `Contents`, and
`fresh(Repr - (if nxt == null then {} else nxt.Repr))`: everything in its footprint that is not
`nxt`'s is new.

### Nullable references

**R1 · `p: R1_Box?`** (a nullable class type) changes the **goal list**: every field access `p.w`
must prove `p != null`. Without the `?` the type excludes `null`. Inside `if p != null` the verifier
knows it; so it does after any fact that rules `null` out, with no test on `p` at all. Placeholders:
class `R1_Box` with `w: int` and `link: R1_Box?`; `p: R1_Box?` and `n: int` with
`requires p == null ==> n == 0`.

| Experiment | Verifier |
|---|---|
| probe `x := p.w;` | ✗ unknown |
| probe `assert p != null;` | ✓ known |
| probe `x := p.link.w;` | ✗ unknown |

The first and third probes fail with "target object might be null": before the `if`, `p` may be
`null`; inside it `p` is not, but `p.link` may be. The second probe is inside `if n != 0`: from
`n != 0` and the `requires`, `p != null`, with no test on `p`. `Pop` uses exactly this: its
`requires Contents != []` and `Valid()`'s `head == null ==> Contents == []` rule `null` out.

### Reading the recursive `Valid`

**R2 · a recursive invariant `Inv() reads this, Repr decreases Repr`** that calls `link.Inv()`
changes the **goal list**: Dafny must prove that each call is on a strictly smaller footprint.
`link.Repr <= Repr` alone allows `link.Repr == Repr`; `this !in link.Repr`, with `this in Repr`,
makes it strictly smaller. In return, wherever `Inv()` is known, the verifier unfolds it: it knows
`link.Inv()`, that the link's footprint is strictly inside this one, and `Total`'s equation.
Placeholders: class `R2_Box` with `w`, `link: R2_Box?`, ghost `Total` (the sum of the `w`s from this
box to the end) and ghost `Repr`.

| Experiment | Verifier |
|---|---|
| off R2 `this !in link.Repr &&` | ✗ termination `link.Inv() && Total == w + link.Total)` |
| probe `assert p.link.Inv();` | ✓ known |
| probe `assert p.Total == p.w + p.link.Total;` | ✓ known |
| probe `assert p.link.Repr < p.Repr;` | ✓ known |

The step's error is "decreases clause might not decrease", at the call `link.Inv()`. The third probe
is why `Append`'s recursive call terminates: `Valid()` gives `next.Repr < Repr`.

The `decreases Repr` line on `Node.Valid()` documents the measure; deleting it in a scratch copy of
the solution still verifies, because Dafny's default measure for a function with a `reads` clause
already compares the frames it reads. (On `Append`, a method, the line is needed: R4.)

### A node in front of a chain

**R3 · a constructor that puts a new box in front of an existing chain**, with
`Repr := {this} + rest.Repr;`, changes the **context**: the new box's footprint is itself plus the
whole footprint of the chain behind it. `this !in rest.Repr` needs no proof, since `this` is new.
Its caller learns only what the `ensures` say: `fresh(Repr - rest.Repr)`, not
`Repr == {this} + rest.Repr`. A constructor body may contain a line `new;`, which divides it in
two: before it the fields of `this` are being set up, after it `this` is a finished object. With no
`new;` line, as here, the whole body is the first part, where `this` may only be used to assign its
fields: test and read the parameter `rest`, never `link`. Placeholders: class `R3_Box` like `R2_Box`, with a
constructor `R3_Box(x, rest)` for a non-null `rest`; `q` is a valid box the caller already had.

| Experiment | Verifier |
|---|---|
| off R3 `Repr := {this} + rest.Repr;` | ✗ postcondition `this in Repr &&` · ✗ postcondition `link.Repr <= Repr` · ✗ postcondition `fresh(Repr - rest.Repr)` |
| probe `assert p !in q.Repr;` | ✓ known |
| probe `assert p.Repr == {p} + q.Repr;` | ✗ unknown |
| probe `assert q.Inv() && p.Total == 1 + q.Total;` | ✓ known |

The step gives four errors: `Inv()`'s `this in Repr`, `link in Repr` and `link.Repr <= Repr` (the
middle two on the same line), and `fresh(Repr - rest.Repr)`. The second probe is the trap of `Push`
and `Append`: after `n := new Node(x, …)` you do not know what `n.Repr` is, only that its new part
is fresh, so add `n.Repr` itself to your footprint, never `{n}`.

The exercise's constructor also has the `nxt == null` case: split with `if nxt == null`, and there
`Contents` is `[x]` and `Repr` is `{this}`. (A one-line version with
`(if nxt == null then {} else nxt.Repr)` verifies too.)

## Part 2 · `Append`

Statement: `x` joins the end, `Contents == old(Contents) + [x]`, with the standard mutator contract
and a frozen `decreases Repr`. The last node makes a new node and links it (R1, R3). Every other
node calls `next.Append(x)` and then repairs its own ghost state.

**R4 · a recursive mutator `link.BumpLast(k)` with `decreases Repr`** changes the **goal list** and
then the **context**. The goals: the call must be on a smaller footprint (`decreases Repr`, which
`Inv()`'s `link.Repr < Repr` gives) and inside the caller's `modifies` (`link.Repr <= Repr`). After
the call the caller knows only the callee's `ensures`: `link.Inv()`, its new `Total`, and that
`link.Repr` gained only fresh objects. So `link.Repr <= Repr` is lost, even when nothing was
allocated, and the caller restores it with `Repr := Repr + link.Repr;`, then updates its own ghost
`Total` from the link's new one. `this !in link.Repr` survives: `this` is not fresh.
Placeholders: class `R4_Box` like `R2_Box`; `BumpLast(k)` adds `k` to the last box's `w`.

| Experiment | Verifier |
|---|---|
| off R4 `decreases Repr` | ✗ termination `link.BumpLast(k);` |
| probe `assert link.Repr <= Repr;` | ✗ unknown |
| probe `assert this !in link.Repr;` | ✓ known |
| off R4 `Repr := Repr + link.Repr;` | ✗ postcondition `link.Repr <= Repr` |
| off R4 `Total := w + link.Total;` | ✗ postcondition `Total == w + link.Total` |

Without `decreases Repr` the error is "cannot prove termination; try supplying a decreases clause":
a method's default measure is built from its parameters, and `k` does not shrink. The two probes sit right
after the recursive call: the footprint inclusion is gone, `this`'s exclusion is not.

In `Append` the recursive branch is exactly this: `next.Append(x);`, then `Repr := Repr + next.Repr;`,
then the ghost update. `Contents := [val] + next.Contents;` and `Contents := Contents + [x];` both
verify (the second from the old `Valid()` and the call's `ensures`).

### Why the frozen Client keeps both objects

**W1 · R4 one level up:** a pair that owns two disjoint chains and keeps their sum. `BumpBoth`
calls `BumpLast` on each chain, then adds both (possibly grown) footprints to the pair's `Repr` and
updates the ghost `Sum`. The first call leaves the second chain valid: their footprints were
disjoint, and the first one grew only by fresh objects. Placeholders: class `W1_Pair` with
`left right: R4_Box`, ghost `Sum` and `Repr`.

| Experiment | Verifier |
|---|---|
| probe `assert right.Inv();` | ✓ known |
| off W1 `Repr := Repr + left.Repr + right.Repr;` | ✗ postcondition `left.Repr <= Repr` · ✗ postcondition `right.Repr <= Repr` |
| off W1 `Sum := left.Total + right.Total;` | ✗ postcondition `Sum == left.Total + right.Total` |

`LinkedStack` is the same shape with one nullable chain. The frozen `Client` relies on the
promise `fresh(Repr - old(Repr))` of `Append` and `Push`, as in M045. In a scratch copy of the
solution, deleting it from `Append`'s `ensures` gives six errors. In `Append` itself, one
postcondition error, on `Valid()`'s `this !in next.Repr`: its own recursive call no longer promises
that `next`'s new objects are fresh. In the `Client`, at `b.Append(3);`: "call might violate
context's modifies clause" and two "a precondition for this call could not be proved" (on `Valid()`'s
`next.Repr <= Repr` and `this !in next.Repr`); at `s.Push(6);`: "call might violate context's
modifies clause" and a precondition error on the stack's `this in Repr`.

## Part 3 · `LinkedStack`: `Valid` and the constructor

Statement (frozen): the stack's `Valid()` has the same two cases on `head`: no chain
(`head == null`, `Contents == []`), or a valid chain owned by the stack (in `Repr`, footprint inside
`Repr`, `this` not in it) whose `Contents` is the stack's. The hole is the constructor: an empty
stack, `head := null; Contents := []; Repr := {this};`. Write `head := null` even though it looks
like a default: a field the constructor never assigns has no known value, and without it the
`head != null` case of `Valid()` fails, on `head in Repr`.

## Part 4 · `Push`

Statement: `Contents == [x] + old(Contents)`, standard mutator contract. Make the new front node
with the `Node` constructor and `head` as `nxt` (R3); its `requires`
(`head == null || head.Valid()`) follows from `Valid()`. Then `head := n`, the ghost update, and
`Repr := Repr + n.Repr`. With `Repr + {n}` instead: one postcondition error, on `Valid()`'s
`head.Repr <= Repr` (R3's second probe). `this !in n.Repr` needs no assert: `n.Repr`'s new part is
fresh, the rest is the old head's footprint, and `Valid()` kept `this` out of that.

## Part 5 · `Pop`

Statement: `requires Contents != []`; returns the front value and drops it. `head != null` needs no
test (R1's second probe): `Contents != []` and `Valid()`'s `head == null ==> Contents == []` rule
`null` out. Then `x := head.val; head := head.next; Contents := Contents[1..];`. The old head's
`Valid()` gives everything else: `x == old(Contents)[0]`, the new head's `Valid()`, and its footprint
inside `Repr`. `Repr` stays as it is: the footprint may own more than the chain uses (the old head),
and `fresh(Repr - old(Repr))` holds because nothing joined it.

## Traps

- **`{n}` is not `n.Repr`.** After `n := new Node(x, …)` the constructor promises only that
  `n.Repr`'s new part is fresh. `Repr := Repr + {n}` fails on `next.Repr <= Repr` (in `Append`) or
  `head.Repr <= Repr` (in `Push`). Add the whole `n.Repr` (R3).
- **Re-add `next.Repr` after the recursive call, even though that branch allocates nothing
  itself.** The caller sees only the callee's `ensures`, which allow `next.Repr` to grow. Without
  `Repr := Repr + next.Repr;` the result is one postcondition error, on `next.Repr <= Repr` (R4).
- **Every node on the path changes its ghost state.** `Append` walks to the end, and on the way back
  each node updates its `Repr` and `Contents`. With a recursive per-node `Valid()`, a tail pointer
  alone would not help: appending still changes the ghost state of every node in the chain. That is
  why the linked queue with a tail pointer (a hard problem in this topic) uses another
  representation, a ghost sequence of nodes owned by the container, which one assignment updates.
- **`fresh(Repr - old(Repr))` is used by `Append`'s own recursion,** not only by clients. It is
  what keeps `this !in next.Repr` true after `next.Append(x)`.
- **A constructor field you never assign has no known value.** `head` is not `null` by default in
  the proof: write `head := null`.
- **Before `new;` (in a constructor without that line: the whole body), use `this` only to assign
  its fields.** `if next == null`, `next.Repr` and `var t := val;` are each rejected with "in the
  first division of the constructor body (before 'new;'), 'this' can only be used to assign to its
  fields". Dafny lets a few reads through (`Contents := [val];` is accepted), but do not rely on
  that: test `nxt` and read `nxt.Contents` and `nxt.Repr`, since `nxt` is another object.
- **`Pop` needs no null test.** `Valid()` plus `Contents != []` give `head != null` (R1). Wrapping
  the two lines in `if head != null { … }` also verifies, with no `else`: the verifier knows the
  other path is never taken.
- **Every conjunct of `Valid()` is a goal at the end of every method.** The "this proposition could
  not be proved" location names the conjunct that fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a reference that may be null | `var next: Node?` | R1 |
| use a nullable reference | inside `if p != null { … p.f … }`, or after a fact that rules null out | R1 |
| a recursive invariant that terminates | `next.Repr <= Repr && this !in next.Repr` before `next.Valid()`, with `decreases Repr` | R2 |
| a new object in front of a chain | `Repr := {this} + nxt.Repr;` in its constructor | R3 |
| take in a new object's footprint | `Repr := Repr + n.Repr;` (never `+ {n}`) | R3 |
| a recursive method on the chain | `decreases Repr`, then `next.M(…);` | R4 |
| repair the footprint after the call | `Repr := Repr + next.Repr;` | R4 |
| repair the abstract state after the call | `Contents := [val] + next.Contents;` | R4 |
| a holder of sub-objects after calls on them | `Repr := Repr + a.Repr + b.Repr;` then the ghost update | W1 |
| drop the front of a chain | `head := head.next; Contents := Contents[1..];` (Repr unchanged) | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
