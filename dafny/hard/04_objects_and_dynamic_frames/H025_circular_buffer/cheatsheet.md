# H025 · Circular buffer queue: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method, class or lemma **Rn**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, methods, `requires`/`ensures`, `modifies`, `old(…)`, `fresh(…)`,
arrays, sequences and slices. **New here:** the `Valid()`/`Repr` pattern (a class invariant with
its footprint), constructors that set ghost fields, ghost model updates, an abstraction `forall`
that ties a ghost sequence to an array, ring indices with one conditional step instead of `%`, and
sequence comprehensions `seq(n, i => …)`.

A **ring buffer** stores a queue in a fixed array `buf`: the queue's first element is at index
`head`, the next ones follow, and an index that runs past the end continues at `0`. `count` is the
number of elements. `Wrap(k, n)` is `k` when `k < n` and `k - n` otherwise: `k mod n` for
`0 <= k < 2n`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H025` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and often the conjunct of `Valid()` that failed) | at the end of the method, the context does not give that `ensures`; for `ensures Valid()` the related location names the conjunct | the missing assignment (often a ghost update, R2, R3) or a stronger `Valid()` (R4) |
| insufficient reads clause to read array element | `Valid()` reads `buf[…]` but `buf` is not known to be in its frame `this, Repr` | put `buf in Repr` in `Valid()` **before** the conjunct that reads `buf`'s elements (R1) |
| assignment might update an array element not in the enclosing context's modifies clause | the method writes `buf[…]` but `modifies Repr` does not cover `buf` | the same: `buf in Repr` in `Valid()` |
| index out of range | `buf[k]` with `k` not known to be in `0 .. buf.Length - 1` | a range conjunct in `Valid()` (`head < buf.Length`, `count <= buf.Length`, R5) |
| value does not satisfy the subset constraints of 'nat' | a `nat` field gets a value not known to be `>= 0` (`count - 1`) | a fact in `Valid()` that gives the bound (`\|Contents\| == count`) |
| Verification out of resource | the solver gave up within the resource limit | simpler facts: `Wrap` instead of `%` (Traps) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Valid`

Statement: you write the body of `ghost predicate Valid()`. It must tie the ghost `Contents` to
`buf`, `head` and `count` so precisely that `Front` and `Dequeue` can prove they return
`Contents[0]`.

### The footprint

**R1 · `ghost var Repr` and `ghost predicate Inv() reads this, Repr ensures Inv() ==> this in Repr`**
change the **goal list**. `Repr` is the set of objects the class owns, and `Inv()` (in the exercise
`Valid()`) may read only `this` and those objects. The `ensures` is a goal for the predicate's own
body: the body must contain `this in Repr`. In return, a caller that knows `c.Inv()` knows
`c in c.Repr` without opening `Inv()`. An array field is read through the frame too: `a in Repr`
must come before any conjunct that reads `a`'s elements (`&&` is short-circuit, so later conjuncts
may use what earlier ones established). Placeholders: a class `R1_Cell` with a field `v` and a ghost
`Model`.

| Experiment | Verifier |
|---|---|
| off R1 `this in Repr &&` | ✗ postcondition `ensures Inv() ==> this in Repr` |
| probe `assert c in c.Repr;` | ✓ known |
| probe `assert c.Model == c.v;` | ✓ known |

### Tying the ghost model to the array

**R4 · an abstraction `forall` in the invariant**, `forall i :: 0 <= i < |Items| ==> Items[i] == a[f(i)]`,
changes the **context** of every method that requires the invariant: element `i` of the ghost
model sits at array index `f(i)`. A method that returns real data proves `x == Items[i]` from it;
the verifier picks the right `i` by itself when the goal mentions `Items[i]`. Writing one slot
keeps the `forall` when the ghost model gets the same update (`Items := Items[i := v]`). In the
exercise `f(i)` is the ring index of `head + i`. Placeholders: a class `R4_Evens` whose element `i`
is stored at `a[2 * i]`.

| Experiment | Verifier |
|---|---|
| off R4 `&& forall i :: 0 <= i < \|Items\| ==> Items[i] == a[2 * i]` | ✗ postcondition `ensures x == Items[i]` |
| probe `assert Items[i] == a[2 * i];` | ✓ known |

### Ring indices without `%`

**R5 · one conditional step instead of `%`** changes the **goal**: index facts stay linear, so the
verifier proves them under a `forall` without help. In the guide, `Down(k, n)` steps an index
backwards (`k + n` when `k < 0`); in the exercise, `Wrap(k, n)` steps it forwards (`k - n` when
`k >= n`). One step is enough only while the index stays within one turn, so the start must be in
range (`h < |a|` here, `head < buf.Length` and `count <= buf.Length` in `Valid()`); without that
bound the index is not known to be valid. Placeholders: `b` is `a` read backwards from `h`,
`b[i] == a[Down(h - i, |a|)]`; the lemma moves the start back by one.

| Experiment | Verifier |
|---|---|
| off R5 `requires h < \|a\|` | ✗ index `requires forall i :: 0 <= i < \|a\| ==> b[i] == a[Down(h - i, \|a\|)]` · ✗ index `ensures forall i :: 1 <= i < \|a\| ==> b[i] == a[Down(Down(h - 1, \|a\|) - (i - 1), \|a\|)]` |
| probe `assert b[0] == a[h];` | ✓ known |

The lemma has an empty body: with `Down`, the shifted index fact is linear arithmetic, which the
verifier does by itself. In the exercise, the milestone `WrapShift` states the index fact the
verifier proves by itself in `Dequeue`.

## Part 2 · `Capacity`

Statement: `Capacity()` returns how many elements the queue can hold. It is the length of `buf`;
reading `this.buf` is allowed by `reads this, Repr`. Returning anything else makes the
constructor's `Capacity() == cap` fail. No new entry.

## Part 3 · `constructor`

Statement: build an empty queue with capacity `cap`, whose `Repr` is fresh.

**R2 · a constructor that sets the ghost fields** changes the **context** for its `ensures`. An
array made with `new` is fresh, and `Repr := {this, a};` makes it part of the object's footprint,
so `fresh(Repr)` and the invariant's `this in Repr && a in Repr` hold at the end. Ghost fields are
assigned like any other field, and the verifier never fills them in by itself. Placeholders: a
class `R2_Box` that owns an array of length 3.

| Experiment | Verifier |
|---|---|
| off R2 `Repr := {this, a};` | ✗ postcondition `this in Repr && a in Repr && a.Length == 3` · ✗ postcondition `ensures Inv() && fresh(Repr)` |

Without the step there are three errors on the same `ensures`: one for `this in Repr`, one for
`a in Repr`, one for `fresh(Repr)`.

## Part 4 · `Enqueue`

Statement: append `x` (there is room), keeping `Valid()`, the capacity and the footprint.

**R3 · a ghost update** (`Items := Items + [x];`, `Items := Items[1..];`) changes the **context**:
the ghost model now describes the new state. A method that changes the concrete state and forgets
the ghost one breaks the invariant (here its length tie) or its `ensures`. A method that allocates
nothing leaves `Repr` as it was, so `fresh(Repr - old(Repr))` holds by itself: the difference is
empty. Placeholders: a class `R3_Tape` with a counter `n` and a ghost `Items` of length `n`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Items\| == n;` | ✗ unknown |
| off R3 `Items := Items + [x];` | ✗ postcondition `this in Repr && \|Items\| == n` |
| probe `assert fresh(Repr - old(Repr));` | ✓ known |
| off R3 `Items := Items[1..];` | ✗ postcondition `ensures Inv() && Items == old(Items)[1..]` |

The failing probe shows the gap R3 closes: after `n := n + 1;` the counter has moved but `Items`
has not, so the length tie `|Items| == n` is false until the ghost update.

In `Enqueue`, the slot written is the ring index of `head + count` (R5). The verifier keeps the
abstraction `forall` (R4) by itself: that slot is none of the slots of elements `0 .. count - 1`.

## Part 5 · `Front`

Statement: return the first element. Read `buf[head]`: the `forall` of `Valid()` at `i = 0` says it
is `Contents[0]` (R4), and the verifier instantiates it by itself because the `ensures` mentions
`Contents[0]`. The solution's `assert` spells that instance out; it is optional.

## Part 6 · `Dequeue`

Statement: remove and return the first element. Read as in `Front` (R4), advance `head` one slot
with `Wrap` (R5), decrease `count`, and drop the first element of `Contents` (R3). With `Wrap`, the
verifier keeps the abstraction `forall` by itself.

### Worked combinations

**W1 · R1 + R4 + R2 + R3:** a bounded stack stored from the **end** of its array: element `i` of
`Items` sits at `a[a.Length - 1 - i]`. The invariant has the footprint (R1), the ranges, the length
tie and the abstraction `forall` (R4); the constructor sets the ghost fields (R2); `Push` writes one
slot and makes the same ghost update (R3); `Top` returns real data through the `forall`.

| Experiment | Verifier |
|---|---|
| off W1 `&& forall i :: 0 <= i < n ==> Items[i] == a[a.Length - 1 - i]` | ✗ postcondition `ensures x == Items[n - 1]` |
| off W1 `Items := [];` | ✗ postcondition `n <= a.Length && \|Items\| == n` |
| off W1 `Repr := {this, a};` | ✗ postcondition `this in Repr && a in Repr &&` · ✗ postcondition `ensures Inv() && fresh(Repr) && Items == [] && a.Length == cap` |
| off W1 `Items := Items + [x];` | ✗ postcondition `n <= a.Length && \|Items\| == n` |
| probe `assert Items[n - 1] == a[a.Length - n];` | ✓ known |

The exercise is the same pattern with a different index map (the ring index of `head + i`), a
`head` that moves, and a second update method.

## Part 7 · `Window` (milestone)

Statement: the optional milestone `Window(s, h, c)` is the sequence of the `c` elements of a ring
with head `h`, so that `Valid()` could say `Contents == Window(buf[..], head, count)` instead of
the `forall`.

**R6 · `seq(n, i requires 0 <= i < n => e)`** changes the **goal**: it builds the sequence of length
`n` whose element `i` is `e`, and the verifier knows its length and its elements. Inside the lambda
it knows nothing about `i` unless the lambda says so with `requires`; with it, an index such as
`s[i]` is in range. Placeholders: `s: seq<int>`, the element rule `2 * s[i]`.

| Experiment | Verifier |
|---|---|
| off R6 `requires 0 <= i < \|s\|` | ✗ index `=> 2 * s[i])` |

## Traps

- **`%` is expensive for the solver.** Writing `Valid()` and the methods with
  `(head + i) % buf.Length` instead of `Wrap` makes `Enqueue` and `Dequeue` run out of resources
  (measured on the solution). `Wrap` is one conditional subtraction, enough because every index
  here is below `2 * buf.Length`.
- **Order inside `Valid()`.** `&&` is short-circuit: put `buf in Repr` before anything that reads
  `buf`'s elements, or Dafny reports "insufficient reads clause to read array element".
- **Ghost fields never update themselves** (R2, R3). Every method that changes `buf`, `head` or
  `count` must also update `Contents`; the constructor must set `Contents` and `Repr`.
- **`fresh(Repr - old(Repr))` holds for methods that keep the same objects:** nothing was added,
  so the difference is the empty set. No step is needed for it.
- **`Front` returns `buf[head]`, not `buf[0]`.** `head` moves on every `Dequeue`; the client
  dequeues and enqueues across the wrap point, so only the ring index is right.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a class invariant with its footprint | `ghost predicate Valid() reads this, Repr { this in Repr && buf in Repr && … }` | R1 |
| read an array's elements in `Valid()` | `buf in Repr` first, then the conjuncts that read `buf[…]` | R1 |
| tie a ghost sequence to an array | `forall i :: 0 <= i < count ==> Contents[i] == buf[f(i)]` | R4 |
| a ring index | `Wrap(head + i, buf.Length)`, with `head < buf.Length` and `i <= buf.Length` known | R5 |
| set up the footprint in a constructor | `buf := new int[cap]; … Repr := {this, buf};` | R2 |
| update the ghost model | `Contents := Contents + [x];` / `Contents := Contents[1..];` | R3 |
| promise "no new objects" | `ensures fresh(Repr - old(Repr))` holds when `Repr` is unchanged | R3 |
| a sequence from an index rule | `seq(n, i requires 0 <= i < n => e)` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
