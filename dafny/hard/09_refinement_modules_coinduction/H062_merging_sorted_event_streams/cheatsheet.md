# H062 · Merging timestamped event streams: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** E103 (`Stream<T>`, `Nth`, a corecursive function driven by a state,
`{:induction false}`), M112 (a `greatest predicate`, what a known one unfolds to, a `greatest lemma`
that calls itself at the next state), M113 (induction on a cycle index with the recursive call at
`(s.tail, n - 1)`), E052 (`decreases e1, e2`) and Dafny basics: functions, lemmas,
`requires`/`ensures`, datatypes (`Ev`'s two constructors both declare `ts`, so `e.ts` works on
either). **New here:** a greatest lemma whose next state depends on a **case split**; induction on a
position with a greatest predicate as premise; **witnesses** for `exists` (naming one with `assert`,
taking one with `var n :|`, and `if exists` for an implication between two `exists`); and a
**lexicographic measure whose second component reads the streams**, with the fact that keeps it
`>= 0` coming from a lemma. Together they prove a **bounded-response** property: an event comes out
by a stated position, never "eventually".

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a probe that is a whole declaration lists its errors instead |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H062` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures` `P(F(x))`, and "this proposition could not be proved" at the recursive part `P(s.tail)` of the greatest predicate's body) | a greatest lemma: the head part is proved, the claim about the tail is not | a recursive call at the next state, one per branch when the stream's body is an `if` (R1) |
| a postcondition could not be proved on this return path, reported at one branch (`if n == 0 {`, `} else {`) | on that path the context does not give the `ensures`: a missing witness, recursive call or helper call there | the branch's witness `assert` (R3) or its call (R2) |
| cannot prove termination; try supplying a decreases clause | there is no `decreases` line, and Dafny's default measure does not go down at this call. That default is the parameters in order, **leaving out stream parameters** (`dafny verify --show-hints` prints it: `decreases i` for `CompleteA`). So with no line the measure is the same as `decreases i`; only the wording differs, because Dafny words a failed default measure this way | write a `decreases` line (R4) |
| decreases clause might not decrease | your measure does not go down at this call: in CompleteA, `decreases i` at the call that keeps `i` | add a second component that this call lowers (R4) |
| decreases expression at index 1 must be bounded below by 0 (+ related location: the `decreases` clause) | the second component goes down at this call, but it is an `int` and is not known to be `>= 0` there | the fact that bounds it, usually from a lemma call before the recursive call (W1) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `var n :\| P(n)` where `exists n :: P(n)` is not known: the call that gives it is missing, or its `P` is not that call's `ensures` at its arguments | the recursive call before it, or copy the `ensures` exactly (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| a precondition for this call could not be proved, at a call in `Clients` (+ related location: a `requires` after `// END SPEC`) | a `requires` added to a spec lemma: `Clients` calls it under the frozen premises only | delete that `requires`; prove the fact inside the body instead (W1's lemma call) |
| Warning: Could not find a trigger for this quantifier | an `exists i :: … Nth(s, i + 1)`: arithmetic on the bound variable inside the only function term. Warnings fail the checker | quantify over the plain `Nth(s, i)` and move the `+ 1` into the witness |

---

## Part 1 · `MergeSorted`

Statement: `Merge(a, b)` emits the smaller head, tagged `FromA` or `FromB`, and advances that
partition, with `a` first on a tie. If both partitions are `Sorted` (every timestamp `<=` the
next), the merged stream is `InOrder`: its `.ts` values never go down.

### The tail depends on a test

**R1 · a case split in a greatest lemma** changes the **goal list**: one goal per branch. When a
stream's body is an `if`, its tail, and so its next state, depends on the test: `Tally(x, c)`'s
tail is `Tally(x + 1, c.tl)` after an event and `Tally(x, c.tl)` otherwise. Split on the same test
and, in each branch, call the lemma at that branch's next state. The head part
`Tally(x, c).hd <= Tally(x, c).tl.hd` the verifier proves by itself (first probe). A single call at
one of the two states covers one branch only (the declaration probe). Placeholders: the guide's
`codatatype IStream<T> = SCons(hd: T, tl: IStream<T>)`, the event counter `Tally(x, c)` over a
`c: IStream<bool>`, and `NonDec(s)` (every element `<=` the next).

| Experiment | Verifier |
|---|---|
| probe `assert Tally(x, c).hd <= Tally(x, c).tl.hd;` | ✓ known |
| off R1 `R1_tally(x + 1, c.tl);` | ✗ postcondition `if c.hd {` |
| off R1 `R1_tally(x, c.tl);` | ✗ postcondition `} else {` |
| probe `greatest lemma {:induction false} R1_one(x: int, c: IStream<bool>) ensures NonDec(Tally(x, c)) { R1_one(x + 1, c.tl); }` | ✗ postcondition `{ R1_one(x + 1, c.tl); }` |

Each error has the related locations of M112's stub: the `ensures` and "this proposition could not
be proved" at `NonDec(s.tl)` in the predicate's body.

In the exercise, `Merge(a, b)`'s tail is `Merge(a.tail, b)` when `a.head <= b.head` and
`Merge(a, b.tail)` otherwise: those are the two next states. No `assert` is needed for the head
part. The goal mentions `Merge(a, b).tail.head.ts`, so the verifier unfolds `Merge(a, b)` and then
the tail's own `Merge` call (two levels, its limit). The tail head's `.ts` is then one of the two
heads that the tail compares: `a.tail.head` or `b.head` in the first branch, `a.head` or
`b.tail.head` in the second. Each is `>=` the emitted head: `a.head <= a.tail.head` and
`b.head <= b.tail.head` come from unfolding the known `Sorted(a)` and `Sorted(b)`, and the branch
test gives the rest.

## Part 2 · `NoInvent`

Statement: the merge invents nothing. Every output `Nth(Merge(a, b), n)` equals
`FromA(Nth(a, i))` for some `i`, or `FromB(Nth(b, j))` for some `j`. The proof is an induction on
`n` that peels one emitted event off `Merge` per step, with an `exists` to name at each step.

### Induction on a position

**R2 · induction on a position, with a greatest predicate as premise** changes the **context**
that the recursive call gives. As in M113, `At(s, n)` for `n > 0` unfolds to `At(s.tl, n - 1)`, so
the lemma calls itself at `(s.tl, n - 1)` inside `if n > 0`. The call's `requires Rising(s.tl)` is
known from unfolding the known `Rising(s)` (first probe). This is a plain `lemma`, not a greatest
one: its conclusion is one inequality, and `n` gets smaller. Without `{:induction false}`, Dafny
finds this induction by itself (second probe). Placeholders: `At(s, n)` (the element at position
`n`), `Rising(s)` (every element `<` the next), `n: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert Rising(s.tl);` | ✓ known |
| off R2 `R2_rising_at(s.tl, n - 1);` | ✗ postcondition `ensures s.hd + n <= At(s, n)` |
| probe `lemma R2_auto(s: IStream<int>, n: nat) requires Rising(s) ensures s.hd + n <= At(s, n) { }` | ✓ known |

In the exercise, `NoInvent` has no premise, and the recursive call is on `Merge`'s next state:
`(a.tail, b, n - 1)` or `(a, b.tail, n - 1)`. No `assert` is needed to see that
`Nth(Merge(a, b), n)` is `Nth(Merge(a.tail, b), n - 1)` in the first branch. `Nth` unfolds at the
goal's term `Nth(Merge(a, b), n)` because `n > 0`, giving `Nth(Merge(a, b).tail, n - 1)`, and
`Merge(a, b)` unfolds with its test true, so `.tail` is `Merge(a.tail, b)`. Part 3's `HeadLe`
milestone is exactly R2's shape with `Incr` as the premise.

### Witnesses

**R3 · witnesses for `exists`** change the **goal** and the **context**. An `exists n :: P(n)` goal
is proved only at terms already in the proof, so name the witness: `assert P(t);`. A known
`exists`, from a `requires`, a lemma's `ensures` or an `if exists … {`, is used only after
`var n :| P(n);` gives its witness a name. A new witness built from `n` then proves the new
`exists`: here `n + 1`, because `SCons(y, s)` has one element in front of `s`. Before that step the
new `exists` is unknown (second probe). The verifier unfolds `Up` about two levels by itself, so
`At(Up(k), 1)` is known and `At(Up(k), 2)` is not (first probe). Placeholders: `Up(k)` (the
stream `k, k + 1, …`), `y x: int`, `s: IStream<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert At(Up(k), 2) == k + 2;` | ✗ unknown |
| off R3 `assert At(Up(k), 1) == k + 1;` | ✗ postcondition `ensures exists n: nat :: At(Up(k), n) == k + 1` |
| probe `assert exists m: nat :: At(SCons(y, s), m) == x;` | ✗ unknown |
| off R3 `assert At(SCons(y, s), n + 1) == x;` | ✗ postcondition `if exists n: nat :: At(s, n) == x {` |

`R3_push` proves an implication between two `exists`. The `if exists … {` makes the left side
known inside the block, the `var n :|` names its witness, and outside the block there is nothing to
prove, because the implication holds when its left side is false.

In the exercise, the case `n == 0` needs the witness term written: `Nth(Merge(a, b), 0)` is
`FromA(a.head)` or `FromB(b.head)`, so assert the disjunction with `FromA(Nth(a, 0))` and
`FromB(Nth(b, 0))`. In the a-branch, the call at `(a.tail, b, n - 1)` gives "`FromA` of an event
of `a.tail`, or `FromB` of an event of `b`". The second half is already the goal's second half,
with the same `Nth(b, j)`. The first half needs its witness moved from `a.tail` to `a`. That is
the `InTail(s, x)` milestone, R3's `R3_push` with `s.tail` for `s`, on plain timestamps. Call it
at the output's timestamp, `InTail(a, Nth(Merge(a, b), n).ts)`; no `assert` is needed after it.
The chain: the call's first half, `out == FromA(Nth(a.tail, i))` (with `out` the output), gives
`out.ts == Nth(a.tail, i)`, which is InTail's left side at the term `Nth(s.tail, i)`; its right
side gives some `out.ts == Nth(a, k)`, and since `out` is a `FromA`, `out == FromA(out.ts)`
matches the goal's `exists` at the term `Nth(a, k)`.

## Part 3 · `CompleteA`

Statement: if both partitions are `Incr` (every timestamp `<` the next), event `i` of `a` comes
out, as `FromA(Nth(a, i))`, at a position `n <= Bound(a, b, i)`. The tag and `Incr(a)` together
make that value event `i` itself: no event of `b` is tagged `FromA`, and no other event of `a`
has the timestamp `Nth(a, i)`. With only `Sorted(a)`, a stream processor that emitted `a.head`
over and over would also meet the statement for an `a` whose timestamps are all equal. The bound
is `i` (the events of `a` before it), plus the events of `b` with a smaller timestamp: at most
`Nth(a, i) - b.head` of them, because `b` climbs by at least 1 per event. `Bound` adds one more,
which `CompleteA` does not need and `CompleteB` does (Part 4). It is a safety statement with an
explicit bound, not liveness.

### A measure that reads the streams

**R4 · `decreases e1, e2` with a component that reads the stream** changes the **goal list**:
every recursive call must lower the pair. In "the counter `Tally(x, c)` reaches every value
`v >= x`", the recursion goes two ways. After an event, `x` moves up, so the first component
`v - x` goes down. Without an event, `x` stays and the first component does not move. Then the
second component, which reads the stream (`if c.hd then 0 else 1`), goes from 1 to 0, because
`NoGap(c)` (no two cycles in a row without an event) says the next cycle has one. The `decreases`
line goes after the `ensures`, where a frozen header ends in the exercise. Placeholders: `x v: int`,
`c: IStream<bool>`, `NoGap(c)`.

| Experiment | Verifier |
|---|---|
| off R4 `requires NoGap(c)` | ✗ termination `R4_reach(x, c.tl, v);` |
| off R4 `decreases v - x, if c.hd then 0 else 1` | ✗ termination `R4_reach(x + 1, c.tl, v);` · ✗ termination `R4_reach(x, c.tl, v);` |

Without the `decreases` line there are three errors: "cannot prove termination" at both calls, and
"decreases expression at index 0 must be bounded below by 0" at the first. Dafny's default measure
is the parameters in order, starting with `x`, which goes up. Without `NoGap` the error is
"decreases clause might not decrease" at the call that keeps `x`.

### Worked combination

**W1 · R2 + R3 + R4:** a strictly rising clock `t` passes every value of a rising signal `s`: for
each position `i`, some value of `t` is `>= At(s, i)`. The lemma walks along both streams. If
`s.hd <= t.hd`, then either `i == 0` and the first value is passed (witness 0), or the claim for
`s.tl` at `i - 1` is the same claim. Otherwise `t` moves on and `i` stays. The second component,
the gap `At(s, i) - t.hd`, goes down because `t` is rising. It must also be `>= 0` at that call:
`t.hd < s.hd` there, and `s.hd <= At(s, i)` needs induction, which is R2's lemma. The witness from
the call moves by one (R3). Placeholders: `s t: IStream<int>`, `i: nat`.

| Experiment | Verifier |
|---|---|
| off W1 `decreases i, At(s, i) - t.hd` | ✗ termination `W1_pass(s, t.tl, i);` |
| off W1 `assert At(s, 0) <= At(t, 0);` | ✗ postcondition `if i == 0 {` |
| off W1 `W1_pass(s.tl, t, i - 1);` | ✗ postcondition `} else {` |
| off W1 `R2_rising_at(s, i);` | ✗ termination `W1_pass(s, t.tl, i);` |
| off W1 `assert At(s, i) <= At(t, n + 1);` | ✗ postcondition `ensures exists n: nat :: At(s, i) <= At(t, n)` |

Without `R2_rising_at(s, i)` the message is "decreases expression at index 1 must be bounded below
by 0", with the related location the `decreases` clause: the measure is right, but its second
component is not known to be `>= 0`.

The exercise is W1 with `Merge` and positions. The a-branch (`a.head <= b.head`) emits
`FromA(a.head)`: witness 0 when `i == 0`, or the call at `(a.tail, b, i - 1)`. The b-branch emits
`FromB(b.head)` and keeps `i`: the call at `(a, b.tail, i)`. The measure is `i`, then the gap from
`b.head` to `Nth(a, i)`. The `HeadLe` milestone (R2's shape) keeps the gap `>= 0` in the b-branch,
and each call's witness `n` gives `n + 1`. Copy the call's `ensures` at its arguments into the
`var n :|`. No `assert` is needed for the bound `n + 1 <= Bound(a, b, i)`. `Bound` is not recursive,
so it unfolds wherever it appears. In the a-branch, `Bound(a.tail, b, i - 1)` mentions
`Nth(a.tail, i - 1)`, which equals `Nth(a, i)` because `Nth(a, i)` (in the goal) unfolds one level.
In the b-branch, `b.head < b.tail.head` comes from unfolding the known `Incr(b)`, and
`b.head < a.head <= Nth(a, i)` from the branch test and `HeadLe(a, i)`. What is left is linear
arithmetic.

## Part 4 · `CompleteB`

Statement: the same for event `j` of `b`, as `FromB(Nth(b, j))`, by position `Bound(b, a, j)`.
Nothing new to learn here: CompleteA with the roles swapped. The branches are still `Merge`'s, so
the branch that emits `b`'s event (`j == 0`, or the call at `(a, b.tail, j - 1)`) is the
else-branch, and the then-branch `a.head <= b.head` keeps `j` and moves `a`. There `HeadLe(b, j)`
gives `a.head <= b.head <= Nth(b, j)`, so the gap `Nth(b, j) - a.head` is `>= 0`. The events of
`a` that come first are those with a timestamp `<=` `Nth(b, j)`, ties included: at most
`Nth(b, j) - a.head + 1`, the `+ 1` in `Bound`. The split must follow `Merge`'s tie rule.
Splitting on `b.head <= a.head` instead gives "assertion might not hold" at the `j == 0` witness
assert: on a tie `Merge` emits `FromA(a.head)`, and the tag tells it apart from `FromB(b.head)`.

## Traps

- **`{:induction false}` on every spec lemma.** Without it, Dafny's own coinduction proves
  `MergeSorted` with an empty body, and its own induction proves `HeadLe` (R2's `R2_auto` probe).
  With the attribute, each recursive call is yours.
- **A helper copy without the attribute is not the exercise.** A greatest lemma with
  `MergeSorted`'s statement and no attribute verifies with an empty body, and `MergeSorted` then
  verifies by calling it; the checker cannot tell. Write the calls. Your own helpers get
  `{:induction false}` too.
- **Only a `decreases` line goes between `// END SPEC` and the body.** A `requires` there would
  weaken the frozen lemma (a `requires false` proves anything). The frozen lemma `Clients` calls
  every spec lemma at arbitrary arguments under exactly its frozen premises, so an added
  `requires` gives "a precondition for this call could not be proved" at that lemma's call in
  `Clients`, with the related location your `requires`.
- **One call does not cover both branches** (R1). `MergeSorted(a, b)`, `MergeSorted(a.tail, b)`
  alone, or `MergeSorted(a.tail, b.tail)` each fail with the postcondition error at
  `InOrder(s.tail)`.
  Two calls written one after the other, without the split, also verify: each call's `requires`
  holds, and the verifier uses the one that matches the branch.
- **`var n :|` does not prove an `exists` by itself.** It only names the witness. The goal still
  needs the new witness written: `assert Nth(Merge(a, b), n + 1) == FromA(Nth(a, i));`. With `n`
  for `n + 1` it is "assertion might not hold".
- **Copy the call's `ensures` into the `var n :|`,** at the call's arguments. Without the call, or
  with a predicate the known `exists` does not give (the wrong stream, the wrong index), the result
  is "cannot establish the existence of LHS values".
- **No arithmetic on the bound variable in your own quantifiers.**
  `exists i: nat :: x == Nth(s, i + 1)` gives the warning "Could not find a trigger", which fails
  the check. Quantify over `Nth(s, i)` and write the `+ 1` in the witness.
- **The `decreases` line goes after `// END SPEC`,** between the frozen header and `{`. Adding it
  inside the spec region changes the frozen text. `decreases i` alone gives "decreases clause might
  not decrease" at the call that keeps `i`. `decreases Bound(a, b, i)` (one component) also
  verifies, with the same `HeadLe` call.
- **"Bounded below by 0" means a missing fact, not a wrong measure** (W1). The gap is `>= 0`
  because `a` is increasing, and that needs `HeadLe(a, i)` before the call.
- **Follow `Merge`'s test, ties included.** In `CompleteB`, a split on `b.head <= a.head` gives
  "assertion might not hold" at the `j == 0` assert: on a tie the output is `FromA(a.head)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a greatest lemma when the stream's body is an `if` | `if test { L(state1); } else { L(state2); }` | R1 |
| the next state of `Merge(a, b)` | `(a.tail, b)` if `a.head <= b.head`, else `(a, b.tail)` | R1 |
| a fact at every position `n` | `lemma {:induction false} L(s, n) { if n > 0 { L(s.tail, n - 1); } }` | R2 |
| the premise of that call from a known greatest predicate | nothing: `Incr(s)` unfolds to `Incr(s.tail)` | R2 |
| prove `exists n :: P(n)` | `assert P(t);` for a concrete `t` | R3 |
| use a known `exists n :: P(n)` | `var n: nat :\| P(n);` | R3 |
| prove `(exists i :: P(i)) ==> (exists i :: Q(i))` | `if exists i :: P(i) { var i :\| P(i); assert Q(t); }` | R3 |
| a witness one position later | `assert Nth(s, i + 1) == …;` from `Nth(s.tail, i)` | R3 |
| recursion that keeps one argument | `decreases e1, e2`: `e1` for the other calls, `e2` lowered by this one | R4 |
| keep an `int` component `>= 0` | a lemma call before the recursive call (`HeadLe(a, i);`) | W1 |
| "event i comes out by position B" | `exists n: nat :: n <= B && Nth(Merge(a, b), n) == FromA(Nth(a, i))`, with `Incr(a)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
