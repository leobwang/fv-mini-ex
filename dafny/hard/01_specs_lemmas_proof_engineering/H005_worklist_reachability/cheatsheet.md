# H005 · Worklist reachability: a cardinality measure: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `while` and `for` loops with
invariants, a `decreases` clause on a loop, sets (`+` union, `-` difference, `*` intersection,
`<=` subset, `<` proper subset, `in`), `var x :| P(x);` (pick some `x` with `P(x)`),
`ghost var`, sequences (`s + t`, `s[..k]`, `|s|`), and the `forall x | P(x) ensures Q(x) { … }`
statement (see [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md)). **New here:** the
cardinality `|X|` of a finite set and the laws the verifier knows about it, a decomposition
equation that brings those laws into play, an `int` loop measure built from cardinalities (its two
goals: bounded below and decreasing), a ghost snapshot of a set at the start of a pass, an
invariant about the processed part of a worklist, an invariant quantified over all sets, a
predicate defined by `exists` (proved by a witness, used by `:|`), induction on a sequence by a
recursive lemma call, and using a hypothesis over all sets on one set built by a comprehension.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H005` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that carries the missing fact out of the loop (R4, R5), or a decomposition equation (R1, R2) |
| decreases expression at index 0 must be bounded below by 0 at end of loop iteration | component 0 (the first) of the `decreases` tuple is an `int` that may be negative; the verifier must know it is `>= 0` | a fact such as `\|R\| <= \|K\|` in the body (R3) |
| decreases expression might not decrease | the measure is not shown to drop in one pass | the fact that makes it drop, such as `\|R\|` growing (W1) |
| a precondition for this call could not be proved | a lemma is called where its `requires` is not known | call it only in the case where the `requires` holds |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary element | the lemma call that proves it for that element (R6, W3) |
| index out of range | an index is not known to be in bounds | a guard such as `if \|p\| > 1` (R7) |
| element might not be in domain | `g[u]` with `u` not known to be a key of the map `g` | an invariant that keeps `u` among the keys |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass, do not give the invariant again | a stronger invariant, or the missing bound |
| cannot establish the existence of LHS values that satisfy the such-that predicate | `var x :\| P(x);` with no `x` known to satisfy `P` | write `P` so that the verifier sees a witness (Traps) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

The two `decreases` messages are kind `termination` in the experiment tables, and the `forall`
statement message is kind `forall postcondition`.

---

## Part 1 · `CardMono`

Statement: `A <= B` implies `|A| <= |B|`. A milestone: change or delete it freely.

### The cardinality laws, and a decomposition equation

**R1 · a decomposition equation `assert B == X + Y;` (X, Y disjoint)** changes the **context**.
The verifier knows the cardinality laws of `+`, `-` and `*`: `|X + Y| == |X| + |Y|` for disjoint
`X` and `Y`, `|A - B| == |A| - |A * B|`, `|A + {x}| == |A| + 1` for `x !in A`, `|A - {x}| ==
|A| - 1` for `x in A`, and `|X| >= 1` for a nonempty `X`. But it applies a law only to set terms
that occur in the proof, and "a subset is no bigger" is not one of them. An equation that writes
the bigger set as a disjoint union of the smaller one and the rest brings the right terms in; the
verifier proves the equation element by element (extensionality). In the guide:
`A == (A * B) + (A - B)` gives `|A| == |A * B| + |A - B|`, and `|A - B| >= 0` does the rest.
Placeholders: `A B: set<nat>`, the fact `|A * B| <= |A|`.

| Experiment | Verifier |
|---|---|
| off R1 `assert A == (A * B) + (A - B);` | ✗ postcondition `ensures \|A * B\| <= \|A\|` |
| probe `assert \|A\| == \|A * B\| + \|A - B\|;` | ✓ known |

For `CardMono`, decompose `B` into `A` and the rest of `B`.

## Part 2 · `CardLt`

Statement: `A < B` (that is, `A <= B` and `A != B`) implies `|A| < |B|`. A milestone.

### A strict increase

**R2 · rewriting a union as old part + new part** changes the **context**. `A + C` need not be a
disjoint union (`C` may overlap `A`), so its law says little. Rewrite it as `A` plus the part of
`C` that is new, `C - A`, which is disjoint from `A`. That part is not empty, so it has at least one
element. The probe before the step shows that the verifier does not see that by itself.
Placeholders: `A C: set<nat>` with `!(C <= A)` (some element of `C` is missing from `A`).

| Experiment | Verifier |
|---|---|
| probe `assert \|C - A\| >= 1;` | ✗ unknown |
| off R2 `assert A + C == A + (C - A);` | ✗ postcondition `ensures \|A\| < \|A + C\|` |
| probe `assert \|A + C\| == \|A\| + \|C - A\|;` | ✓ known |

For `CardLt`, `B` is `A` plus a nonempty rest. (Another route: pick `x` in `B` but not in `A`,
then `CardMono(A, B - {x})`; mind the witness trap below.)

## Part 3 · `Reach`

Statement: for a valid graph `g` and a node `src`, the frozen worklist loop returns `R`: `src` is in
`R`, `R` is inside `g.Keys` and closed, and `R` is inside every closed set that contains `src`. You
write the loop invariants and the ghost and proof lines at the start and at the end of each pass;
the frozen measure is `decreases |g.Keys| - |R|, |work|`.

### A measure made of cardinalities

**R3 · `decreases |K| - |R|` on a loop** changes the **goal list**: at the end of every pass the
measure must be smaller than at the start of the pass, **and** the `int` measure must be `>= 0`
(bounded below). With `R` growing inside a fixed set `K`, the second goal is `|R| <= |K|`, which the
verifier does not get from `R <= K` (R1). Here the decrease needs no help: adding one new element
adds 1 to `|R|`. Placeholders: `K: set<nat>`, `R` filled one element at a time.

| Experiment | Verifier |
|---|---|
| probe `assert \|R\| <= \|K\|;` | ✗ unknown |
| off R3 `assert K == R + (K - R);` | ✗ termination `decreases \|K\| - \|R\|` |
| probe `assert \|R\| < \|K\|;` | ✓ known |

The error is "decreases expression must be bounded below by 0 at end of loop iteration". With a
tuple measure (`decreases a, b`) it names the component: "at index 0" is `a`.

### Invariants that carry the postconditions

**R4 · an invariant over all sets, `invariant forall S :: P(S) ==> R <= S`,** changes the **goal
list** like any invariant: true at the start, kept by every pass, and known after the loop. It is
how a loop proves "R is the least set with property P": each pass adds only elements that every set
with `P` must contain. Placeholders: `R4_Holds(S, xs)` says `S` holds every element of the
sequence `xs`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall S :: R4_Holds(S, xs) ==> R <= S` | ✗ postcondition `ensures forall S :: R4_Holds(S, xs) ==> R <= S` |
| probe `assert forall S :: R4_Holds(S, xs) ==> xs[i] in S;` | ✓ known |

**R5 · an invariant about the processed part of a worklist** changes the **goal list**. A loop that
takes elements out of a worklist `w` (starting from `w == A`) has processed exactly `A - w`. The
invariant says the job is done for every processed element; when `w` is empty, `A - w` is all of
`A`, so the invariant gives the postcondition. Placeholders: `A: set<nat>`, the job "`2 * x` is in
`D`".

| Experiment | Verifier |
|---|---|
| off R5 `invariant forall x :: x in A - w ==> 2 * x in D` | ✗ postcondition `ensures forall x :: x in A ==> 2 * x in D` |
| probe `assert x in A - w;` | ✗ unknown |
| probe `assert x in A - w && 2 * x in D;` | ✓ known |

The first probe sits before `x` leaves `w`, the second after.

### Worked combinations

**W1 · R1 + R2 + R3:** fill `K` in batches. Each pass picks `x` in `K` but not in `R`, and adds
`x` and `x + 1` (when it is in `K`). The measure is `|K| - |R|`. Bounded below: the decomposition
of `K` at the start of the pass (R1, R3). Decrease: the batch may overlap `R`, so save `R` in a
ghost variable `R0` at the start of the pass (`ghost var R0 := R;`: a value only proofs see), and
at the end write `R` as `R0` plus its new part (R2).

| Experiment | Verifier |
|---|---|
| off W1 `assert K == R + (K - R);` | ✗ termination `decreases \|K\| - \|R\|` |
| probe `assert \|R0\| < \|R\|;` | ✗ unknown |
| off W1 `assert R == R0 + (R - R0);` | ✗ termination `while R != K` |

The two errors differ: without the first step, "must be bounded below by 0 at end of loop
iteration" on the `decreases` line; without the second, "decreases expression might not
decrease" at the `while`. `Reach` gets the same two errors from its frozen measure, and the
same two fixes, as lemma calls (`CardMono`, `CardLt`).

**W2 · R4 + R5:** `D` is the least set that contains `A` and the double of every element of `A`
(`W2_Covers(A, S)`). A worklist `w` runs over `A`. The processed part `A - w` has its doubles in
`D` (R5), and `D` is inside every covering set `S` (R4): it starts as `A` and adds only doubles of
elements of `A`, which `S` contains too.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall x :: x in A - w ==> 2 * x in D` | ✗ postcondition `ensures W2_Covers(A, D)` |
| off W2 `invariant forall S :: W2_Covers(A, S) ==> D <= S` | ✗ postcondition `ensures forall S :: W2_Covers(A, S) ==> D <= S` |

In `Reach` the worklist is not fixed in advance: `R` grows, and the new nodes go into `work`. The
processed part is then `R - work`, and "done" for a node means its successors are in `R`.

## Part 4 · `ReachStep`

Statement: if `u` is reachable from `a` and `w` is a successor of `u`, then `w` is reachable from
`a`. A milestone.

### A predicate defined by `exists`

**R6 · a witness assert for an `exists`** changes the **context**. `Reachable` is an `exists`
over paths. To use one, pick a value with `var p :| P(p);` (the verifier proves some value
exists, then names one). To prove one, the verifier needs a concrete term to try:
`assert P(t);` for a concrete `t` puts `P(t)` in the context, and the `exists` follows from it.
Placeholders: `R6_Chain(s, a, b)` says `s` is a nonempty sequence from `a` to `b` in which each
element is twice the one before; `R6_Linked(a, b)` says some chain runs from `a` to `b`.

| Experiment | Verifier |
|---|---|
| probe `assert R6_Linked(a, 2 * b);` | ✗ unknown |
| off R6 `assert R6_Chain(s + [2 * b], a, 2 * b);` | ✗ postcondition `ensures R6_Linked(a, 2 * b)` |

For `ReachStep`, the extended path is the picked path plus the successor. The same move proves
`Reachable(g, src, src)`: the one-node path `[src]`.

## Part 5 · `PathStaysIn`

Statement: a path from `a` to `b` with `a` in a closed set `S` ends in `S`. A milestone.

### Induction on a sequence

**R7 · a recursive lemma call on the sequence minus its last element** changes the **context**:
the call gives the lemma's `ensures` for the shorter sequence (the induction hypothesis). The
verifier gets the shorter chain's facts from the longer one by itself, and the call terminates
because the sequence gets shorter. `{:induction false}` turns off Dafny's automatic induction, so
the call is needed. Placeholders: `R6_Chain` from R6, the fact `a <= b` along a chain.

| Experiment | Verifier |
|---|---|
| probe `assert a <= s[\|s\| - 2];` | ✗ unknown |
| off R7 `R7_Grows(s[..\|s\| - 1], a, s[\|s\| - 2]);` | ✗ postcondition `ensures a <= b` |
| probe `assert s[\|s\| - 2] >= a;` | ✓ known |

The first probe sits before the call, the second after. For `PathStaysIn`, the last step from
`p[|p| - 2]` (in `S` by the call) to `b` is one use of `Closed`.

## Part 6 · `LeastClosedIsReachable`

Statement: if `R` contains `src`, is closed, and lies inside every closed set that contains `src`,
then `v in R` exactly when `v` is reachable from `src`. So `Reach`'s path-free spec means "the
reachable nodes". Two directions: reachable implies in `R` is `PathStaysIn` on `R` for a picked
path (R6, R7), inside a `forall` statement over `v`; the other direction is below.

### Using a hypothesis over all sets

**R8 · instantiating `forall S :: P(S) ==> R <= S` at a set you build** changes the **context**.
Build the set as a ghost variable with a comprehension `set x | x in K && Q(x)` (finite because it
lies inside `K`), then mention it in a term the hypothesis can match, `P(B)` or `R <= B`. Only then
does the verifier instantiate the hypothesis at `B`. Placeholders: `R8_Big(S, K)` says `S` holds
every element of `K` that is at least 10.

| Experiment | Verifier |
|---|---|
| probe `assert forall x :: x in R ==> x in B;` | ✗ unknown |
| off R8 `assert R8_Big(B, K);` | ✗ postcondition `ensures forall x :: x in R ==> x >= 10` |
| probe `assert R <= B;` | ✓ known |

### Worked combination

**W3 · R6 + R8:** `R` lies inside every set that contains 1 and is closed under doubling inside
`K` (`W3_Up(S, K)`), so every element of `R` is linked from 1. Use the hypothesis on the set `L`
of elements of `K` linked from 1. It contains 1 (the chain `[1]` is the witness, R6). It is closed
under doubling inside `K`: `R6_Twice` for each such element, in a `forall` statement. Then assert
`W3_Up(L, K)` (R8).

| Experiment | Verifier |
|---|---|
| off W3 `assert R6_Chain([1], 1, 1);` | ✗ assertion `assert W3_Up(L, K);` |
| off W3 `R6_Twice(1, x);` | ✗ forall postcondition `forall x \| x in L && 2 * x in K ensures 2 * x in L {` |
| off W3 `assert W3_Up(L, K);` | ✗ postcondition `ensures forall x :: x in R ==> R6_Linked(1, x)` |

In `LeastClosedIsReachable` the set is the reachable nodes of `g`, and closure takes `ReachStep`
for every node `u` of the set and every successor `w` of `u`.

## Traps

- **A subset is not known to be smaller.** `R <= g.Keys` does not give `|R| <= |g.Keys|`, and
  `R0 < R` does not give `|R0| < |R|`. Without them, the frozen measure fails with "must be bounded
  below by 0" and "might not decrease". A decomposition equation (R1, R2) or a milestone call
  supplies each.
- **An empty case split can pass by luck.** In `Reach`, deleting only the call and keeping
  `ghost var R0 := R;` and an empty `if nw != {} { }` verifies at the default settings: the split
  and the name `R0` happen to steer the solver to the built-in union and difference laws. It is
  not a proof. Put anything in the branch (even `assert true;`) or change the solver's random
  seed (`--boogie -randomSeed:1`, `2` or `5`) and the same code gives "decreases expression might
  not decrease". The full solution verifies under every seed tried (1 to 8). Keep the `CardLt` call.
- **Cardinality probes can pass early.** The laws fire on set terms anywhere in the same method
  or lemma, a later line included. In `R1_InterLe`, a probe `assert |A * B| <= |A|;` placed just
  before the step verifies: the step mentions `A - B`, and the law `|A - B| == |A| - |A * B|`
  alone gives the probe. In `R3_Fill` the probe before the step fails, because there the fact
  needs the equation itself. Probe with the step commented out.
- **The witness of `:|`.** `var x :| x in B - A;` gives "cannot establish the existence of LHS
  values that satisfy the such-that predicate", even when `A < B`. Write
  `var x :| x in B && x !in A;`.
- **`CardLt` only when something is new.** Its `requires A < B` fails when `nw` is empty (then `R`
  does not change): "a precondition for this call could not be proved". Guard the call with
  `if nw != {}`; in that case the second component `|work|` drops by itself.
- **`g[u]` needs `u` among the keys.** Without the bound `R <= g.Keys` (with `work <= R`), every
  `g[u]` gives "element might not be in domain".
- **The gaps accept any code.** A line in a gap could reassign `R` or `work`, but the ensures
  pin `R` down (Part 6: they leave only the reachable set). `R := g.Keys` fails leastness, and
  any other computation needs its own invariants for the ensures and cardinality facts for the
  frozen measure.
- **The type of a `:|` variable.** `var s :| P(s);` infers the type from later uses: in `R6_Twice`,
  `s + [2 * b]` makes it `seq<int>`, and the call `R6_Chain(s, a, b)` then fails with "value of
  expression (of type '`seq<int>`') is not known to be an instance of type '`seq<nat>`'". Write
  `var s: seq<nat> :| P(s);`.
- **A hypothesis over all sets fires only on a matching term.** Building `S0` is not enough: the
  verifier instantiates `forall S :: P(S) ==> R <= S` only at a set that occurs in a term `P(S0)`
  or `R <= S0`. In `R8_AllBig`, `assert forall x :: x in R ==> x in B;` fails before the step,
  while `assert R <= B;` verifies even there (it is itself such a term). Without
  `assert Closed(g, S0);` the lemma fails on its ensures.
- **Recursing on a path needs `|p| > 1`.** The call on `p[..|p| - 1]` with `p[|p| - 2]` gives "index
  out of range" without the guard; a one-node path ends where it starts, so it needs no call.
- **Reach's spec has no paths, but the lemma does.** `LeastClosedIsReachable` takes the three
  properties as hypotheses, so it says what any such `R`, the result of `Reach` included, contains.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `\|A\| <= \|B\|` from `A <= B` | `assert B == A + (B - A);` | R1 |
| `\|A\| < \|A + C\|` when `C` has an element outside `A` | `assert A + C == A + (C - A);` | R2 |
| an `int` measure `\|K\| - \|R\|` bounded below | `\|R\| <= \|K\|` in the body: `assert K == R + (K - R);` or a lemma call | R3 |
| the measure to drop when `R` grows | `ghost var R0 := R;` at the start, `\|R0\| < \|R\|` at the end | R2, W1 |
| "R is the least set with P" | `invariant forall S :: P(S) ==> R <= S` | R4 |
| a postcondition about every element of a worklist | `invariant forall x :: x in Done ==> Job(x)`, with `Done` the processed part | R5, W2 |
| pick an element of `B` outside `A` | `var x :\| x in B && x !in A;` | Traps |
| use `exists p :: P(p)` | `var p :\| P(p);` (with its type if needed) | R6 |
| prove `exists p :: P(p)` | `assert P(t);` for a concrete `t` | R6 |
| induction along a sequence | `if \|s\| > 1 { L(s[..\|s\| - 1], …); }` | R7 |
| use `forall S :: P(S) ==> R <= S` at one set | `ghost var B := set x \| x in K && Q(x);` then `assert P(B);` | R8, W3 |
| a fact for every element | `forall x \| P(x) ensures Q(x) { L(x); }` | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
