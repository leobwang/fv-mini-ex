# M077 · Coin change ways, in place: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, arrays and
`modifies`, `old(e)`, ghost functions, and nested loops. **New here:** a DP spec given as a frozen
recursive function of two arguments, the aggregate `forall` statement for a whole-array
initialization, a function `requires` that its termination depends on, updating an array in
place so that it holds two generations at once, and, in a nested loop that does one such pass
per generation, the inner invariant on the not-yet-rewritten cells that carries the outer
invariant (R4).

**The DP model** (the topic's "recurrence" kind of DP spec). The answer is a recursive ghost
function, frozen in the spec, and the code must fill a table with its values without calling it.
Here the function is `Ways(coins, i, x)`. `coins` lists coin **kinds**: `coins[t]` is the value
of kind `t`. `Ways(coins, i, x)` is the number of ways to pay the amount `x` with the first `i`
kinds `coins[0], …, coins[i - 1]`, each usable any number of times, order ignored. Kinds are
told apart by position, not by value: two kinds with the same value count as different coins,
so `Ways([1, 1], 2, 2) == 3` (two of kind 0, one of each, two of kind 1), although one way pays
2 with the value 1. When the values are distinct, it is the usual coin-change count. Its
recurrence: `Ways(coins, i, 0) = 1` (pay nothing: one way, the empty one); `Ways(coins, 0, x) =
0` for `x > 0` (no coins); otherwise `Ways(coins, i - 1, x)` (never use kind `i - 1`) plus, when
`coins[i - 1] <= x`, `Ways(coins, i, x - coins[i - 1])` (use it once, then pay the rest with the
same `i` kinds, so it may be used again). It terminates because the
pair `(i, x)` goes down in lexicographic order (`decreases i, x`): the first call lowers `i`, the
second keeps `i` and lowers `x`, which needs `coins[i - 1] > 0`. That is why `Ways` and
`CountWays` both require positive coins. A **generation** is one value of `i`: the array holds
generation `i` when `T[y] == Ways(coins, i, y)` for every cell `y`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M077` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant of the last loop that says what the array holds |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | the initialization before the loop (R1), or (inner loop) the outer invariant that it restates (R4) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | an invariant for the cells not yet rewritten (R3), or a body that reads the generation the invariant needs |
| function precondition could not be proved | a function is applied where its `requires` is not known | a `requires` or an invariant that supplies it (R2) |
| decreases clause might not decrease | a recursive call of a function is not shown to lower its `decreases` | a `requires` that makes the step positive (R2) |
| index out of range | `T[x - c]` with `x - c` not known to be `>= 0` | the guard `c <= x` |
| lower bound must not exceed upper bound | `for x := lo to hi` with `lo <= hi` not known (it is checked before the loop) | start at a bound known to be small enough (`0`) and guard inside |
| a call to a ghost function is allowed only in specification contexts | compiled code calls a `ghost function` (rejected before verification) | compute the value; use the ghost function only in invariants, asserts and specs |
| banned for this problem: `name` (from `./check`, not Dafny) | the code outside the spec uses a name on the `BANNED:` line | do without it: here, one array and no helpers over `coins` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `CountWays`

Statement: `T` is a given array with arbitrary contents. After the method, `T[x]` is
`Ways(coins, |coins|, x)` for every amount `x < T.Length`. `Ways` is ghost, so `T[x] :=
Ways(…)` is rejected; the values come from the recurrence, computed in `T` itself.
`BANNED: new, .., map, imap, seq` forbids, outside the spec, allocating a second array (`new`),
copying `T` into a sequence (`T[..]`, `seq(…)`) or a map, and any helper whose signature names
`seq`, which every helper over `coins` would. The method's `modifies T` lets it write `T`.

### Generation 0

**R1 · `forall k | 0 <= k < a.Length { a[k] := e; }`** (aggregate assignment) changes the
**context**: every cell in the range gets its value at once, and afterwards the verifier knows
`a[k] == e` for every `k` in the range. There is no loop and no invariant. A `for` loop writing
the same values knows nothing about them afterwards unless it has an invariant: the second probe
writes them again with such a loop, and the `ensures` fails. Placeholders: `a: array<nat>`, the
values `e = 2 * k`.

| Experiment | Verifier |
|---|---|
| off R1 `forall k \| 0 <= k < a.Length { a[k] := 2 * k; }` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == 2 * k` |
| probe `assert a.Length > 3 ==> a[3] == 6;` | ✓ known |
| probe `for k := 0 to a.Length { a[k] := 2 * k; }` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == 2 * k` |

### The recurrence

**R2 · a `requires` on a recursive function** changes the **goal list** in two places. Inside the
function it is part of the termination proof: `Hops(d, x - d)` lowers `x` only when `d > 0`, so
without the `requires` the recursive call fails its `decreases`. At every use `Hops(d, t)`, in
code, specs, invariants or asserts, it becomes a goal: `d > 0` must be known there. The lemma's
own `requires d >= 1` supplies it; without that, its `ensures` fails. In the exercise `Ways`
requires `i <= |coins|` and positive coins: every `Ways(coins, i, y)` in your invariants needs
both, and the `for` bounds and `CountWays`'s `requires` give them. One level of the recursion
unfolds by itself, even at symbolic arguments: the lemma has an empty body. Placeholders:
`Hops(d, x)` (hops of length `d` that fit in `x`), `d x: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `requires d > 0` | ✗ termination `if x < d then 0 else 1 + Hops(d, x - d)` |
| off R2 `requires d >= 1` | ✗ precondition `ensures Hops(d, x + d) == Hops(d, x) + 1` |

### The passes

**R3 · rewriting an array in place, front to back,** changes the **context** inside the loop: the
array holds two generations at once. The cells below `k` are already rewritten (the new
generation), the cells from `k` on are not (the old one). The loop writes `a`, so at its head the
verifier forgets every cell that no invariant mentions: each half needs its own invariant.
Without the second, the old value of `a[k]` is unknown when the body adds to it, and the first
is not maintained. The probes, at the start of the body, ask which generation a cell holds:
`a[k]` is still old, and its left neighbour `a[k - 1]` is already new. Placeholders:
`a: array<nat>`, the old generation `old(a[j])`, the new one `old(a[j]) + 1`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall j :: 0 <= j < k ==> a[j] == old(a[j]) + 1` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == old(a[k]) + 1` |
| off R3 `invariant forall j :: k <= j < a.Length ==> a[j] == old(a[j])` | ✗ invariant maintained `invariant forall j :: 0 <= j < k ==> a[j] == old(a[j]) + 1` |
| probe `assert a[k] == old(a[k]);` | ✓ known |
| probe `assert k > 0 ==> a[k - 1] == old(a[k - 1]) + 1;` | ✓ known |
| probe `assert k > 0 ==> a[k - 1] == old(a[k - 1]);` | ✗ unknown |

The last two probes are the exercise's question in small: in an upward pass, a cell to the left
of the cursor (`T[x - c]`, `c > 0`) already holds the new generation.

**R4 · a nested loop that rewrites the array once per outer pass** changes the **context** of the
inner loop: at its head the verifier forgets every cell, so the outer invariant is not known
inside. The inner invariant for the cells not yet rewritten is the outer invariant again, over
`k <= j`; at `k = 0` it is the whole outer invariant, so it holds on entry. When the inner loop
ends (`k = a.Length`), its invariant for the rewritten cells covers the whole array: that is the
outer invariant at `g + 1`, with no step (the probe, after the inner loop). Placeholders:
`a: array<nat>`, `m: nat` passes, generation `g` is `old(a[j]) + g`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall k :: 0 <= k < a.Length ==> a[k] == old(a[k]) + g` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == old(a[k]) + m` · ✗ invariant on entry `invariant forall j :: k <= j < a.Length ==> a[j] == old(a[j]) + g` |
| off R4 `invariant forall j :: k <= j < a.Length ==> a[j] == old(a[j]) + g` | ✗ invariant maintained `invariant forall j :: 0 <= j < k ==> a[j] == old(a[j]) + g + 1` |
| probe `assert forall j :: 0 <= j < a.Length ==> a[j] == old(a[j]) + g + 1;` | ✓ known |

### Worked combinations

**W1 · R3 with a recursive generation: one row of Pascal's triangle, in place.** `Binom(n, k)`
is entry `k` of row `n` (`n` choose `k`): 1 at `k = 0`, 0 for `k > n`, and otherwise Pascal's rule
`Binom(n - 1, k - 1) + Binom(n - 1, k)`. Row `n` is one generation. Entry `k` of the new row needs
the **old** entries `k - 1` and `k`, so the pass runs from the back, `for k := a.Length downto 1`
(the body sees `k = a.Length - 1, …, 1`), and the rewritten cells are the upper part. The probes
confirm that `a[k - 1]`, below the cursor, still holds the old row. `Binom(n + 1, k)` unfolds by
itself, as `Hops` did in R2. `a[0]` is never written: `Binom` is 1 there in every row.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall j :: k <= j < a.Length ==> a[j] == Binom(n + 1, j)` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == Binom(n + 1, k)` |
| off W1 `invariant forall j :: 0 <= j < k ==> a[j] == Binom(n, j)` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == Binom(n + 1, k)` · ✗ invariant maintained `invariant forall j :: k <= j < a.Length ==> a[j] == Binom(n + 1, j)` |
| probe `assert a[k - 1] == Binom(n, k - 1);` | ✓ known |
| probe `assert a[k - 1] == Binom(n + 1, k - 1);` | ✗ unknown |

The direction is set by the recurrence: read a neighbour that must be **old**, run away from it
(downward here); read a neighbour that must be **new**, run towards it (upward, R3's probes).

**W2 · R1 + R4 + W1: rows `0 .. m` of Pascal's triangle in one array.** Row 0 by one aggregate
assignment (R1), then one W1 pass per row, nested (R4). The outer invariant says which row the
array holds; the inner invariants are W1's, and the one for the cells not yet rewritten carries
the outer invariant into the inner loop.

| Experiment | Verifier |
|---|---|
| off W2 `forall k \| 0 <= k < a.Length { a[k] := if k == 0 then 1 else 0; }` | ✗ invariant on entry `invariant forall k :: 0 <= k < a.Length ==> a[k] == Binom(n, k)` |
| off W2 `invariant forall k :: 0 <= k < a.Length ==> a[k] == Binom(n, k)` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == Binom(m, k)` · ✗ invariant on entry `invariant forall j :: 0 <= j < k ==> a[j] == Binom(n, j)` |
| off W2 `invariant forall j :: 0 <= j < k ==> a[j] == Binom(n, j)` | ✗ invariant maintained `invariant forall k :: 0 <= k < a.Length ==> a[k] == Binom(n, k)` · ✗ invariant maintained `invariant forall j :: k <= j < a.Length ==> a[j] == Binom(n + 1, j)` |

The exercise has W2's shape, with `Ways(coins, i, ·)` for `Binom(n, ·)`, and one difference that
is the point of the problem: its recurrence reads `Ways(coins, i + 1, x - c)`, a neighbour in the
**new** generation, so its pass runs upward.

## Traps

- **Upward, not downward.** With `for x := T.Length downto 0` (and the two inner invariants
  mirrored), `T[x - c]` still holds generation `i`, and the rewritten-part invariant is "not
  maintained". That loop computes the ways that use each coin kind at most once (0/1 coins),
  not `Ways`. Reading a saved copy of the old row at `x - c` fails the same way (and the copy
  `T[..]` is banned anyway).
- **The guard `c <= x`.** Without it, `T[x - c]` is "index out of range" at `x < c`. Starting the
  inner loop at `x := c` instead fails before the loop with "lower bound must not exceed upper
  bound", since `c` may exceed `T.Length`.
- **Both halves need an invariant** (R3). The inner loop writes `T`, so the cells from `x` on are
  forgotten unless an invariant names them; the outer invariant does not reach inside (R4).
- **`Ways` is ghost.** `T[x] := Ways(coins, |coins|, x);` is rejected before verification ("a
  call to a ghost function is allowed only in specification contexts").
- **The spec cannot force the in-place DP; the BANNED line closes most detours.** Each of these
  verifies, and `./check` rejects it as "banned for this problem": a compiled copy of `Ways` (a
  non-ghost function `W` with `ensures W(coins, i, x) == Ways(coins, i, x)`) filled in by one
  aggregate `forall`, or by `seq(T.Length, …)`; a recursive method `Wm(coins, i, x) returns (r)`
  with `ensures r == Ways(coins, i, x)` called in a loop (both name `seq<nat>` in their
  signature); a copy of the old row as `T[..]` or `map k | 0 <= k < T.Length :: T[k]`. A
  hand-written list datatype can still hold a copy of `T` and passes `./check`: more work, and
  not the exercise. Write the one-array pass.
- **`T`'s old contents are arbitrary.** Generation 0 must overwrite every cell: without it, the
  outer invariant "could not be proved on entry".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier one was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| set every cell at once, no loop | `forall k \| 0 <= k < a.Length { a[k] := e; }` | R1 |
| generation 0 of `Ways` | 1 at `x = 0`, 0 elsewhere | R1, W2 |
| a function's `requires` at each use | known from a `requires`, a loop bound or an invariant | R2 |
| `decreases i, x` | each call lowers `i`, or keeps `i` and lowers `x` | R2 |
| the array holds generation `g` | `invariant forall y :: 0 <= y < a.Length ==> a[y] == G(g, y)` | R4 |
| a pass in place: rewritten part | `invariant forall y :: 0 <= y < x ==> a[y] == G(g + 1, y)` | R3 |
| a pass in place: part not yet rewritten | `invariant forall y :: x <= y < a.Length ==> a[y] == G(g, y)` | R3, R4 |
| a neighbour in the NEW generation | run towards it: upward for `a[x - c]` | R3 |
| a neighbour in the OLD generation | run away from it: `for k := a.Length downto 1` for `a[k - 1]` | W1 |
| outer invariant at the next generation | nothing: the inner invariant at `x = a.Length` is it | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
