# H043 · Matrix-chain order: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sequences;
2-D arrays (`array2`: `new nat[r, c]`, `T[i, j]`, `T.Length0` rows, `T.Length1` columns) and
nested loops over a table whose inner loop restates the outer facts (E095, H042); ghost predicates
that `reads` an array; a `forall` statement whose body is one lemma call (E024). **New here:** reading a mutually recursive spec (`decreases e1, e2`),
filling a table by the length of an interval, a quantifier over a shifted index, a `downto` loop
that follows a recursion, and an induction whose argument moves up (`decreases k - k0`).

**The model.** A chain of matrices `A_0, …, A_{m-1}` with `m = |d| - 1`: matrix `A_t` has `d[t]`
rows and `d[t + 1]` columns, so neighbours fit together. Multiplying a `p × q` matrix by a
`q × r` one costs `p · q · r` scalar multiplications, and the result is `p × r`. A **piece**
`(i, j)` with `i < j` is the product `A_i ⋯ A_{j-1}`; its **length** is `j - i`, the number of
matrices. Computing a piece means choosing the **last split** `k` (`i < k < j`): compute
`(i, k)` and `(k, j)`, then multiply the `d[i] × d[k]` result by the `d[k] × d[j]` one, for
`d[i] · d[k] · d[j]` more. `Cost(d, i, j)` is the classic recurrence for the piece: `0` for
one matrix, otherwise `Best(d, i, j, i + 1)`, where `Best(d, i, j, k0)` is the minimum over the
splits `k` from `k0` to `j - 1`, recursive in `k0`. Example: `d = [10, 30, 5, 60]` (shapes
10×30, 30×5, 5×60). Splitting at `k = 2` costs `10·30·5 + 10·5·60 = 4500`; at `k = 1`,
`30·5·60 + 10·30·60 = 27000`. So `Cost(d, 0, 3) = 4500`. That this recurrence gives the fewest
multiplications over *all* bracketings (optimal substructure) is the textbook argument; the spec
does not state it. The spec states two things about the result `c`: it is the recurrence's value
`Cost(d, 0, |d| - 1)`, and it is at most the cost of every last split `k` of the whole chain
(no single split beats it). The spec lemma `BestLe` is the induction behind the second; the
milestone `CostLe` turns it into a fact about `Cost`. The table `T` holds `Cost(d, p, q)`
in cell `T[p, q]` for `p < q`; cells with `p >= q` are never used.

**Symbols in the guide.** `x` is a list of positions on a number line. `M[r, c]` is the cell of
the guide's table in row `r`, column `c`. `Br(r, c)` counts the ways to bracket a product of the
factors `r, …, c - 1` (a Catalan number); `BrFrom(r, c, k0)` sums over the last split from `k0`
on. `Hi(x, r, c)` is the highest position among `x[r], …, x[c - 1]`. `Low(x, k)` is the lowest
position among `x[k], …, x[|x| - 1]`. `Mn`, `Mx` are the minimum and maximum of two integers.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H043` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that carries the fact to the end (R3); in a lemma under `{:induction false}`, the recursive call (R4) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass, do not give the invariant again | a missing inner invariant (R2), or an invariant that does not match the loop's direction (R3) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | start `v` at the recursion's last case; check that a `downto` loop starts at the right end |
| a precondition for this call could not be proved (+ related location: the `requires`) | the caller does not know the callee's `requires`, here "every shorter piece is in the table" | a table invariant that covers those cells, and a fill order that writes them first (R2) |
| decreases clause might not decrease · cannot prove termination; try supplying a decreases clause | a recursive call (or a call inside a mutually recursive pair) does not lower the measure | a `decreases` that every call lowers (R1, R4) |
| lower bound must not exceed upper bound | a `for k := hi downto lo` (or `to`) where `lo <= hi` is not known | handle the case with no iterations before the loop |
| index 0 out of range / index 1 out of range | `T[p, q]`: the row `p` is not known `< T.Length0`, or the column `q` not `< T.Length1` | put the dimensions into the predicate or the `requires` |
| assertion might not hold | the asserted fact is not known there | the invariant or the unfolding that would supply it |
| possible violation of postcondition of forall statement | the `ensures` of a `forall k \| R(k) ensures Q(k) { … }` statement does not follow from its body at an arbitrary `k` | the lemma call in the body, or (in `ChainCost`) the fact `c == Cost(d, 0, n - 1)` that turns the lemma's fact about `Cost` into one about `c` |
| out-parameter 'c' … might be uninitialized | the result is never assigned (the stub) | assign it on every path |
| Warning: Could not find a trigger for this quantifier | a `forall` whose body indexes only `T[p, p + len]`: arithmetic on a bound variable cannot trigger it. Warnings fail the checker | bind the shifted index as a second variable, `forall p, q :: … && q == p + len ==> T[p, q] …` (R2) |

---

## Part 1 · `ChainCost`

Statement: return `c == Cost(d, 0, |d| - 1)`, the recurrence's value for the whole chain, and
show that `c` is at most `Cost(d, 0, k) + Cost(d, k, |d| - 1) + d[0] * d[k] * d[|d| - 1]` for every
last split `0 < k < |d| - 1`. The second part is a `forall` statement calling `CostLe` (Part 3)
after `c := T[0, n - 1]`.
`Cost` and `Best` are ghost, so the value must be computed by code: a `|d| × |d|` table `T`,
filled so that every cell is written after the cells it reads, with the milestone `Done` as its
invariant.

### Reading the spec

**R1 · a mutually recursive pair with `decreases e1, e2`** changes the **goal list**: every call
inside the pair, in either direction, must lower the tuple `(e1, e2)` lexicographically (the first
component goes down, or it stays and the second goes down). In the guide, `Br(r, c)` calls
`BrFrom(r, c, r + 1)`: same length `c - r`, second component from `c - r` to `c - r - 1`.
`BrFrom` calls `Br` on shorter pieces (first component down) and itself at `k0 + 1` (second
component down). The exercise's `Cost` and `Best` have exactly this shape. Each function unfolds
the other one level by itself, so `Cost(d, i, j) == Best(d, i, j, i + 1)` and
`Best(d, i, j, j - 1) == Cost(d, i, j - 1) + Cost(d, j - 1, j) + …` need no step; a chain of
several unfoldings on a symbolic `r` is not found. Placeholders: `r c k0: nat`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases c - r, c - k0` | ✗ termination `if c == r + 1 then 1 else BrFrom(r, c, r + 1)` · ✗ termination `Br(r, k0) * Br(k0, c) + (if k0 == c - 1 then 0 else BrFrom(r, c, k0 + 1))` |
| probe `assert Br(r, c) == BrFrom(r, c, r + 1);` | ✓ known |
| probe `assert BrFrom(r, c, c - 1) == Br(r, c - 1);` | ✓ known |
| probe `assert Br(r, r + 3) == 2;` | ✗ unknown |

Without `BrFrom`'s `decreases`, its measure is the default (the parameters `r, c, k0` in order),
which cannot be compared with `Br`'s `(c - r, c - r)`: all four calls fail. The first message
says "decreases clause might not decrease", the other three "cannot prove termination". The last
probe is true (three factors bracket in two ways, and `assert Br(0, 3) == 2;` with concrete numbers
verifies), yet on a symbolic `r` it needs several unfoldings, which the verifier does not chain.
The table never needs more than one unfolding per cell, so this is not a problem for the exercise.

### Filling by length

**R2 · a table filled by the length of the piece** changes the **goal list** of both loops. A
cell that reads cells in a lower row (`Hi` reads `(r + 1, c)`; `Cost` reads `(k, j)` with
`k > i`) is never ready when rows are filled from the top. Every piece it reads is *shorter*, so
an outer loop `for len := 1 to n` and an inner loop `for r := 0 to n - len` over the pieces
`(r, r + len)` write each cell after the cells it reads. The outer invariant: every piece shorter
than `len` is done. The inner loop writes the table, so it restates that (H042) and adds "the
pieces of length `len` that start before `r` are done". That second invariant binds the end of
the piece as `q` with `q == p + len`: written as `forall p :: … M[p, p + len] …` it has no trigger
(see Traps). When the inner loop ends (`r = n - len`), the two invariants together are the outer
one at `len + 1`, with no step. Placeholders: `x: seq<int>`, the table `M: array2<int>` of size
`(|x| + 1) × (|x| + 1)`, the rule `Hi`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall p, q :: 0 <= p < r && q == p + len ==> M[p, q] == Hi(x, p, q)` | ✗ invariant maintained `invariant forall p, q :: 0 <= p < q < n && q - p < len ==> M[p, q] == Hi(x, p, q)` |
| probe `assert len >= 2 ==> M[r + 1, c] == Hi(x, r + 1, c) && M[r, c - 1] == Hi(x, r, c - 1);` | ✓ known |
| probe `assert forall p, q :: 0 <= p < q < n && q - p < len + 1 ==> M[p, q] == Hi(x, p, q);` | ✓ known |

The error is on the **outer** invariant: without the length-`len` fact, the verifier does not know
the pieces of length `len` once the inner loop ends. The first probe is the point of the order:
both neighbours are ready in the body. The second probe is the step from `len` to `len + 1`.

The exercise packs both invariants into one predicate, the milestone `Done(d, T, len, i)`: the
outer loop keeps `Done(d, T, len, 0)`, the inner loop `Done(d, T, len, i)`. Since `Done` already
contains every shorter piece, the inner loop needs no second copy. `Done` reads `T`, so it needs
`reads T` and must guard its own indices: `T.Length0 == |d| && T.Length1 == |d|` first. Once the
end is bound as `q`, no trigger annotation is needed: `forall p, q {:trigger T[p, q]} :: …` in
`Done` verifies exactly as the plain `forall p, q :: …` does.

## Part 2 · `BestOf` (milestone)

Statement: given every shorter piece inside `(i, j)` in `T`, return `Cost(d, i, j)`.

### A loop that follows a recursion

**R3 · `for k := hi downto lo` with `invariant v == F(k)`** changes the **goal list**: the
invariant is proved at `k = hi` on entry and holds at `k = lo` after the loop. In the body `k` has
*already* been decreased (`lo <= k < hi`), so the invariant from the loop head speaks of `k + 1`.
That matches a recursion that counts `k` up toward the end, as `Low(x, k)` is defined from
`Low(x, k + 1)` and `Best(d, i, j, k0)` from `Best(d, i, j, k0 + 1)`. Start `v` at the
recursion's last case (`x[|x| - 1]`; the split `j - 1`); each pass adds the term at `k` in front.
An upward loop would build the minimum from the other end, which `F` does not describe.
Placeholders: `x: seq<int>`, nonempty.

| Experiment | Verifier |
|---|---|
| off R3 `invariant v == Low(x, k)` | ✗ postcondition `ensures v == Low(x, 0)` |
| probe `assert v == Low(x, k + 1);` | ✓ known |
| probe `assert 0 <= k < \|x\| - 1;` | ✓ known |

### Worked combination

**W1 · R1 + R3:** one cell of the bracketings table. The `requires` says every shorter piece
inside `(r, c)` is in `M`. `v` starts at the last split `c - 1`, the loop runs `k` down to
`r + 1` with `invariant v == BrFrom(r, c, k)`, and each pass adds the split at `k`. After the loop
`v == BrFrom(r, c, r + 1)`, which is `Br(r, c)` with no step (R1). For `BestOf`, swap the sum for
`Min` and the product for the split cost, and return `0` first for a single matrix: there the
loop would have `j - 1 < i + 1` ("lower bound must not exceed upper bound").

| Experiment | Verifier |
|---|---|
| off W1 `invariant v == BrFrom(r, c, k)` | ✗ postcondition `ensures v == Br(r, c)` |
| probe `assert v == BrFrom(r, c, r + 1);` | ✓ known |

## Part 3 · `BestLe` (spec lemma) and `CostLe` (milestone)

Statement: `Best(d, i, j, k0)` is at most the cost of every split `k` from `k0` on (`BestLe`,
frozen), and so `Cost(d, i, j)` is at most the cost of every split (`CostLe`): the recurrence
takes the minimum. `BestLe` carries `{:induction false}` and its `decreases k - k0` is given, so
its proof is the call you write. `CostLe` is one call of `BestLe` at `k0 = i + 1` (`Cost` unfolds
to `Best` by itself, R1). `ChainCost` uses `CostLe` at `(0, k, n - 1)` for every `k`.

### An induction that moves up

**R4 · a recursive lemma call at `k0 + 1`, under `{:induction false}`** changes the
**context**: the lemma's `ensures` at `k0 + 1` becomes known (an induction hypothesis). The
default measure (the parameters in order) does not go down when `k0` goes up, so the lemma needs
`decreases k - k0` (frozen in `BestLe`'s spec). Without `{:induction false}` Dafny would find this induction by itself, and
the call would not be needed. Placeholders: `x: seq<int>`, `k0 <= k < |x|`.

| Experiment | Verifier |
|---|---|
| off R4 `decreases k - k0` | ✗ termination `R4_low_le(x, k0 + 1, k);` |
| off R4 `R4_low_le(x, k0 + 1, k);` | ✗ postcondition `ensures Low(x, k0) <= x[k]` |

## Traps

- **Rows from the top do not work here** (R2). `T[i, j]` reads `T[k, j]` with `k > i`, a row
  below. Filling by length works, and so does filling rows from the bottom up
  (`for i := n downto 0`, then `for j := i + 1 to n`): both write every cell after the cells it
  reads. The SKELETON uses the length order.
- **A shifted index gets no trigger.** In the exercise, `Done` with a second conjunct
  `forall p :: 0 <= p < i && 0 < len && p + len < |d| ==> T[p, p + len] == Cost(d, p, p + len)`
  gives "Warning: Could not find a trigger for this quantifier", and the checker rejects warnings.
  Adding `{:trigger T[p, p + len]}` silences the warning but never fires: both loop invariants
  are then "not maintained". Bind the end as `q` with `q == p + len` (R2), or use the one
  disjunction `q - p < len || (q - p == len && p < i)`.
- **`len` can be 0 in a predicate.** `Done` is a predicate over any `len`; a conjunct about the
  pieces `(p, p + len)` without `p < q` (or `0 < len`) applies `Cost` to an empty piece and fails
  with "function precondition could not be proved".
- **`downto` changes `k` before the body** (R3). The invariant at the top of the body is about
  `k + 1` (R3's first probe), and the body adds the split at `k` itself.
- **A single matrix needs its own case** in `BestOf`: `for k := j - 1 downto i + 1` with
  `j == i + 1` has its bounds the wrong way round ("lower bound must not exceed upper bound").
- **The spec cannot force the table** (the GOAL's review rule). A compiled copy of `Cost` and
  `Best` (two `function`s with `ensures r == Cost(d, i, j)` and `ensures r == Best(d, i, j, k0)`,
  the same bodies and `decreases`) makes `c := CostC(d, 0, |d| - 1);`, followed by the `forall`
  of step 6, verify, in exponential time.
  Dafny cannot state running time, and a `BANNED:` line cannot stop it: the guide needs
  `function`, `method` and `decreases` itself. Write the table.
- **`BestLe`: `{ }` would verify without `{:induction false}`.** Dafny finds this induction by
  itself; the frozen attribute turns that off so that the exercise is the call (R4).
- **`c <= …` needs `c == Cost(…)` first.** `CostLe` speaks about `Cost(d, 0, n - 1)`, not about
  `c`. If the table part fails, the `forall` of step 6 fails too ("possible violation of
  postcondition of forall statement"): fix the table first.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact (an invariant, a cell written too late, a measure), not
  a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read `Cost`/`Best`: which call lowers which measure | `(j - i, j - i)` for `Cost`, `(j - i, j - k0)` for `Best`, compared left to right | R1 |
| `Cost` as its first split, or `Best` at its last split | known with no step: one unfolding | R1 |
| fill pieces after the pieces they read | `for len := 1 to n { for i := 0 to n - len { … T[i, i + len] := v; } }` | R2 |
| outer table invariant | every piece with `q - p < len` holds its value | R2 |
| inner table invariant | the outer one, plus `forall p, q :: 0 <= p < i && q == p + len ==> T[p, q] == …` | R2 |
| both in one predicate | `ghost predicate Done(…, len, i) reads T { dims && forall p, q :: … (q - p < len \|\| (q - p == len && p < i)) ==> … }` | R2 |
| a loop that follows a recursion on `k0` up to the end | `v := (last case); for k := hi downto lo invariant v == F(k) { v := (term at k) ⊕ v; }` | R3 |
| one cell of an interval DP | start at split `j - 1`, run `k` down to `i + 1`, `invariant v == Best(d, i, j, k)` | W1 |
| an induction whose argument goes up | `lemma {:induction false} L(k0, k) decreases k - k0 { if k0 < k { L(k0 + 1, k); } }` | R4 |
| "no last split beats `c`" | after `c := T[0, n - 1]`: `forall k \| 0 < k < n - 1 ensures c <= … { CostLe(d, 0, k, n - 1); }` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
