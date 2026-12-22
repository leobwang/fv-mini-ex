# M285 · Uniform-grid neighbour query is complete when the cell size covers the radius: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is `R1_later_page`, R2 `R2_between`, R3 `R3_all_marks`, R4 `R4_witness`, W1
`W1_skim_exact`). Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, lemma calls, sets, maps, pairs,
`forall` and `exists` in specs. **New here:** division by a variable, a product fact as a lemma, one
one-sided lemma used for both halves of a claim, the `forall` statement, a witness for an `exists`
over several variables, and the message "out of resource".

**Symbols.** All positions are integers in the plane.

| Name | Meaning |
|---|---|
| `pos` | the positions of the particles; particle `i` is at `pos[i]` |
| `C` | the side of a square cell of the grid |
| `CellOf(v, C)` | `v / C`, rounded down: the cell number of the coordinate `v` along its axis |
| `grid` | for a cell, a pair of cell numbers, the set of the particles in it: its **bucket** |
| `GridOK(pos, grid, C)` | every stored bucket holds exactly the particles of its cell |
| `Complete(pos, grid, C)` | every particle's cell is stored |
| `q`, `r` | the point of the query and its radius |
| `InRadius(p, q, r)` | `p` is at distance at most `r` from `q`, compared as squares |
| `Query(pos, grid, C, r, q)` | the particles of the nine cells around `q` that pass `InRadius` |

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M285` checks that. In this guide a failing
probe about products or page numbers shows up as "Verification out of resource" on the name of its
lemma, not as an error on the probe's own line.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (`L`) | the verifier gave up on the lemma `L`: it searched among products until its budget was spent. It names no line. The claim may be true or false | supply the product fact (R1), or move a part of the proof to a lemma of its own (R2, W1). If both are done: the wording of the lemma, see Traps |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures`. For an `exists`: no terms in the proof form a witness | the missing lemma call (R1), or asserts at the witness (R4) |
| function precondition could not be proved (+ related location: the function's `requires`) | a function is applied where its `requires` is not known. `Query` requires `GridOK`, so an assert about `Query` gives this when a bucket of your grid is wrong | another value (R4): each bucket must hold exactly the particles of its cell |
| a precondition for this call could not be proved (+ related location: the clause) | the called lemma's `requires` is not known for these arguments | a hypothesis in your own lemma, or another lemma call before this one |
| assertion might not hold | the asserted fact is not known there | the step that would supply it; for a witness, another value |

---

## Part 1 · `QueryExact`

Statement: if a cell is at least as wide as the radius, looking into the nine cells around `q`
returns exactly the particles within distance `r`.

That nothing wrong is returned is part of `Query`'s own test. That nothing is missed is the
theorem: two points at most `r <= C` apart lie in the same cell or in neighbouring ones, on each
axis. This is arithmetic with products and a division by a variable, which the verifier does badly
on its own, so the work is to cut it into small lemmas.

### Division by a variable

**R1 · a product fact, supplied by a lemma call** changes the **context**. What `/` means is known
with no step: line `n` is on page `n / L`, so `L * (n / L) <= n < L * (n / L) + L` (`OnItsPage` in
the guide has an empty body). That a later line is never on an earlier page is not known (the
probe). The reason is a multiplication: from page `p` being at least one after page `q`, `L * p` is
at least `L * (q + 1)`. The verifier can prove such a fact (`TimesLe` has an empty body too), but it
does not think of it. So assume the opposite of the claim with an `if`, and call `TimesLe` on the
two page numbers. Placeholders: lines `a <= b`, `L` lines per page, `Page(n, L) = n / L`.

| Experiment | Verifier |
|---|---|
| probe `assert Page(a, L) <= Page(b, L);` | ✗ unknown |
| off R1 `TimesLe(L, Page(b, L) + 1, Page(a, L));` | ✗ postcondition `ensures Page(a, L) <= Page(b, L)` |

### One lemma, both halves

**R2 · a one-sided lemma, called twice,** changes the **context** once per call. A claim
`x <= y <= z`, or `-1 <= x - y <= 1`, has two halves. Prove one inequality as a lemma and call it a
second time with other arguments for the other half. Each lemma then has one short search to do.
Without one of the calls the verifier is back among the products, and gives up. Placeholders: a line
`n` between the lines `a` and `b`.

| Experiment | Verifier |
|---|---|
| off R2 `R1_later_page(a, n, L);` | ✗ out of resource `lemma R2_between(a: int, n: int, b: int, L: int)` |
| off R2 `R1_later_page(n, b, L);` | ✗ out of resource `lemma R2_between(a: int, n: int, b: int, L: int)` |

### All elements at once

**R3 · `forall n | R(n) ensures Q(n) { … }`** changes the **context**. Inside the braces `n` is one
arbitrary value with `R(n)` (the probe uses it), so a lemma can be called at `n`. After the
statement, `Q(n)` is known for every `n` with `R(n)`. Placeholders: `ns`, a set of marked lines, all
of them at or after line `a`.

| Experiment | Verifier |
|---|---|
| probe `assert a <= n;` | ✓ known |
| off R3 `R1_later_page(a, n, L);` | ✗ out of resource `lemma R3_all_marks(ns: set<int>, a: int, L: int)` |

### Worked combination

**W1 · R2 + R3:** a reader looks for the marked lines between line `a` and line `b`: `Skim` turns
only the pages from `a`'s to `b`'s and checks the line numbers there. It finds exactly the right
lines. The `<==>` is two claims. The first, that everything found is right, is part of `Skim`'s test
(first probe). The second, that nothing is missed, is not known (second probe): the page of such a
line must be one of the pages turned. R2 says that for one line, and the `forall` statement for all.

| Experiment | Verifier |
|---|---|
| probe `assert forall n :: n in Skim(ns, a, b, L) ==> n in ns && a <= n <= b;` | ✓ known |
| probe `assert forall n :: n in ns && a <= n <= b ==> n in Skim(ns, a, b, L);` | ✗ unknown |
| off W1 `R2_between(a, n, b, L);` | ✗ out of resource `lemma W1_skim_exact(ns: set<int>, a: int, b: int, L: int)` |

## Part 2 · `TooSmallCells`

Statement: for cells narrower than the radius there are particles, a correct and complete grid and a
query that misses a neighbour. So the hypothesis `r <= C` is needed.

**R4 · asserting the conditions at concrete values** changes the **context**: it supplies the witness
of an `exists`. The verifier does not invent values; it takes them from terms in the proof that look
like the conditions. With several variables it needs a value for each. Naming them,
`var a, b, c, L := 0, 1, 2, 2;`, makes no such term, and a condition that leaves out one variable is
not enough either: the first assert says nothing about `c`, the second nothing about `a`. With both,
the verifier checks the remaining conditions by itself. Placeholders: two lines on one page and a
third on a later page.

| Experiment | Verifier |
|---|---|
| off R4 `assert Page(a, L) == Page(b, L);` | ✗ postcondition `ensures exists a: int, b: int, c: int, L: int ::` |
| off R4 `assert Page(b, L) < Page(c, L);` | ✗ postcondition `ensures exists a: int, b: int, c: int, L: int ::` |

## Traps

- **"Out of resource" does not say that the claim is false, nor where it is stuck.** Do not add
  asserts at random to a big lemma. Move one step into a lemma of its own: then the message names
  the step.
- **The wording of a product lemma matters.** In step 3b,
  `CellOf(u, C) - CellOf(v, C) <= 1` or `CellOf(u, C) < CellOf(v, C) + 2` as the `ensures` says the
  same as `CellOf(u, C) <= CellOf(v, C) + 1`, but runs out of resource, also with the product fact
  there. So does `if !(CellOf(u, C) <= CellOf(v, C) + 1)` in place of `>= … + 2`. Write sums with
  `<=` and `>=`, or keep your wording and add, after the product fact, what the argument uses:
  where `u`'s cell begins, where `v`'s cell ends, and the product multiplied out:
  ```dafny
  assert C * CellOf(u, C) <= u;
  assert v < C * CellOf(v, C) + C;
  assert C * (CellOf(v, C) + 2) == C * CellOf(v, C) + 2 * C;
  ```
  The verifier proves each with no step, and what is left has no search among products.
- **Asserting a fact is not proving it.** `assert -r <= u - v <= r;` in the axis lemma, in place of
  the two calls of step 3a, runs out of resource as well.
- **Squares: one side per lemma.** That the square of `d` is at most the square of `r` gives
  `d <= r` with an empty body. The same lemma with `-r <= d <= r` in its `ensures` fails.
- **Squares lose the sign.** `(-3) * (-3) <= (-5) * (-5)`, and `-3 <= -5` is false. The step from
  squares to numbers needs `0 <= r`, so your lemmas need that hypothesis too.
- **`/` rounds down, also for negative numbers.** `-1 / 5 == -1`, so the cell to the left of cell 0
  is cell -1, and no cell is wider than the others.
- **At distance exactly `C` the cell number changes by exactly one**, and for `r = C` that distance
  is allowed. The bound `u <= v + C` in step 3b is not strict.
- **An empty grid is no counterexample.** `Query` returns nothing on it, but it is not `Complete`.
  The assert about `Query` passes, and only the postcondition error stays.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `L * p <= L * q` from `p <= q` | a lemma with `requires 0 < L && p <= q` and an empty body, called at `p` and `q` | R1 |
| an inequality between two quotients | `if` the opposite holds, then the product fact at the two quotients | R1 |
| `L * (n / L) <= n < L * (n / L) + L` | nothing: known | R1 |
| both halves of a two-sided bound | one one-sided lemma, two calls | R2 |
| a lemma's conclusion for every element | `forall n \| R(n) ensures Q(n) { L(n); }` | R3 |
| a `<==>` about a set comprehension | a `forall` statement for the direction the set's own test does not give | W1 |
| a witness for `exists` over several variables | `var` names for the values, then asserts of the conditions, which together mention every variable | R4 |
| a lemma that runs out of resource | move one step into a lemma of its own | R2 |
| a product lemma that still runs out | bounds as sums, no differences; or assert the facts the argument uses (Traps) | R1 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
