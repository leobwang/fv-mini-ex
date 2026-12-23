# M273 · Convex geofence: checking waypoints suffices: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `i32`/`u32`,
`Vec` and its view `v@`, `spec fn`, `proof fn`, calling a lemma. The given `side_at` uses the method of E147
(orientation test in `i64` without overflow); you only call it, so E147 is not needed.
**New here:** a `forall` whose trigger is a named spec fn; `assert forall … implies … by` with several
bound variables; identities and signs of products of variables with `by (nonlinear_arith)`, one step at a
time; `r <==> forall …` from an early return in nested loops.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M273` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| assertion failed, pointing at the `implies …` part of an `assert forall` | the block does not prove the conclusion for the arbitrary values | the missing step inside the block (R2, R3, R4) |
| requires not satisfied, pointing into the `requires` of an `assert … by (nonlinear_arith)` | that fact is not known where the `assert` stands | mention the trigger term that supplies it (R1) |
| assertion failed, on an `assert … by (nonlinear_arith)` | the fact does not follow from the assert's own `requires`; nothing else was used | add the missing sign (R4) |
| assert_nonlinear_by: Resource limit (rlimit) exceeded, after a long wait | too many multiplications in one identity | split it: one step per assert (R3) |
| postcondition not satisfied on `r <==> forall …` | the final `true` lacks the `forall`, or some `return false` lacks a counterexample | the invariant that collects what has passed (R5); the test itself |
| invariant not satisfied at end of loop body, on the outer invariant | the inner loop does not hand over what it checked | an inner invariant about the finished part (R5) |
| invariant not satisfied before loop, on an inner invariant | the outer loop does not know the fact either | restate it in the outer invariant too (R6) |
| precondition not satisfied | a `requires` of the callee, or an index bound, is not known at that point | restate the fact in the invariant of the loop you are in (R6) |
| note: while loop (or: function body check): not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus listed only the first failures of that loop (`while` also means a `for` loop) or function body | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `old(v)` is the parameter `v` as passed, `v.view()` is `v@`, and `tmp%` is a value Verus has
no name for.

---

## Part 1 · `leg_inside`

Statement: `poly` lists the corners of a fence, and edge `k` runs from `poly[k]` to the next corner
(from the last one back to `poly[0]`). A point with rational coordinates is written as a pair `v` of
integers and a denominator `den > 0`, and stands for `v / den`. `side(poly, k, v, den)` is `den` times the
cross product of edge `k` with the vector from its start to that point: positive on the left of the edge,
0 on its line. `inside` says that `side >= 0` for every edge. If the ends `p` and `q` of a leg are both
inside, so is the point at the fraction `t / den` of the way, `v = (den - t) * p + t * q`, for every
`0 <= t <= den`.

### Reaching into a `forall`

**R1 · mentioning a trigger term** changes the **context**. `meets(rules, salt, litres)` is a `forall`
over the rules, marked with `#[trigger] margin(rules, k, salt, litres)`. The verifier uses it only at a
`k` for which that term appears. Writing out the formula behind `margin` does not count. Naming the
value is enough: `let g = margin(…);`. Placeholders: `rules: Seq<(int, int)>`, where rule `(a, b)` asks
for `a * salt >= litres * b`; `margin` is by how much a rule is exceeded; `0 <= i < rules.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(rules[i].0 * salt - litres * rules[i].1 >= 0);` | ✗ unknown |
| off R1 `let g = margin(rules, i, salt, litres);` | ✗ postcondition `rules[i].0 * salt >= litres * rules[i].1` |
| probe `assert(g >= 0);` | ✓ known |

### Proving a `forall`

**R2 · `assert forall|x, y| P implies Q by { … }`** changes the **goal**: inside the block it is `Q` for
one arbitrary `x` and `y`, with `P` known. Afterwards the whole `forall` is in the context. The block is the
place to call a lemma about one `x` and `y`. To prove a `forall` from the `ensures`, copy it with its
triggers and write `implies` for the outer `==>`. Placeholders: `ms: Seq<(int, int)>`, a list of mixtures
(salt, litres) that all meet the rules.

| Experiment | Verifier |
|---|---|
| probe `assert(meets(rules, ms[i].0, ms[i].1));` | ✓ known |
| probe `assert(rules[k].0 * ms[i].0 >= ms[i].1 * rules[k].1);` | ✗ unknown |
| off R2 `r1_fire(rules, k, ms[i].0, ms[i].1);` | ✗ assertion `implies (#[trigger] rules[k]).0 * (#[trigger] ms[i]).0 >= ms[i].1 * rules[k].1 by {` |

### Products of variables

**R3 · `assert(A == B) by (nonlinear_arith);`** puts an identity between products in the **context**. The
default solver neither multiplies out a product of variables nor regroups its factors (it knows
`a * m == m * a`, but not `a * (s * m) == s * (a * m)`). The nonlinear prover does both, but its search
grows fast with the number of products: keep each assert to one multiplication step, and chain the
steps. Placeholders: `a, s, m, n: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(a * (s * m + n) == s * (a * m) + a * n);` | ✗ unknown |
| off R3 `assert(a * (s * m + n) == s * (a * m) + a * n) by (nonlinear_arith);` | ✗ postcondition `a * (s * m + n) == s * (a * m) + a * n` |

**R4 · the sign of a product**, `assert(F) by (nonlinear_arith) requires A, B;`, first adds `A` and `B` to
the **goal list**, then proves `F` from them alone. It needs the sign of both factors. State `F` in the
form the next step uses: the default solver does not connect `s * (x - y)` with `s * x - s * y`.
Placeholders: `s >= 0`, `x - y >= 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(s * x - s * y >= 0) by (nonlinear_arith) requires x - y >= 0;` | ✗ unknown |
| probe `assert(s * (x - y) >= 0) by (nonlinear_arith) requires s >= 0, x - y >= 0; assert(s * x - s * y >= 0);` | ✗ unknown |
| off R4 `assert(s * x - s * y >= 0) by (nonlinear_arith) requires s >= 0, x - y >= 0;` | ✗ postcondition `s * x - s * y >= 0` |

In the second probe the first assert verifies and the second one fails.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** mix `s` litres of salt water holding `m` grams per litre with `t` litres
holding `n` grams per litre. If both meet every rule, so does the mixture, with `s * m + t * n` grams in
`s + t` litres. For one arbitrary rule `(a, b)`: name the margins of both sources (R1), split the salt part
and the litres part of the mixture's margin by source (R3), and show that each source's share is `>= 0`
(R4). Adding up is linear, so the last step is free.

| Experiment | Verifier |
|---|---|
| off W1 `let (gm, gn) = (margin(rules, k, m, 1), margin(rules, k, n, 1));` | ✗ assertion `assert(a * m - b >= 0 && a * n - b >= 0);` |
| off W1 `assert(a * (s * m + t * n) == s * (a * m) + t * (a * n)) by (nonlinear_arith);` | ✗ assertion `implies #[trigger] margin(rules, k, s * m + t * n, s + t) >= 0` |
| off W1 `assert((s + t) * b == s * b + t * b) by (nonlinear_arith);` | ✗ assertion `implies #[trigger] margin(rules, k, s * m + t * n, s + t) >= 0` |
| off W1 `assert(s * (a * m) - s * b >= 0) by (nonlinear_arith) requires s >= 0, a * m - b >= 0;` | ✗ assertion `implies #[trigger] margin(rules, k, s * m + t * n, s + t) >= 0` |
| off W1 `assert(t * (a * n) - t * b >= 0) by (nonlinear_arith) requires t >= 0, a * n - b >= 0;` | ✗ assertion `implies #[trigger] margin(rules, k, s * m + t * n, s + t) >= 0` |

The exercise has two coordinates where W1 has one, and in each of them a corner is subtracted before the
multiplication. The weights are `den - t` and `t`, and they add up to `den`.

---

## Part 2 · `mission_ok`

Statement: return `true` exactly when every waypoint is inside the fence. In that case every point of
every leg `wps[j]` to `wps[j + 1]` is inside too. `side_at`, given and verified, computes `side` at a waypoint
(`den = 1`) in `i64`. The coordinate range makes that possible, so `i128` is banned.

### A scan with an early return

**R5 · `ensures r <==> forall …`** puts a different goal at each return in the **goal list**. `return
false` needs one counterexample, and the branch condition is one. The final `true` needs the whole `forall`,
which an invariant collects: every element before `k` passed. Placeholders: `v: &Vec<i32>`,
`all_cold(v@)`: every reading is below zero.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|i: int\| 0 <= i < k ==> #[trigger] v[i] < 0,` | ✗ postcondition `r <==> all_cold(v@),` · ✘ `all_cold(old(v).view())` |
| probe `return false;` | ✗ postcondition `r <==> all_cold(v@),` |
| probe `assert(!all_cold(v@));` | ✓ known |

### A loop inside a loop

**R6 · an inner loop** changes the **context** once more. Its body knows the inner invariant and the range
of the inner index, and nothing from the outer loop: neither the outer invariant nor the range of the
outer index. Whatever the inner body needs is restated in the inner invariant, and it must also be known
in the outer body, where the inner loop starts. Placeholders: `a, b: &Vec<u32>` with entries at most 1000,
the largest sum so far `m: u32`.

| Experiment | Verifier |
|---|---|
| off R6 `i < a.len(),` | ✗ precondition `let sum = a[i] + b[j];` · ✗ overflow `let sum = a[i] + b[j];` |
| off R6 `forall\|p: int\| 0 <= p < a.len() ==> #[trigger] a[p] <= 1000,` | ✗ overflow `let sum = a[i] + b[j];` · ✗ invariant maintained `m <= 2000,` |

The exercise joins R5 and R6: the outer scan's "passed" is itself a `forall`, and the inner loop proves it.
The second `ensures` is then R2 again, with the lemma of Part 1 in the block.

## Traps

- **One big identity does not finish.** With both coordinates in one `nonlinear_arith` assert, Verus runs
  for up to a minute and then reports "Resource limit (rlimit) exceeded". Splitting by coordinate is
  what matters: then one assert per coordinate verifies. Splitting that one again, one multiplication step
  per assert, is the safer habit (R3).
- **`==>` instead of `implies` in an `assert forall`** leaves the left side unknown inside the block. Verus
  only warns: "using ==> in `assert forall` does not currently assume the antecedent" (R2).
- **The hypotheses about `p` and `q` stay silent** until `side` is mentioned at that edge and that point (R1).
  The written-out cross product is not a mention.
- **A helper over `int` needs casts** for the `i32` coordinates: `a.y as int`. A difference such as
  `b.x - a.x` is already an `int`.
- **The next corner in spec code** is `poly[(k + 1) % (poly.len() as int)]`, with the cast.
- **The boundary counts as inside**: the test for "wrong side" is `< 0`, not `<= 0`.
- **The proof never uses convexity**, so it would also go through for a fence with a dent. There, "left of
  every edge" is stricter than "in the polygon". The legs of an accepted mission still stay in the polygon,
  but `mission_ok` would reject some good missions. With a real point-in-polygon test it is the other way round:
  good waypoints pass, but a leg between two of them can leave the polygon. "Every corner turns left" is
  not enough for convexity either: a five-pointed star drawn in one stroke does that. So `convex_ccw`
  compares every edge with every other corner.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a `forall` that sits in a hypothesis | mention its trigger term: `let g = margin(rules, i, salt, litres);` | R1 |
| prove a `forall` | `assert forall\|x: int, y: int\| P implies Q by { … }` | R2 |
| the same in an exec fn | put it inside `proof { … }` | R2 |
| multiply out, or regroup factors | `assert(a * (s * m + n) == s * (a * m) + a * n) by (nonlinear_arith);` | R3 |
| an identity with many products | one step per assert, or a helper `proof fn` per coordinate | R3, W1 |
| the sign of a product | `assert(s * x - s * y >= 0) by (nonlinear_arith) requires s >= 0, x - y >= 0;` | R4 |
| `r <==> forall …` from a scan | `return false` at the first failure, and `invariant forall\|i: int\| 0 <= i < k ==> …` | R5 |
| a fact inside the inner loop | restate it in both invariants, the outer index's range in the inner one | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
