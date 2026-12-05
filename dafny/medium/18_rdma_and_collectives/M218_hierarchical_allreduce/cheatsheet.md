# M218 · Two-level all-reduce equals flat all-reduce: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, sequences, slices `s[..k]` and `+`,
`forall` expressions, recursive functions. **New here:** congruence lemmas (equal sums from
agreement on one component), induction by a recursive call on prefixes, `{:induction false}`,
forall statements and the trigger of the fact they produce, extensionality asserts on an append,
and a regrouping lemma stated for any list with the right entries.

**The model in one paragraph.** NCCL's two-level all-reduce on `G` nodes of `L` GPUs: first a
reduce-scatter inside each node (GPU `(g, l)` gets the node's sum of shard `l`), then an
all-reduce across nodes on each rail (rail `l` is GPU `l` of every node; on InfiniBand, IB, each
rail is its own set of RC (Reliable Connection) queue pairs, one connection per pair of GPUs),
then an all-gather inside each node over NVLink, the GPU-to-GPU links inside a node. Only the
middle phase crosses the IB network, and on it GPU `(g, l)` takes part with one shard, shard `l`: 1/L of its vector. The exercise proves the result is the flat one (`HierIsFlat`) and that the middle
phase reads only that one shard (`OneShardSuffices`).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M218` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: a helper's `ensures`), pointing at its `if … {` or `} else {` line | that branch of the induction does not give the `ensures`: the hypothesis for the shorter list is missing, or a fact the unfolding needs is | the recursive call (R1); in an append lemma, the extensionality assert of that branch (R4); in the regrouping lemma, the call of the append lemma (W2) |
| a postcondition could not be proved on this return path (+ related location: the spec lemma's `ensures`), pointing at its `{` | the helper's fact never reached the goal | call the helper (R3, W2); for a `forall` ensures, inside a forall statement (R2) |
| Warning: Could not find a trigger for this quantifier | a `forall` (one you wrote, or the fact a forall statement produces) mentions the bound variable only inside terms the verifier cannot match on, such as a comprehension written out | put the bound variable under a named function, `Rail(y, G, L, l)` (R3); the checker treats this warning as an error |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `OneShardSuffices`

Statement: if two inputs `y` and `y'` of InterAllReduce agree on shard `l` of every GPU `(g, l)`,
then after InterAllReduce GPU `(g, l)` holds the same shard `l` for both. That shard is
`ColSum(Rail(y, G, L, l), l)`: the two rails are different lists, which agree in column `l` only.

### Equal sums from agreement on one component

**R1 · `{:induction false}` plus a recursive call on the prefixes** changes the **context**: the
lemma's `ensures` for the shorter lists becomes known, and the sum peels off the last element, so
one more element gives the claim. The guide's lemma says two lists of crates that agree on the
apples, crate by crate, hold as many apples. The lists themselves need not be equal (the tags may
differ), so no equation between them helps: the probe shows the verifier cannot prove `a == b`.
Without `{:induction false}`, Dafny's automatic induction supplies the call by itself and the
lemma verifies with an empty body. Placeholders: `a b: seq<Crate>` of equal length.

| Experiment | Verifier |
|---|---|
| probe `assert a == b;` | ✗ unknown |
| off R1 `R1_agree(a[..\|a\| - 1], b[..\|b\| - 1]);` | ✗ postcondition `ensures Apples(a) == Apples(b)` |

### One call for every index

**R2 · a forall statement `forall k | 0 <= k < n { L(k); }`** changes the **context**: the call's
`ensures` for every `k` in range, as one `forall` fact. That is how a lemma about one object
proves an `ensures` that is a `forall` over many. Placeholders: two lists of pallets `p q` with
crate-by-crate equal apples.

| Experiment | Verifier |
|---|---|
| off R2 `forall k \| 0 <= k < \|p\| { R1_agree(p[k], q[k]); }` | ✗ postcondition `ensures forall k :: 0 <= k < \|p\| ==> Apples(p[k]) == Apples(q[k])` |

**R3 · a named function of the bound variable in the call** changes the **context**: inside
`forall j | … { L(Layer(p, P, n, j), Layer(q, P, n, j)); }` the fact produced is a `forall j`
whose trigger is `Layer(p, P, n, j)`, so the verifier uses it wherever such a term appears, as
when `Tally` unfolds in the `ensures`. The same call with the comprehension written out gives a
`forall j` with no trigger: Dafny warns "Could not find a trigger for this quantifier", the
checker treats warnings as errors, and the fact is never used. Placeholders: `P` pallets of `n`
crates (`Stack(p, P, n)`), `Layer(p, P, n, j)` crate `j` of every pallet, and `Tally(p, P, n)[k][j]`
the apples of layer `j`, copied onto pallet `k`.

**The R3 experiment is a swap**, which the table cannot hold: comment out the `◀ R3` line *and*
uncomment the probe below it. You get the warning "Could not find a trigger for this quantifier"
at the probe's line and "a postcondition could not be proved on this return path" at
`R3_layers`' `{`, related location its `ensures`: the same two failures as the exercise's
`OneShardSuffices` with the rails written out. The two rows below are the single toggles.
Turning off the `◀ R3` line alone removes the whole forall statement, so it only repeats R2 (no
statement, no fact). The probe alone, with the `◀ R3` line still in place, gives just the
warning: the named call still supplies the fact.

| Experiment | Verifier |
|---|---|
| off R3 `forall j \| 0 <= j < n { R1_agree(Layer(p, P, n, j), Layer(q, P, n, j)); }` | ✗ postcondition `ensures forall k, j :: 0 <= k < P && 0 <= j < n ==> Tally(p, P, n)[k][j] == Tally(q, P, n)[k][j]` |
| probe `forall j \| 0 <= j < n { R1_agree(seq(P, k requires 0 <= k < P => p[k][j]), seq(P, k requires 0 <= k < P => q[k][j])); }` | ✗ unknown |

In the exercise: a helper like `R1_agree` for `ColSum` in column `c`, then
`forall l | 0 <= l < L { … }` calling it on `Rail(y, G, L, l)` and `Rail(y', G, L, l)`.

## Part 2 · `HierIsFlat`

Statement: after the three phases, shard `c` of every GPU is `ColSum(Flatten(x, L), c)`, the sum of
shard `c` over all `G * L` GPUs. The verifier unfolds the phases by itself: the goal is
`ColSum(Rail(IntraReduceScatter(x, G, L), G, L, c), c) == ColSum(Flatten(x, L), c)`, and row `g'`
of that rail holds `ColSum(x[g'], c)` in column `c`. What is left is "the sum of the node sums is
the sum over the flattened list", an induction on the number of nodes.

### Splitting a sum over `+`

**R4 · extensionality asserts on an append** change the **context**. `Apples(a + b)` unfolds to
`Apples((a + b)[..|a + b| - 1])` plus the last crate, and the verifier does not see by itself that
this prefix is `a + b[..|b| - 1]`, or that `a + b` is `a` when `b` is empty. The assert makes it
compare the two sequences element by element; afterwards they are the same term. Placeholders:
`a b: seq<Crate>`.

| Experiment | Verifier |
|---|---|
| off R4 `assert (a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1];` | ✗ postcondition `ensures Apples(a + b) == Apples(a + b[..\|b\| - 1]) + b[\|b\| - 1].apples` |
| off R4 `assert a + b == a;` | ✗ postcondition `ensures Apples(a + b) == Apples(a)` |

### What unfolds by itself

**R5 · one level of a recursive function on a variable** changes the **context** with no step.
`Load(p)` is `Load(p[..|p| - 1]) + p[|p| - 1]` and `Apples(cs)` peels off its last crate, exactly as
written in their bodies. A slice keeps the elements it keeps, so a `forall` requires about `p`
holds for `p[..k]`. What is not known is `Apples` split over the `+` that `Load` builds: that is
the append lemma (W1). Placeholders: a nonempty list of pallets `p`, a nonempty list of crates
`cs`, an index `k < |p| - 1`.

| Experiment | Verifier |
|---|---|
| probe `assert Load(p) == Load(p[..\|p\| - 1]) + p[\|p\| - 1];` | ✓ known |
| probe `assert Apples(cs) == Apples(cs[..\|cs\| - 1]) + cs[\|cs\| - 1].apples;` | ✓ known |
| probe `assert p[..\|p\| - 1][k] == p[k];` | ✓ known |
| probe `assert Apples(Load(p)) == Apples(Load(p[..\|p\| - 1])) + Apples(p[\|p\| - 1]);` | ✗ unknown |

### Worked combinations

**W1 · R1 + R4:** apples over an append, by induction on `b` (the last crate of `a + b` is `b`'s).
Two separate branches: `|b| == 0` with its R4 assert; otherwise the other R4 assert, then the
recursive call on `b[..|b| - 1]`.

| Experiment | Verifier |
|---|---|
| off W1 `assert a + b == a;` | ✗ postcondition `ensures Apples(a + b) == Apples(a) + Apples(b)` |
| off W1 `assert (a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1];` | ✗ postcondition `ensures Apples(a + b) == Apples(a) + Apples(b)` |
| off W1 `W1_append(a, b[..\|b\| - 1]);` | ✗ postcondition `ensures Apples(a + b) == Apples(a) + Apples(b)` |

**W2 · R1 + R5 + W1:** one slip per pallet, slip `k` recording `Apples(p[k])`; the slips hold as
many apples as the whole load. The slips are *any* list whose entry `k` holds pallet `k`'s count,
not a list built from `p`, so the statement survives taking prefixes: the recursive call is on
`p[..k]` and `s[..k]`, and W1 splits the last `+` of `Load(p)`.

| Experiment | Verifier |
|---|---|
| off W2 `W2_slips(p[..k], s[..k]);` | ✗ postcondition `ensures Apples(s) == Apples(Load(p))` |
| off W2 `W1_append(Load(p[..k]), p[k]);` | ✗ postcondition `ensures Apples(s) == Apples(Load(p))` |

In the exercise: helper A is W1 for `ColSum` in column `c`; helper B is W2 with `m` for the slips
and `Flatten(x, L)` for the load; `HierIsFlat` calls B once, with
`m := Rail(IntraReduceScatter(x, G, L), G, L, c)`.

## Traps

- **The two rails are not equal.** In `OneShardSuffices`, `Rail(y, G, L, l)` and
  `Rail(y', G, L, l)` differ outside column `l`, so you cannot rewrite one into the other. You need
  a congruence lemma that looks only at column `c` (R1).
- **Pass `Rail(…)` by name inside the forall statement.** With the comprehension
  `seq(G, g requires 0 <= g < G => y[g][l])` written out instead, Dafny warns "Could not find a
  trigger for this quantifier" at the `forall l` line, the checker counts the warning as an error,
  and `OneShardSuffices` still fails its postcondition (R3).
- **Regroup for any list with the right column, not for the rail.** A helper stated about
  `Rail(IntraReduceScatter(x, G, L), G, L, c)` itself is awkward to induct on, for two reasons.
  `Rail` needs `Shape`, and `Shape` needs `G >= 1`, so there is no base case at 0 nodes. And the
  rail built from `x[..k]` (with `k` nodes) does equal the first `k` rows of the full rail, but
  only element by element: the verifier proves it as a separate lemma, not by itself inside the
  induction, so every step would need that extra call. State the helper for any `m` with
  `m[g][c] == ColSum(x[g], c)` instead: `m[..k]` meets the same `requires` for `x[..k]` with no
  extra step, and the recursion is on `x[..k]`, `m[..k]` (W2).
- **Induction on the second list in the append lemma.** `ColSum` peels off the last vector, and
  the last vector of `a + b` is `b`'s, so the recursion is on `b`. Both branches need their own
  extensionality assert (R4): the base case `a + b == a` is not automatic either.
- **`{:induction false}` is optional on your helpers, but write it.** Without it, Dafny's automatic
  induction proves the column-agreement helper with an empty body, and supplies the recursive
  calls of the other two (the append lemma still needs its asserts, the regrouping lemma its call
  of the append lemma). With it, the induction is yours and the checkpoints are the ones in the
  SKELETON.
- **No `/` or `%` on ranks.** `Flatten` concatenates the nodes' lists, so no proof needs rank
  `r = g * L + l` and its inverse `r / L`, `r % L` (nonlinear arithmetic the verifier handles
  badly).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows: for an induction, usually a missing call or a hypothesis stated too narrowly.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| equal sums from agreement on one column | `lemma {:induction false} Agree(m, m', c) … { if \|m\| > 0 { Agree(m[..\|m\| - 1], m'[..\|m\| - 1], c); } }` | R1 |
| a lemma for every index at once | `forall l \| 0 <= l < L { L(…l…); }` | R2 |
| a forall fact the verifier can use | pass named functions of the bound variable (`Rail(y, G, L, l)`), not a comprehension written out | R3 |
| unfold a sum over `a + b` one step | `assert (a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1];` | R4 |
| `a + b` with `b` empty | `assert a + b == a;` | R4 |
| one level of `Flatten`/`ColSum` on a variable | nothing: known by itself | R5 |
| a sum over a concatenation | induction on `b`: `if \|b\| == 0 { R4 } else { R4; L(a, b[..\|b\| - 1], c); }` | W1 |
| sum of the part sums == sum over the whole | for any `m` with `m[g][c] == ColSum(x[g], c)`: recurse on `x[..k]`, `m[..k]`, then the append lemma | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
