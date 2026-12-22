# H149 · RRT tree: every returned path is collision-free: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants (inside a loop only
the invariants are known), `Vec`, its view `v@` and `push`, `spec fn`, `proof fn`, structs with
methods, `old(self)`/`final(self)` on `&mut self`. **New here:** proving inequalities between
products and cancelling a common factor; `assert forall … implies … by { }`; an exec loop that
decides a `forall`; writing a data-structure invariant yourself; a walk along stored indices; a `Vec`
whose neighbours are related; reversing it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H149` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| assertion failed, on a `by (nonlinear_arith)` assert | its own `requires` do not imply the fact. Nothing else is visible to it | add the missing fact: the sign of a factor (R1, R2), or which end is larger |
| requires not satisfied | a fact in that assert's `requires` is not known at that point | the step before it: a lemma call, or the `if` that assumes it (W1) |
| assertion failed, on an `assert forall … implies … by {` | the block does not prove its conclusion | write the conclusion's parts as asserts at the end of the block |
| precondition not satisfied, on `v[j]` or `o.boss[cur]` | the index is not known to be in range | in a loop: the invariant (R6); elsewhere: the data-structure invariant (R5) |
| precondition not satisfied, at a call | the callee's `requires` is not known; the tree shows which clause | a conjunct of the data-structure invariant, or a loop invariant |
| postcondition not satisfied on `final(…).sound()` (in the exercise `wf()`) | some conjunct is not known at that return; the tree marks which | store something that satisfies it, or strengthen the invariant you started from (R5) |
| invariant not satisfied before loop | not known at the start of the loop | the function's `requires` (here: another conjunct of the data-structure invariant) |
| invariant not satisfied at end of loop body | invariant + guard, then the body, do not give the invariant again | an invariant about the last entry (R7), or a fact about the stored index (R6) |
| decreases not satisfied at end of loop | the measure is not known to get smaller | the stored index must be smaller than the current one (R6) |
| Resource limit (rlimit) exceeded | the solver gave up; the statement may be true | state the fact directly (as an invariant or conjunct) instead of leaving it to be derived |
| note: … not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus listed only the first failures of that function or loop | fix the listed ones and rerun |
| note: recommendation not met (pointing into `vec.rs` or `seq.rs`) | an index in spec code, such as `v[i as int]` in an invariant, is not known to be in range there. It is printed only beside a real error in the same function, and is not an error itself | fix the real errors; the note goes with them |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, `old(self)`
as `mut_ref_current(old(self))` and `final(self)` as `mut_ref_future(old(self))`. `tmp%` and `tmp%%`
are values without a name: a line `tmp%% <= tmp%% ✘` is one half of a chained comparison `a <= b <= c`.

---

## Part 1 · `edge_ok_is_collision_free`

Statement: if `edge_ok(a, b, obs)` (the step from `a` to `b` is at most `STEP` on each axis, and the
bounding box of `a` and `b` overlaps no obstacle), then no obstacle contains a point of the segment
from `a` to `b`. A point of the segment is given by integers `den > 0`, `0 <= t <= den`: it is
`(px / den, py / den)` with `px = (den - t) * a.x + t * b.x`, and `py` alike. `covers(o, den, px, py)`
says `den * o.min_x <= px <= den * o.max_x`, and the same for `y`.

### Products of two variables

**R1 · `assert(F) by (nonlinear_arith) requires P, Q;`** changes the **goal list**: `P` and `Q` are
proved from the context, then `F` is proved from `P` and `Q` alone, by a solver mode that multiplies
inequalities. The ordinary mode treats a product of two variables as an unknown value.
Placeholders: `s p q: int` with `0 <= s`, `p <= q`.

| Experiment | Verifier |
|---|---|
| probe `assert(s * p <= s * q) by (nonlinear_arith);` | ✗ unknown |
| off R1 `assert(s * p <= s * q) by (nonlinear_arith) requires 0 <= s, p <= q;` | ✗ postcondition `s * p <= s * q,` |

The probe fails although both facts are `requires` of the function: the assert does not see them.

**R2 · cancelling a positive factor** changes the **context**: facts scaled by `n` become a fact
without `n`. `n > 0` is essential. With `n == 0` the hypotheses say nothing about `p` and `q`.
Placeholders: `n p q c: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(p <= q) by (nonlinear_arith) requires n >= 0, n * p <= c, c <= n * q;` | ✗ unknown |
| off R2 `assert(p <= q) by (nonlinear_arith) requires n > 0, n * p <= c, c <= n * q;` | ✗ postcondition `p <= q,` |

### Proving a `forall`

**R3 · `assert forall|x| H(x) implies C(x) by { … }`** changes the **goal**: inside the block `x` is
fixed, `H(x)` is known, and the goal is `C(x)`. Afterwards the whole `forall` is known. Write
`implies`, not `==>`. The `#[trigger]` marks the terms that make the verifier use the fact later;
repeat the ones of the statement you prove. Placeholders: `shared_bill(n, m, total)`, which says
`n > 0` people pay `m` each and `total` in all.

| Experiment | Verifier |
|---|---|
| probe `assert(total == n * m);` | ✓ known |
| off R3 `assert(n * m <= n * cap) by (nonlinear_arith) requires n > 0, m <= cap;` | ✗ assertion `implies total <= n * cap by {` |

### Worked combination

**W1 · R1 + R2 + R3:** `n` parcels of at most `hi < limit` each never weigh `n * limit` or more.
Inside the forall, assume that they do (`if n * limit <= sum { … }`), cancel `n`, and get
`limit <= hi`, against `hi < limit`. Nothing has to be written after the contradiction.

| Experiment | Verifier |
|---|---|
| probe `assert(sum <= n * hi);` | ✓ known |
| off W1 `assert(limit <= hi) by (nonlinear_arith) requires n > 0, n * limit <= sum, sum <= n * hi;` | ✗ assertion `implies !(n * limit <= sum) by {` |

In the exercise the scaled bounds are not given: they come from `lemma_between`, one call per axis.
And the contradiction needs four cancelled facts, not one.

## Part 2 · `wf`

Statement: `wf` is yours. Every method relies on it or establishes it, so it must be strong enough for
`path_to` and weak enough that `new` and `extend` can establish it.

**R5 · a data-structure invariant**, required and ensured by every method, changes both sides: its
conjuncts are **context** at the start and **goals** at every return. A method that grows one `Vec`
must grow the other too, and what it stores must satisfy the per-entry conjunct. Placeholders: `o`,
an organisation chart `Org { grade, boss }`; `sound()` says that the two `Vec`s have equal lengths and
that everyone except employee 0 has a boss with a smaller index and at least the same grade. The
`#[trigger]` of that conjunct is the stored entry `self.boss[e]`: reading `o.boss[cur]` in a walk (R6)
is then enough to use it at `cur`, and so is asking for `boss[e] < e` at a return. Moved to
`self.grade[e]`, it makes `r5_hire` fail on `final(o).sound(),` with ✘ on `boss[e] < e`.

| Experiment | Verifier |
|---|---|
| off R5 `old(o).sound(),` | ✗ postcondition `final(o).sound(),` · ✘ `.boss.view().index(e) < e` |
| off R5 `o.boss.push(b);` | ✗ postcondition `final(o).sound(),` · ✘ `spec_vec_len((mut_ref_future(old(o))).boss) == spec_vec_len((mut_ref_future(old(o))).grade)` |
| probe `assert(o.sound());` | ✗ assertion `assert(o.sound());` · ✘ `spec_vec_len((mut_ref_current(o)).boss) == spec_vec_len((mut_ref_current(o)).grade)` |

The probe sits between the two pushes: the invariant may be broken inside a method, as long as it
holds again at the return.

To find `wf`, start from the methods. Each time `path_to` or `extend` lacks a fact about the tree, ask
whether every tree built by `new` and `extend` has it. If so, it is a conjunct.

## Part 3 · `new`

Statement: the tree with only the root, given that the root is in range and in no obstacle. No new
entry: it is R5's other half, establishing the invariant from nothing. The root has no parent, but the
two `Vec`s must still have equal lengths.

## Part 4 · `extend`

Statement: add `q` as a child of node `near`, and return `true`, exactly when `near` is a node and
`edge_ok(nodes[near], q, obs)`. Otherwise change nothing and return `false`. `near` and `q` come from
an untrusted sampler, so nothing is assumed about them except that `q` is in range.

**R4 · deciding a `forall` with a loop** changes the **context** after the loop. "No counterexample so
far" is the invariant; at the end it is the whole `forall`, and at an early `return false` the entry in
hand is the counterexample. A local computed before the loop keeps its value inside, but its meaning is
forgotten: restate it as an invariant. Placeholders: `v: &Vec<u32>`, `q`, whose meaning is the spec
value `quota(base)`.

| Experiment | Verifier |
|---|---|
| off R4 `q == quota(base),` | ✗ postcondition `r <==> forall\|k: int\| 0 <= k < v.len() ==> #[trigger] v[k] <= quota(base),` |
| off R4 `forall\|k: int\| 0 <= k < i ==> #[trigger] v[k] <= q,` | ✗ postcondition `r <==> forall\|k: int\| 0 <= k < v.len() ==> #[trigger] v[k] <= quota(base),` · ✘ `old(v).view().index(k) <= quota(old(base))` |
| probe `assert(!(forall\|k: int\| 0 <= k < v.len() ==> #[trigger] v[k] <= quota(base)));` | ✓ known |

The two failures differ in the return they point to: without the meaning of `q` it is `return false;`,
without the `forall` it is the last `true`.

## Part 5 · `path_to`

Statement: a path from the root to node `i`. Its first point is the root and its last one is node `i`;
no obstacle contains any of its points; every two neighbours are a checked edge, and that edge is
collision-free. The contract does not ask that the points are nodes of the tree, but the parent links
are the edges you already know to be checked.

**R6 · a walk along stored indices** (`cur = o.boss[cur]`) adds three things to the **goal list**: `cur`
is in range, the new `cur` is in range, and the walk ends (`decreases cur`). All three come from the
data-structure invariant at entry `cur`, so the loop invariant carries `sound()` itself. Placeholders:
the `Org` of R5, an employee `i`; the walk shows that the head's grade is at least `i`'s.

| Experiment | Verifier |
|---|---|
| off R6 `o.sound(),` | ✗ invariant maintained `cur < o.grade.len(),` · ✗ invariant maintained `o.grade[i as int] <= o.grade[cur as int],` · ✗ precondition `cur = o.boss[cur];` |
| off R6 `cur < o.grade.len(),` | ✗ invariant maintained `o.grade[i as int] <= o.grade[cur as int],` · ✗ termination `while cur != 0` · ✗ precondition `cur = o.boss[cur];` |
| off R6 `o.grade[i as int] <= o.grade[cur as int],` | ✗ postcondition `o.grade[i as int] <= o.grade[0],` |
| probe `assert(o.grade[i as int] <= o.grade[cur as int]);` | ✓ known |

**R7 · a `Vec` whose neighbours are related** changes the **goal list**: `push` creates one new pair, the
old last entry and the new one. So the invariant needs, beside the `forall` over pairs, what the last
entry is. Placeholders: `w: Vec<u32>`, each entry half of the one before; `c`, the current value.

| Experiment | Verifier |
|---|---|
| off R7 `w@.last() == c,` | ✗ invariant maintained `forall\|k: int\| 0 < k < w.len() ==> #[trigger] w[k] == w[k - 1] / 2,` · ✗ postcondition `w@.last() == 0,` |
| off R7 `forall\|k: int\| 0 < k < w.len() ==> #[trigger] w[k] == w[k - 1] / 2,` | ✗ postcondition `forall\|k: int\| 0 < k < w.len() ==> #[trigger] w[k] == w[k - 1] / 2,` · ✘ `w.view().index(k) == w.view().index(k - 1) / 2` |

**R8 · entries that run backwards** change the **context**: entry `k` is given by a formula in
`n - 1 - k`. Once that is known for every entry, a fact about neighbours follows by itself, because the
verifier applies the `forall` at `k` and at `k + 1`. In exec code write the subtraction so that no
intermediate result is negative: `n - 1 - i` is safe for `i < n`. Placeholders: `n: u32`,
`w: Vec<u32>` counting down to 0.

| Experiment | Verifier |
|---|---|
| off R8 `forall\|k: int\| 0 <= k < i ==> #[trigger] w[k] == n - 1 - k,` | ✗ postcondition `forall\|k: int\| 0 <= k < n - 1 ==> #[trigger] w[k] == w[k + 1] + 1,` |
| probe `let bad: u32 = n - (i + 1) - 1;` | ✗ overflow `let bad: u32 = n - (i + 1) - 1;` |

### Worked combination

**W2 · R3 + R7:** a lemma speaks about one pair; an `assert forall` that calls it speaks about every
pair of neighbours. It works in exec code too, with no `proof { }` around it. Placeholders: the halving
`Vec` of R7, `lemma_square(a, b)`: `0 <= a <= b` gives `square(a) <= square(b)`.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|k: int\| 0 < k < w.len() ==> square(#[trigger] w[k] as int) <= square(w[k - 1] as int));` | ✗ unknown |
| off W2 `lemma_square(w[k] as int, w[k - 1] as int);` | ✗ assertion `implies square(#[trigger] w[k] as int) <= square(w[k - 1] as int) by {` |

The lemma's own `requires` (`w[k] <= w[k - 1]`) is proved from what is known about neighbours. In the
exercise that is the checked-edge fact.

## Traps

- **The direction of an edge.** `edge_ok(p, q, obs)` has the parent first. While you collect the walk
  upwards, the parent comes after the child in the `Vec`.
- **The root's own entry.** `parent[0]` exists but means nothing. A conjunct such as
  `parent[k] < k` claimed for `k == 0` is false, and `new` fails.
- **A bound on `parent[k]` is not enough.** `parent[k] < nodes.len()` keeps the walk inside the tree but
  allows a cycle: "decreases not satisfied at end of loop".
- **Say that every node is free, not only the root.** If `wf` says it for the root alone, the
  free-points invariant of `path_to` fails ("invariant not satisfied before loop"). If you then drop
  that invariant too, the solver runs out of resources in `path_to`. If `wf` says it for every node,
  `path_to` verifies with or without the invariant.
- **`nonlinear_arith` sees only its own `requires`** (R1), not the condition of an `if` around it.
  Which end point is larger must be said in the assert itself: in its `requires`, or on the left of
  the implication it proves.
- **`den > 0`, not `den >= 0`** (R2). `on_segment` provides it.
- **`i32` subtraction can overflow** for arbitrary coordinates. It cannot when both points are
  `in_range`. After `as i64` on both sides it never does.
- **In `reversed`, only the bound on `k` shrinks to `i`.** The index formula keeps the full length.
- **A recursive helper also verifies**, and is shorter: the path to the parent, then push node `i`. But
  its call depth is the depth of the tree, which can overflow a robot's stack. Verus does not check
  that. The skeleton uses loops.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an inequality between products | `assert(s * p <= s * q) by (nonlinear_arith) requires 0 <= s, p <= q;` | R1 |
| cancel a positive factor | `assert(p <= q) by (nonlinear_arith) requires n > 0, n * p <= c, c <= n * q;` | R2 |
| prove a `forall` | `assert forall\|x: int\| H(x) implies C(x) by { … }` | R3 |
| prove `!P` | `if P { … }`, with a contradiction inside | W1 |
| decide a `forall` | a loop with invariant "true for every `k < i`", `return false` at a counterexample | R4 |
| the meaning of a local inside a loop | `invariant q == quota(base)` | R4 |
| facts about the structure in every method | `requires old(self).wf()`, `ensures final(self).wf()` | R5 |
| walk along stored indices | `while cur != 0 invariant o.sound(), cur < o.boss.len(), … decreases cur { cur = o.boss[cur]; }` | R6 |
| relate neighbours of a growing `Vec` | `invariant w@.last() == c, forall\|k: int\| 0 < k < w.len() ==> …` | R7 |
| entries in reverse order | `r[k] == v[v.len() - 1 - k]` | R8 |
| a lemma for every pair of neighbours | `assert forall\|k: int\| … implies … by { lemma(w[k], w[k - 1]); }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
