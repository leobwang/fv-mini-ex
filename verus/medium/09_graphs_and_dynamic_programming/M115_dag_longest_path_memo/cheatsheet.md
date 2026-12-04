# M115 · Longest path in a DAG, memoized: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u64`/`usize`,
`Vec` and its view `v@`, `spec fn`, `proof fn`, recursive spec fns. Loop isolation (restate a
`requires` in the invariant, M037 R3). The bridge assert `assert(g.deep_view()[u as int][k as int] == v);`
that lets an exec read `g[u][k]` fire a `forall` stated over `g.deep_view()` (E104). Induction by a
recursive call of a lemma (E106).

**New here:** lexicographic `decreases a, b` on a lemma with two recursive calls, unfolding a call
that an unfolding produced, `decreases` on a recursive exec fn, a `&mut` memo passed down a
recursion, a lemma called inside exec code to rule out an overflow, and a `Vec<Option<u64>>` cache
read with `if let` and written with `set`.

**Symbols.** `n = g.len()`, the number of vertices. `forward(g)`: every entry `g[u][k]` satisfies
`u < g[u][k] < n`, so every edge goes to a larger vertex and `g` has no cycle (E106). `lp(g, u)`:
the number of edges of a longest walk from `u`. `lpmax(g, u, k)`: the largest `lp(g, v) + 1` over
the first `k` entries `v` of `g[u]`, and `0` for `k == 0`; so `lp(g, u) == lpmax(g, u, g[u].len())`.
`memo_ok(g, m)`: `m` has one entry per vertex, and every entry `m[x] == Some(r)` has `r == lp(g, x)`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M115` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply that clause | a lemma call, an invariant or an `assert` that supplies the missing fact |
| precondition not satisfied (`failed precondition` under one `requires` clause) | at a call, the caller does not know the callee's `requires` (for `v[i]`: `i < v.len()`) | restate the fact in the loop invariant, or the bridge assert |
| could not prove termination | at a recursive call, the `decreases` measure is not known to be smaller there | the fact that makes it smaller (R3's bridge assert), or a guard |
| recursive function must have a decreases clause | a recursive exec, proof or spec fn has no `decreases`. Verus stops before verifying | write `decreases e` (R3) |
| possible arithmetic underflow/overflow | an exec `+` may leave `u64` | a bound from a lemma (R5) |
| assertion failed | the asserted fact is not known at that point | the step that would supply it |
| invariant not satisfied before loop / at end of loop body | the invariant is false at the start, or one pass does not keep it | fix the invariant, or add the step the body needs |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, `old(m)` as
`mut_ref_current(…)` and `final(m)` as `mut_ref_future(…)`; `tmp%` is an argument already computed.

---

## Part 1 · `lpmax_bound`

Statement: under `forward(g)`, for a vertex `u` and `0 <= k <= g[u].len()`,
`lpmax(g, u, k) < g.len() - u`. Every walk from `u` climbs through larger vertices, so it has at most
`n - 1 - u` edges. The frozen measure is `decreases g.len() - u, k`, the same as `lpmax`'s.
`longest` needs this bound: its result `c` for a target `v` is known only as `lp(g, v)`, and `c + 1`
must fit in `u64`.

### Two recursive calls under one lexicographic measure

**R1 · `decreases a, b` (lexicographic) on a recursive proof fn** changes the **goal list**: every
recursive call must lower `(a, b)` in order, either `a` smaller (then `b` may be anything) or `a`
kept and `b` smaller. Each call's `ensures` is an induction hypothesis. A lemma about a pair of spec
fns that call each other needs one call per recursive call in the body it unfolds. In the guide,
`part(n, k)` calls `part(n, k - 1)` (`n` kept, `k` smaller) and `pile(k - 1)`, which is
`part(k - 1, k - 1)` (first part `k - 1 < n`). In the exercise, `lpmax(g, u, k)` calls
`lpmax(g, u, k - 1)` and `lp(g, v)`, which is `lpmax(g, v, g[v].len())` with `g.len() - v < g.len() - u`.
The calls alone are not enough: the second call's `ensures` is about `part(k - 1, k - 1)`, but the
unfolding of `part(n, k)` produced `pile(k - 1)`, which stays folded. The third line of
`r1_part_ge`, `assert(pile(k - 1) == part(k - 1, k - 1));`, links the two; it is the next entry's
construct (R2), so it is marked `// ◀ R2` and its row is below. Placeholders: `n k: int`, the
guide's `pile`/`part`.

| Experiment | Verifier |
|---|---|
| off R1 `r1_part_ge(n, k - 1);` | ✗ postcondition `part(n, k) + 5 >= 4 * k` |
| off R1 `r1_part_ge(k - 1, k - 1);` | ✗ postcondition `part(n, k) + 5 >= 4 * k` |
| off R2 `assert(pile(k - 1) == part(k - 1, k - 1));` | ✗ postcondition `part(n, k) + 5 >= 4 * k` |
| probe `r1_part_ge(n, k);` | ✗ termination `r1_part_ge(n, k);` |

The probe calls the lemma on the same arguments: the measure does not drop. The `off R2` row is
`r1_part_ge`'s third line: R2 below explains it on its own.

### Unfolding a call that an unfolding produced

**R2 · an assert that mentions a call** changes the **context**. A recursive spec fn unfolds one
level where a line of the function mentions it (`part(n, n)` in the guide's ensures, or
`lpmax(g, u, k)` in the exercise's). The calls that this unfolding produces (`pile(n - 1)`, or
`lp(g, v)`) stay folded, so nothing links `lp(g, v)` to the `lpmax(g, v, g[v].len())` that the
recursive call's `ensures` is about. An assert that mentions the folded call, such as
`assert(pile(n - 1) == part(n - 1, n - 1));`, unfolds it. Placeholders: `n: int` with
`part(n - 1, n - 1) >= 7`.

| Experiment | Verifier |
|---|---|
| probe `assert(part(n, n) >= pile(n - 1) + 1);` | ✓ known |
| off R2 `assert(pile(n - 1) == part(n - 1, n - 1));` | ✗ postcondition `part(n, n) >= 8` |

The probe shows that `part(n, n)` itself unfolds (it is in the ensures). Being in the probe, the
mention of `pile(n - 1)` also unfolds it, so with the probe in place the step is no longer needed.

## Part 2 · `longest`

Statement: under `forward(g)`, for a vertex `u` and a memo with `memo_ok`, return `lp(g, u)`, leave
`Some(r)` in `memo[u]`, and keep `memo_ok`. The `decreases` clause goes between `// END SPEC` and
the body's `{`: it is yours to write.

### A recursive exec fn

**R3 · `decreases e` on a recursive exec fn** changes the **goal list**: every recursive call must
make `e` smaller and keep it `>= 0` ("could not prove termination" at the call otherwise). Without
the clause Verus rejects the fn before verifying anything. In the guide, `e = t.len() - i`, and the
call on `j = t[i][0]` is smaller only if `i < j`. The `forall` in `ahead(t.deep_view())` says so,
but an exec read `t[i][0]` does not fire it: the bridge assert does (E104), and it also gives the
call's `requires` `j < t.len()`. Placeholders: the jump table `t: &Vec<Vec<usize>>`, a slot
`i: usize`.

| Experiment | Verifier |
|---|---|
| off R3 `decreases t.len() - i,` | ✗ termination `fn r3_land(t: &Vec<Vec<usize>>, i: usize) -> (r: usize)` |
| off R3 `assert(t.deep_view()[i as int][0] == j);` | ✗ termination `r3_land(t, j)` · ✗ precondition `i < t.len()` · ✘ `j < spec_vec_len(t)` |

The first row is "recursive function must have a decreases clause": Verus stops there.

### Passing the memo down

**R4 · a call `f(m)` with `m: &mut`** changes the **context**: `f`'s `requires` about `old(m)` are
goals at the call, and afterwards the caller knows about `m` only what `f`'s `ensures` say about
`final(m)`. In a loop that passes `m` to `f`, the invariant carries the fact the call needs
(`twice_ok(m@)` in the guide, `memo_ok(g.deep_view(), memo@)` in the exercise), and the call's
`ensures` gives it back for the next pass. Placeholders: the cache `m: &mut Vec<Option<u64>>` with
`twice_ok` (every filled entry `m[x]` is `2 * x`).

| Experiment | Verifier |
|---|---|
| off R4 `twice_ok(m@),` | ✗ precondition `twice_ok(old(m)@)` · ✗ postcondition `twice_ok(final(m)@)` · ✘ `twice_ok((mut_ref_current(tmp%)).view())` |

### A bound for `c + 1`

**R5 · `proof { l(x); }` inside an exec fn** changes the **context**: the lemma's `ensures` at `x`
are known for the rest of the function. A value known only as a spec fn (`c == steps(…)` in the
guide, `c == lp(g, v)` in the exercise) has no bound, so `c + 1` may overflow; a bound lemma called
in a proof block supplies one. Placeholders: `t` and `i` as in R3, `c: u64` with
`c == steps(t.deep_view(), i)`, and the guide's own lemma `steps_bound`.

| Experiment | Verifier |
|---|---|
| off R5 `proof { steps_bound(t.deep_view(), i as int); }` | ✗ overflow `c + 1` · ✘ `c + 1 < 18446744073709551616` |

In the exercise the lemma is `lpmax_bound` on `v`'s whole row, `g.deep_view()[v as int].len() as int`:
`longest`'s `ensures` gives `c == lp(g, v)`, which unfolds to that `lpmax` by itself.

### Reading and writing the memo

**R6 · `if let Some(x) = c[i]` and `c.set(i, Some(r))` on a `Vec<Option<u64>>`** change the
**context**. In the `if let` branch, `c[i]` is `Some(x)`, so a `forall` over the filled entries with
trigger `c[x]` fires at `i`: `x` is the cached value. After `c.set(i, Some(r))`, `c[i]` is `Some(r)`
and the length and other entries are unchanged, so the `forall` still holds when `r` is right.
Placeholders: the cache `c` with `twice_ok`, an index `i < 1000`.

| Experiment | Verifier |
|---|---|
| probe `assert(x == 2 * i);` | ✓ known |
| off R6 `c.set(i, Some(r));` | ✗ postcondition `final(c)[i as int] == Some(r)` · ✘ `(mut_ref_future(old(c))).view().index(old(i)) =~= Some(r)` |

### Worked combinations

**W1 · R3 + R4 + R5 + R6:** `steps` computed top-down with a cache passed down the recursion: a hit
returns the cached value; otherwise the bridge assert makes the call smaller and gives its
`requires`, the call keeps the cache right, the bound lemma makes `+ 1` safe, and the result is
stored.

| Experiment | Verifier |
|---|---|
| off W1 `assert(t.deep_view()[i as int][0] == j);` | ✗ termination `let d = w1_steps(t, j, c);` · ✗ precondition `i < t.len()` · ✘ `tmp% < spec_vec_len(tmp%)` |
| off W1 `proof { steps_bound(t.deep_view(), j as int); }` | ✗ overflow `r = d + 1;` · ✘ `d + 1 < 18446744073709551616` |
| off W1 `c.set(i, Some(r));` | ✗ postcondition `final(c)[i as int] == Some(r)` · ✘ `!((mut_ref_future(old(c))).view().index(old(i)) is None)` |

**W2 · a running maximum** matching a spec fn that recurses on the index (`mx(s, k)` calls
`mx(s, k - 1)`): the invariant `b == mx(v@, i as int)` needs no unfolding step, because the
invariant at `i + 1` mentions `mx(v@, i + 1)`, which unfolds to `mx(v@, i)` by itself. `lpmax`
recurses on `k` the same way, so `best == lpmax(g.deep_view(), u as int, i as int)` needs no step
either.

| Experiment | Verifier |
|---|---|
| off W2 `b == mx(v@, i as int),` | ✗ postcondition `b == mx(v@, v.len() as int)` |

The exercise is W1 with W2's loop over `u`'s row in place of the single first jump.

## Traps

- **`decreases` is not in the frozen signature.** Write `decreases g.len() - u,` after `// END SPEC`
  and before `{`. `#[verifier::exec_allows_no_decreases_clause]` is forbidden by the checker.
- **The exec read `g[u][i]` does not fire `forward(g.deep_view())`.** Without the bridge assert the
  recursive call reports "could not prove termination", although the real gap is `u < v`.
- **`requires` are forgotten inside the loop.** Restate `forward(g.deep_view())` and `u < g.len()`.
- **`lp(g, v)` stays folded inside `lpmax_bound`** (R2), but not inside `longest`, where the call's
  `ensures` mentions it.
- **`c + 1` can overflow** as far as the verifier knows: `c == lp(…)` carries no bound. No size cap
  is needed: the lemma gives `lp(g, v) < n - v`, and `n` is a `usize`.
- **`memo_ok` includes `memo.len() == g.len()`**, which `memo.set(u, …)` needs. Keep `memo_ok` in the
  invariant: after the recursive call, only the call's `ensures` describe `memo`.
- **The memo hit is not needed for correctness**, so no checkpoint shows it. It is what makes the
  recursion fast: without it, `longest` recomputes shared vertices. The spec states only the values.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction under a measure `(a, b)` | `decreases a, b,` and one lemma call per recursive call in the spec fn's body | R1 |
| unfold a call that an unfolding produced | an assert that mentions it: `assert(f(y) == …);` | R2 |
| termination of a recursive exec fn | `decreases e,` (after `// END SPEC` when the signature is frozen) | R3 |
| a `forall` over `t.deep_view()` at an exec read `j = t[i][k]` | `assert(t.deep_view()[i as int][k as int] == j);` | R3 |
| keep a `&mut` argument's facts across calls in a loop | the fact the call needs, as an invariant on `m@` | R4 |
| a lemma in exec code | `proof { l(x); }` | R5 |
| return a cached value | `if let Some(x) = c[i] { return x; }` | R6 |
| store a result | `c.set(i, Some(r));` | R6 |
| a running maximum matching an index-recursive spec | `invariant b == f(s, i as int)`, no unfolding step | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
