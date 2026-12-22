# H164 · Ring all-reduce for every n: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` and `proof fn` with `requires`/`ensures`, `int` and `nat`,
`Seq`, `forall`, a lemma call, a recursive `proof fn` with `decreases`. **Seen before, repeated
here** so the sheet stands alone: `Seq::new`, one-level unfolding of a recursive spec fn, and
`assert forall … implies … by { … }`. **New here:** a `Seq` of `Seq`s built by nested `Seq::new`,
a ring index wrapped by one `if` instead of `%`, a trigger at a computed index, induction on a step
count whose `ensures` are `forall`s, and composing two phases, where the first phase's result is the
second phase's `requires`.

**The model.** *All-reduce* is a collective operation: each of `n` nodes starts with its own vector
and ends with the sum of all the vectors. The *ring* algorithm cuts the vector into `n` *chunks*,
and node `i` only ever receives from its predecessor `back(i, 1, n)`. Here `back(i, k, n)` is
`i - k` and `fwd(i, k, n)` is `i + k`, both wrapped into `0 .. n - 1`. `data[i][c]` is node `i`'s
chunk `c`, one `int` standing for the whole chunk. A step is all `n` nodes exchanging one chunk at
the same time, reading the buffers as they were before the step. *Reduce-scatter* (phase 1,
`n - 1` steps) adds partial sums along the ring until each chunk is complete on exactly one node.
*All-gather* (phase 2, `n - 1` steps) copies the complete chunks round the ring. For `n = 4`, chunk
3 in phase 1: node 3 has `d3`; after step 0 node 0 has `d3 + d0`; after step 1 node 1 has
`d3 + d0 + d1`; after step 2 node 2 has all four (`di` is `data[i][3]`). This is the schedule that
libraries such as NCCL use. Links lose nothing and there is no timing, so none of the topic's
InfiniBand rules appear. The numbers are `int`: for floats, `+` is not associative, and the nodes
would still agree with each other but possibly not with a left-to-right sum.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H164` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

**The guide's objects** are not the exercise's (no nodes, chunks or column sums):

- `turn(p, k, m)`: the mark `k` places after mark `p` on a dial of `m` marks, going round once at
  most.
- `table(g, w)`: `g` is a `w × w` table. `stamp(g, w, k)`: round `k` adds 1 to one entry of every
  row `r`, in column `turn(r, k, w)`. `stamps(g, w, k)`: the table after rounds `0 .. k - 1`.
- `odds_below(s, e)`: how many of `s[0] .. s[e - 1]` are odd. `odds_from(s, a, k)`: how many of the
  `k + 1` entries `s[a] .. s[a + k]` are.
- `evens_only(v, e)`: a lemma whose `requires` is a `forall` over all of `v` (R6).

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the recursive call, or the `assert` that supplies the missing fact |
| assertion failed, pointing at an `assert forall` | the block does not prove the statement for an arbitrary value | a lemma call (R6) or an index equation (R3) inside the block |
| precondition not satisfied (at a lemma call, pointing to its `requires`) | the caller does not know that `requires` there. For a `forall`, it is usually missing altogether | an `assert forall` before the call (R6) |
| could not prove termination | the recursive call does not make the `decreases` measure smaller | call at `(k - 1) as nat`, under `if k > 0` (R5) |
| note: … Resource limit (rlimit) exceeded, beside another error | the solver gave up while searching for more errors in the same function | fix the real error first |
| note: recommendation not met | information beside a real error (a spec index not known to be in range). Harmless | fix the real error |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `s[k]` as `s.index(k)`, `x as nat` as `clip(nat, x)`, and a parameter `x`
as `old(x)`.

---

## Part 1 · `ring_all_reduce`

Statement: for every `n >= 2` and every square `data`, `all_reduce(data, n)` is square and its entry
`[i][c]` is `col_sum(data, c, n)`. The proof needs one statement per phase about the buffers after
`k` steps, and a name for the partial sums of phase 1 (`window`, which you write).

### Reading a step function

**R1 · nested `Seq::new(w, |r| Seq::new(w, |c| e))`** changes the **context**: entry `[r][c]` is `e`
at `r` and `c`, for `0 <= r < w` and `0 <= c < w`. No step is needed. Outside that range nothing is
known, so the bounds on the index must be. Placeholders: `g: Seq<Seq<int>>`, `w k r c: int`.

| Experiment | Verifier |
|---|---|
| off R1 `0 <= c < w,` | ✗ postcondition `stamp(g, w, k)[r][c] == g[r][c],` |
| probe `assert(stamp(g, w, k)[r][turn(r, k, w)] == g[r][turn(r, k, w)] + 1);` | ✓ known |
| probe `assert(stamp(g, w, k)[r][w] == g[r][w]);` | ✗ unknown |

### Indices on a ring

**R2 · a wrapped index written with one `if`** keeps the **goal** linear: `turn` has no `%`, so the
verifier proves equations between `turn`s by splitting the cases, with no lemma. One `if` corrects
one lap only: the third probe goes round twice. Placeholders: `0 <= p < m`, `0 <= k < m`.

| Experiment | Verifier |
|---|---|
| probe `assert(turn(turn(p, 1, m), k, m) == turn(p, k + 1, m));` | ✓ known |
| probe `assert(turn(turn(p, m - 1, m), 1, m) == p);` | ✓ known |
| probe `assert(turn(p, 2 * m, m) == p);` | ✗ unknown |

**R3 · a trigger at a computed index, `s[#[trigger] turn(p, k, m)]`,** changes the **context** only
where a term `turn(p, _, m)` appears. A goal about the plain index `q` mentions no such term, so the
`forall` never fires, although `q` is one of its indices. Find the `k` that leads to `q` and assert
`turn(p, k, m) == q`: that mentions the term and ties it to `q`. The verifier can check the equation
(R2), but it does not think of the `k`. Placeholders: `s: Seq<int>`, `p`, `q` in `0 .. m - 1`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(turn(p, k, m) == q);` | ✗ postcondition `s[q] == 7,` |
| probe `assert(s[q] == 7);` | ✓ known |

The same holds when the trigger is a whole entry, `buf[i][fwd(i, 1, n)]` in the exercise: to use it
for the entry `buf[j][c]`, assert that `fwd(j, 1, n) == c`.

### Recursive sums

**R4 · the base case, `assert(f(0) == 0);`** changes the **context**. A call of a recursive spec fn
is unfolded one level where it appears. Unfolding `odds_below(s, 1)` produces `odds_below(s, 0)`,
which stays folded until a line mentions it. Placeholders: `s: Seq<int>`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(odds_below(s, 0) == 0);` | ✗ postcondition `odds_below(s, 1) == odd(s[0]),` |

**R5 · induction on a `nat` count, `lemma(…, (k - 1) as nat)`** changes the **context**: the
recursive call gives the `ensures` at `k - 1`. The other arguments may change freely (here the start
moves from `a` to `a + 1`), and the spec fn should recurse the same way as the lemma. `k - 1` is an
`int`, so the cast to `nat` is required, and `if k > 0` makes it exact. The lemma itself is the
useful pattern "a range is a difference of two prefixes". Placeholders: `s: Seq<int>`, `0 <= a`,
`k: nat`.

| Experiment | Verifier |
|---|---|
| off R5 `r5_range_count(s, a + 1, (k - 1) as nat);` | ✗ postcondition `odds_from(s, a, k) == odds_below(s, (a + k + 1) as nat) - odds_below(s, a as nat),` |
| probe `r5_range_count(s, a + 1, k);` | ✗ termination `r5_range_count(s, a + 1, k);` |

### From one value to all of them

**R6 · `assert forall|a| R(a) implies Q(a) by { lemma(a); }`** changes the **context**: a lemma
about one `a` becomes a `forall`. That is what a callee needs when its own `requires` is a `forall`:
the second step's call is accepted because of the first. Placeholders: `v` with 9 entries, each the
difference between the two ways of counting in R5, so each is 0.

| Experiment | Verifier |
|---|---|
| off R6 `r5_range_count(s, a, 2);` | ✗ assertion `assert forall\|a: int\| 0 <= a < v.len() implies #[trigger] v[a] == 0 by {` |
| off R6 `evens_only(v, 9);` | ✗ postcondition `odds_below(v, 9) == 0,` |

### Worked combinations

**W1 · R1 + R2 + R5: the table after `k` rounds.** Induction on the number of rounds, with two
`forall` clauses: the columns already stamped (`t < k`) and the columns still to come
(`k <= t < w`), which are unchanged. The proof is only the recursive call: the verifier unfolds one
round and matches the clauses itself. But the second clause has to be there. Round `k - 1` adds 1 to
an entry, and only that clause says what the entry was before.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|r: int, t: int\| 0 <= r < w && k <= t < w ==> stamps(g, w, k)[r][#[trigger] turn(r, t, w)] == g[r][turn(r, t, w)],` | ✗ postcondition `stamps(g, w, k)[r][#[trigger] turn(r, t, w)] == g[r][turn(r, t, w)] + 1,` |
| off W1 `w1_after_k_rounds(g, w, (k - 1) as nat);` | ✗ postcondition `stamps(g, w, k)[r][#[trigger] turn(r, t, w)] == g[r][turn(r, t, w)] + 1,` · ✗ postcondition `forall\|r: int, t: int\| 0 <= r < w && k <= t < w ==> stamps(g, w, k)[r][#[trigger] turn(r, t, w)] == g[r][turn(r, t, w)],` |

**W2 · R3 + R6 + W1: every entry, by its plain column.** W1 speaks about columns `turn(r, t, w)`.
For an arbitrary column `c`, name the round `t` that stamped it.

| Experiment | Verifier |
|---|---|
| off W2 `w1_after_k_rounds(g, w, w as nat);` | ✗ assertion `#[trigger] stamps(g, w, w as nat)[r][c] == g[r][c] + 1 by {` |
| off W2 `assert(turn(r, t, w) == c);` | ✗ assertion `#[trigger] stamps(g, w, w as nat)[r][c] == g[r][c] + 1 by {` |

The exercise is W1 twice, once per phase, with R6 between the phases and W2 at the end. Two things
are different. In phase 1 the new entry is not the old one plus 1 but plus the predecessor's
partial sum, so you need a name for that sum. And a step reads the predecessor's row, not only its
own.

## Traps

- **The window follows the data.** `rs_step` adds the predecessor's partial sum to node `i`'s own
  number, so `window` peels off node `i` and continues at `back(i, 1, n)`. A window that starts at
  the far end, or goes the other way, may have the same total, but the induction in `lemma_reduced`
  then does not match the step.
- **`k + 1` nodes, not `k`.** Before any step a node holds its own number: `window` at `k = 0` is
  `data[i][c]`, not 0.
- **The two phases write different chunks in step `k`:** `back(i, k + 1, n)` in phase 1,
  `back(i, k, n)` in phase 2.
- **`n - 1` steps gather only `n - 1` chunks.** `lemma_gathered` at `k = n - 1` covers `t < n - 1`.
  Chunk `back(i, n - 1, n)`, which is `fwd(i, 1, n)`, is the one node `i` finished itself in
  phase 1, and another clause of the lemma covers it.
- **Step 0 of phase 2 is the odd one out.** It copies a chunk that the predecessor *reduced*, and
  the lemma knows that chunk by the name `fwd(j, 1, n)`, not `back(j, _, n)` (R3).
- **An unfolded sum at 1 leaves a folded sum at 0** (R4). This shows up only in the wrapped clause
  of `lemma_window_prefix`, for `i == 0`.
- **`(n - 1) as nat`:** `k` is a `nat` in `rs`, `ag` and `window`, and an `int` in `back`, `rs_step`
  and `ag_step`. Without the casts you get E0308, "mismatched types".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read an entry of a step function | nothing: `Seq::new` gives it, once the index is in range | R1 |
| an equation between ring indices | nothing, or a plain `assert(…);`: linear, no `%` | R2 |
| use `s[#[trigger] turn(p, k, m)]` at a plain index `q` | `assert(turn(p, k, m) == q);` with a `k` you name | R3 |
| the value of a recursive sum at 0 | `assert(f(s, 0) == 0);` | R4 |
| a fact after `k` steps | recursive call at `(k - 1) as nat` under `if k > 0`, `decreases k` | R5 |
| a range sum | the difference of two prefix sums, by induction on the length | R5 |
| a callee's `requires forall …` | `assert forall\|a\| … implies … by { lemma(a); }` before the call | R6 |
| an invariant for a round-by-round process | one clause for what is done, one for what is untouched | W1 |
| "for every column" from "for every round" | name the round inside an `assert forall` | W2 |
