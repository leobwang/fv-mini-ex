# M116 · Minimum number of coins: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants,
`u32`/`u64`/`usize`, `Vec` and its view `v@`, `Vec::new`/`push`, `spec fn`, recursive spec fns,
`Option` with `o is Some` and `o->0`; loop isolation and "every entry pushed so far is right" (M037).
**New here:** a `u64` cell that stands for an `Option<nat>` through the sentinel `u64::MAX` (INF);
testing the sentinel before `+ 1`; a bound that keeps `+ 1` off the sentinel; a loop inside a
loop, which restates the outer loop's facts.

**The INF convention of this topic:** `u64::MAX` means "no value" (no walk, unreachable,
impossible). Exec code never computes `INF + 1`. Here `decode(r)` turns the `u64` back into the
`Option<nat>` the spec talks about: `None` for `u64::MAX`, `Some(r)` for anything else.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M116` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant that supplies the missing fact (R1) |
| invariant not satisfied before loop | the invariant is false at the start, or nothing known there proves it | a fact of the outer loop that the inner invariant starts from (the restated cap), or fix the start value (`best = u64::MAX`) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a missing bound (R3), or an outer fact the inner loop did not restate (R4) |
| possible arithmetic underflow/overflow, on `prev + 1` | `prev` may be the sentinel `u64::MAX` | test `prev != u64::MAX` first (R2) |
| precondition not satisfied, at `dp[i - coin]` | the index may be past the end of the table | `dp.len() == i` in the inner loop's invariant too (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#[trigger]` on the term you mean silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, and an `==` between two `Option`s as
`=~=`, split into `is None` / `is Some` and the payloads `.0`.

---

## Part 1 · `min_coins`

Statement: for `n = coins.len()` coin values `coins` (each usable any number of times) and
`amount <= 1_000_000`, return `r` with `decode(r) == mc(coins@, amount)`: the fewest coins that add
up to exactly `amount`, or `u64::MAX` when no choice of coins does. `mc` is the usual
recurrence: `1 + mc(coins, c - coin)`, minimized over the last coin used. `mc(coins, c)` is
`mcj(coins, c, n)`, and `mcj(coins, c, j)` is that minimum taken over the first `j` values only:
for `c >= 1`, the fewest coins for `c` when the **last coin used** is one of `coins[0], …,
coins[j-1]`; the other coins may be any value. It is not "the fewest using only the first `j`
values": with `coins = [1, 5]`, `mcj(coins, 10, 1)` is `Some(6)` (one coin 1 last, then
`mc(coins, 9) = Some(5)`), while the value 1 alone
needs 10 coins. So `mcj` is `Some(0)` for `c == 0`, `None` for `j == 0`, else `fewer` of
`mcj(coins, c, j - 1)` (last coin among the first `j - 1`) and `one_more(mc(coins, c - coins[j-1]))`
(last coin `coins[j-1]`). That is the inner loop: after `k` steps, `best` is the smallest
`dp[i - coins[x]] + 1` over the `x < k` with `1 <= coins[x] <= i` (the sentinel if there is none).
The recursion is the definition of "fewest" here; that it is the true optimum is not proved (it is
the usual coin-change recurrence). The two call each other; their frozen
`decreases c, coins.len() + 1` and `decreases c, j` are lexicographic: using a coin lowers `c`,
going to `j - 1` lowers `j` with the same `c`. A coin of value 0 is skipped, so it cannot loop. The
spec is an `==` on `Option<nat>`, so `r` is pinned exactly: a wrong count, or a count where the
answer is "impossible", fails.

### A cell that stands for an Option

**R1 · a sentinel cell** changes the **goal list**: the invariant `val(best) == least_even(v@, i)`
says what a `u32` stands for, an `Option<nat>` with `u32::MAX` as `None`. Starting `best` at the
sentinel makes it hold at `i = 0`, and the exec comparison `v[i] < best` is the spec's "the
smaller of the two, `None` loses", because the sentinel is larger than every real value. Placeholders: `val` (the guide's `decode`,
on `u32`), `least_even(s, j)` (the smallest even element of `s[0..j)`, or `None`).

| Experiment | Verifier |
|---|---|
| probe `assert(val(best) is None);` | ✓ known |
| off R1 `val(best) == least_even(v@, i as int),` | ✗ postcondition `val(best) == least_even(v@, v.len() as int)` · ✘ `least_even(old(v).view(), spec_vec_len(old(v))) is None` |

`least_even` recurses on the index `j`, not on `drop_last`, so the verifier unfolds it one level by
itself: no `=~=` step. The exercise's `mcj` recurses on `j` the same way.

### Never add 1 to the sentinel

**R2 · `if r == u32::MAX { … }` before `r + 1`** changes the **context**: past the test,
`r < u32::MAX` is known, so `r + 1` cannot overflow. Adding 1 to the sentinel would overflow, and
it would mean "no value plus one", which is still no value. Placeholders: the cell `r: u32`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = r + 1;` | ✗ overflow `let bad: u32 = r + 1;` · ✘ `r + 1 < 4294967296` |
| off R2 `return r;` | ✗ overflow `r + 1` · ✘ `r + 1 < 4294967296` |

### Keep real values far from the sentinel

**R3 · a bound `r == u32::MAX || r <= n`** (with a small `n`) changes the **context**: a real value
is far below the sentinel, so `r + 1` is a real value again (`val(r + 1)` is `Some`). Without it
`r == u32::MAX - 1` is possible, and `r + 1` lands on the sentinel: a value plus one reads as
"no value". This is not an overflow, so Verus reports no overflow: the error is the wrong value.
Placeholders: the cell `r`, the bound `n <= 1000`.

| Experiment | Verifier |
|---|---|
| off R3 `r == u32::MAX \|\| r <= n,` | ✗ postcondition `val(r) is Some ==> val(s) == Some((r + 1) as nat)` · ✘ `!(val(s) is None)` |

In the exercise the bound is part of the invariant: every real `dp[x]` is at most `x` (each coin
is worth at least 1), and `x <= amount <= 1_000_000`.

### A loop inside a loop

**R4 · the inner loop's invariant** changes the **context** of the inner loop: like the function's
`requires`, the outer loop's invariant is not known in the inner body (loop isolation). Restate
there what the inner body reads, here `w.len() == i` and the entries of `w`. Placeholders: the
table `w: Vec<u64>` with `w[x] == x`, built as "one more than the largest earlier entry".

| Experiment | Verifier |
|---|---|
| off R4 `w.len() == i,` | ✗ precondition `if w[k] + 1 > m {` · ✗ precondition `m = w[k] + 1;` |
| off R4 `forall\|x: int\| 0 <= x < i ==> #[trigger] w[x] == x,` | ✗ overflow `if w[k] + 1 > m {` · ✗ invariant maintained `m == k,` · ✘ `tmp% + 1 < 18446744073709551616` |

The inner loop changes neither `w` nor `i`, so restating costs nothing to prove: each restated
invariant holds on entry because the outer invariant does, and is kept because nothing changes.

### Worked combinations

**W1 · R1 + R2 + R3:** `d` counts the elements since the last 0 of `v`, or is the sentinel before
any 0 (`since(v@, i)`). Invariants: the cap `v.len() <= 1000`, restated; `d` stands for
`since(v@, i)` (R1); `d` is the sentinel or at most `i` (R3). Body: test the sentinel before
`d + 1` (R2).

| Experiment | Verifier |
|---|---|
| off W1 `v.len() <= 1000,` | ✗ invariant maintained `val(d) == since(v@, i as int),` |
| off W1 `val(d) == since(v@, i as int),` | ✗ postcondition `val(d) == since(v@, v.len() as int)` · ✘ `since(old(v).view(), spec_vec_len(old(v))) is None` |
| off W1 `d == u32::MAX \|\| d <= i,` | ✗ invariant maintained `val(d) == since(v@, i as int),` |
| probe `assert(v[i as int] == 0 ==> since(v@, i + 1) == Some(0nat));` | ✓ known |

Without the cap, `d <= i` no longer keeps `d + 1` below the sentinel: the bound and the cap work
together (R3). The probe shows the index-recursive spec unfolding one level by itself.

The exercise puts W1's loop inside R4's nested table: the inner loop over the coins keeps `best`
like W1's `d` (sentinel start, test before `+ 1`, bound `best <= i`), and reads earlier table
entries, whose invariant it restates (R4).

## Traps

- **`prev + 1` on the sentinel.** `dp[i - coin]` may be `u64::MAX`; test it first (R2), or the
  `+ 1` may overflow.
- **`prev + 1` can land on the sentinel without overflowing.** Only a bound (R3) rules out
  `prev == u64::MAX - 1`. Without it the invariant is "not satisfied at end of loop body", although
  the code is right.
- **The bound needs the cap.** `dp[x] <= x` helps only with `x <= amount <= 1_000_000` known. Both
  loops forget `amount <= 1_000_000` (loop isolation): restate it in the outer loop, and as
  `i <= 1_000_000` in the inner one.
- **The inner loop forgets the outer loop's invariant** (R4). Restate `dp.len() == i` and the
  table invariant in the inner loop, or `dp[i - coin]` has "precondition not satisfied" and
  `best`'s invariant fails.
- **Start `best` at `u64::MAX`, not 0.** `mcj(coins@, i, 0)` is `None` for `i >= 1`; with `best = 0`
  the inner invariant is "not satisfied before loop".
- **Skip coins outside `1..=i`.** The spec skips a coin of value 0 or above `c`; so does the exec
  test `1 <= coin && coin <= i`, which also keeps `i - coin` from underflowing.
- **`subrange` is not needed here.** `mcj` recurses on the index, so its value at `k + 1` unfolds
  by itself (W1's probe).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a `u64` that stands for an `Option<nat>` | `invariant decode(best) == spec(…)`, start at `u64::MAX` (`None`) | R1 |
| the smaller of two options, in exec code | `if cand < best { best = cand; }` (the sentinel loses) | R1 |
| `+ 1` on a cell that may be the sentinel | `if prev != u64::MAX { … prev + 1 … }` | R2 |
| `+ 1` must not land on the sentinel | `invariant best == u64::MAX \|\| best <= i`, with the cap on `i` restated | R3 |
| a table entry right and bounded | `forall\|x: int\| 0 <= x < i ==> decode(#[trigger] dp[x]) == … && (dp[x] == u64::MAX \|\| dp[x] <= x)` | R1 R3 |
| an inner loop that reads the table | restate `dp.len() == i` and the table invariant in its invariant | R4 |
| an inner loop that needs a cap | restate it (`i <= 1_000_000`) | R4 W1 |
| unfold an index-recursive spec one step | nothing: `f(s, k + 1)` unfolds by itself | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
