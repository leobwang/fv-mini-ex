# M229 · Grid-stride loop processes every element exactly once: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, recursive functions with
`decreases`, calling one lemma from another, `%` on integers. **New here:** multisets and their
counts `m[x]`, an induction that goes up (`decreases hi - lo` on a lemma), automatic induction and
the measure it follows, `%` by a literal versus a symbolic modulus, and generalizing a fixed claim
to every value of the argument a recursion moves.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M229` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (related location: the lemma's `ensures`) | the count is not known: an induction hypothesis or a helper's fact is missing, or the statement is too weak (or false) to carry its own induction | the call that supplies the fact (R2, W1), the `decreases` that turns on automatic induction (R3), or a stronger statement |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the lemma's measure; for a lemma with no `decreases` that is the parameters in order, and a call on `lo + 1` (or `i + G`) makes the first one bigger | `decreases hi - lo` (R2) |
| decreases expression at index 0 must be bounded below by 0 | reported with the previous one: the default measure's first component (`lo`) is not known to be `>= 0` | the same `decreases` |
| assertion might not hold | the asserted fact is not known there; for a count, usually because it needs an induction | a lemma that proves the count (R2, R3) |
| Verification out of resource | the verifier gave up; here on `%` by a symbolic modulus | a literal modulus (R4), or a lemma about `%` proved separately |

---

## Part 1 · `ExactlyOnce`

Statement: a grid of `G = 512` threads (4 blocks of 128) runs the grid-stride loop
`for (i = g; i < N; i += G) y[i] = ...;`, where `g` is the thread's global index in `0 .. G - 1`.
`Iters(i, N)` is the multiset of elements one thread writes when its loop starts at `i`:
`multiset{i} + Iters(i + G, N)` while `i < N`. `AllWrites(k, N)` is the multiset sum of the writes
of threads `0 .. k - 1`. Prove that `AllWrites(G, N)[x]`, the number of times element `x` is
written, is `1` for `0 <= x < N` and `0` otherwise: every element exactly once, nothing out of
range.

A *multiset* is a set that counts repeats: `multiset{3, 3, 5}` contains `3` twice. Adding two
multisets adds the counts, so a sum over threads records an element written twice as count `2`,
which is what lets the statement say "exactly once". A *grid-stride loop* lets a fixed-size grid
handle any `N`: thread `g` takes `g`, `g + G`, `g + 2G`, … The elements a thread writes are the
`x < N` at or above its start with the same remainder `x % G` as the start; since the `G` threads
start at the `G` different remainders `0 .. G - 1`, every element has exactly one owner.

### Counting in a multiset

**R1 · `m[x]`, the count of `x` in a multiset** changes the **context** with no step. An empty
multiset counts `0` everywhere, `multiset{a}` counts `1` at `a` and `0` elsewhere, and a sum adds
the counts: `(m1 + m2)[x] == m1[x] + m2[x]`. A recursive multiset function unfolds by itself: on
literal arguments far enough for a pile of 10 papers but not one of 30, on symbolic arguments one
level. So even "paper `lo` is in `Pile(lo, hi)` once" is unknown: after one unfolding it still
needs "`Pile(lo + 1, hi)` has no paper `lo`", which is an induction (R3). Counts over a symbolic
range come from a lemma (R2). No step: every probe is either known or unknown. Placeholders:
`Pile(lo, hi)` = the papers `lo .. hi - 1`, `lo < hi`.

| Experiment | Verifier |
|---|---|
| probe `assert (multiset{3} + multiset{3, 5})[3] == 2;` | ✓ known |
| probe `assert Pile(lo, hi)[x] == (if x == lo then 1 else 0) + Pile(lo + 1, hi)[x];` | ✓ known |
| probe `assert Pile(0, 10)[7] == 1;` | ✓ known |
| probe `assert Pile(0, 30)[20] == 1;` | ✗ unknown |
| probe `assert Pile(lo, hi)[lo] == 1;` | ✗ unknown |

### Induction that goes up

**R2 · `decreases hi - lo` and a call on `lo + 1`** change the **goal list**. The call
`R2_count(lo + 1, hi, x)` puts the lemma's `ensures` at `lo + 1` into the context: that is the
induction hypothesis. It also adds the goal that the lemma's measure shrinks. The default measure
is the parameters in order, and `lo + 1` is bigger than `lo`, so the lemma needs
`decreases hi - lo`, the same measure as the function `Pile` it follows. The statement is about
EVERY `lo` (any start, not only `0`): that is what makes the hypothesis at `lo + 1` usable. In the
guide, `{:induction false}` stops Dafny from doing the call itself (R3), so the call is a visible
step. Placeholders: `lo hi x: int`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases hi - lo` | ✗ termination `R2_count(lo + 1, hi, x);` · ✗ termination `R2_count(lo + 1, hi, x);` |
| off R2 `if lo < hi { R2_count(lo + 1, hi, x); }` | ✗ postcondition `ensures Pile(lo, hi)[x] == (if lo <= x < hi then 1 else 0)` |

The two termination errors are "cannot prove termination; try supplying a decreases clause" and
"decreases expression at index 0 must be bounded below by 0", both at the call.

**R3 · automatic induction follows the lemma's `decreases`.** A lemma with no attribute gets its
own `ensures` at smaller arguments as known facts, where "smaller" means its `decreases` measure.
This changes the **context**. With `decreases hi - lo` the lemma below verifies with an EMPTY body
(R2's call is made for you); without it, Dafny inducts along the default measure, which `Pile`
does not follow, and the lemma fails. A downward recursion (`w - 1`, as in W1) matches the default
measure and needs no `decreases`. Writing the call yourself is still fine. Placeholders: `x < lo`.

| Experiment | Verifier |
|---|---|
| off R3 `decreases hi - lo` | ✗ postcondition `ensures Pile(lo, hi)[x] == 0` |

### Remainders

**R4 · `x % m` by a literal `m`** changes the **context** with no step. With `m` a constant
written as a number (`WEEK := 7`, the exercise's `G := 512`), the verifier knows that the
remainder lies in `0 .. m - 1`, that adding `m` keeps it, that a number in `0 .. m - 1` is its own
remainder, and that a number `>= 0` with remainder `r` is at least `r`. With a symbolic modulus
`k` the same "adding `k` keeps it" runs out of resource: that is why the exercise fixes the stride
at a literal. No step: every probe is either known or not. Placeholders: `d: int`,
`0 <= r < WEEK`, `k >= 1`.

| Experiment | Verifier |
|---|---|
| probe `assert 0 <= d % WEEK < WEEK;` | ✓ known |
| probe `assert (d + WEEK) % WEEK == d % WEEK;` | ✓ known |
| probe `assert r % WEEK == r;` | ✓ known |
| probe `assert d >= 0 && d % WEEK == r ==> d >= r;` | ✓ known |
| probe `assert (d + k) % k == d % k;` | ✗ out of resource `lemma R4_week(d: int, r: int, k: int)` |

### Worked combination

**W1 · R2 + R3 + R1:** `GRADERS = 3` graders split the exam papers into contiguous piles of
`PILE = 10`, grader `w` taking `w * PILE .. w * PILE + 9`, and every paper `0 .. 29` is graded
exactly once. The fixed claim (all three graders) has no smaller instance to call, so first prove
it for EVERY number `w` of graders: `Graded(w)` counts `x` once exactly when `0 <= x < w * PILE`.
Its induction goes down from `w` to `w - 1`, the default measure, so automatic induction (R3)
supplies the call on `w - 1`. What it cannot supply is the count of the last grader's pile, which is R2's lemma at
that pile. Then the fixed claim is one call at `w = GRADERS`.

| Experiment | Verifier |
|---|---|
| off W1 `if w > 0 { R2_count((w - 1) * PILE, w * PILE, x); }` | ✗ postcondition `ensures Graded(w)[x] == (if 0 <= x < w * PILE then 1 else 0)` |
| off W1 `W1_graded(GRADERS, x);` | ✗ postcondition `ensures Graded(GRADERS)[x] == (if 0 <= x < 30 then 1 else 0)` |

The exercise has the same two levels, with a stride instead of contiguous piles: per thread, an
induction that goes up like R2 (the start moves by `G`), whose formula must say which `x` a start
reaches (remainders, R4); per prefix of threads, an induction down like W1, whose formula must say
which remainders the first `k` threads own.

## Traps

- **The fixed claim cannot be proved by its own induction.** `ExactlyOnce` is about the start
  values `0 .. G - 1` and all `G` threads, but unfolding `Iters(i, N)` moves the start to `i + G`
  and unfolding `AllWrites(k, N)` moves the count to `k - 1`. Calling `ExactlyOnce` on a smaller
  `N` does not help: its count at `N - 1` says nothing about `Iters(i, N)` for the same starts.
  State each helper for EVERY value of the moving argument (R2, W1).
- **The per-thread formula must survive the step to `i + G`.** Writing the remainder as `i`
  (`x % G == i`) is right only for starts below `G`, and the induction passes through `i + G`:
  the helper's postcondition fails. Write `x % G == i % G`.
- **The prefix lemma needs `k <= G`.** For `k > G` the thread indices wrap around remainders and
  some elements count twice, so the formula is false and its postcondition fails.
- **An upward induction needs `decreases N - i`.** Without it, the call on `i + G` fails its
  termination goal ("cannot prove termination…" and "decreases expression at index 0 must be
  bounded below by 0"). With it, automatic induction makes the call optional (R3).
- **A symbolic stride would be a different problem.** `(i + k) % k == i % k` with a symbolic `k`
  runs out of resource (R4). The spec writes `G := 512` as a literal. `G := GRID * BLOCK` is the
  same number, but with it the verifier no longer finishes the prefix lemma: the solution's
  `AllCount` runs out of resource unless it also asserts `(k - 1) % G == k - 1`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact (usually the other
  helper's call, or a statement that is too weak to carry its own induction).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| how often `x` occurs in a multiset | `m[x]`; `(m1 + m2)[x] == m1[x] + m2[x]` is known | R1 |
| a count over a symbolic range | a lemma `ensures F(lo, hi)[x] == (if … then 1 else 0)`, by induction | R2 |
| an induction that goes up (`lo + 1`, `i + G`) | `decreases hi - lo` on the lemma, then `if lo < hi { L(lo + 1, hi, x); }` | R2 |
| let Dafny make the recursive call | the right `decreases` and no `{:induction false}`; the body may be empty | R3 |
| remainder facts by a literal modulus | nothing: `(d + m) % m == d % m`, `0 <= d % m < m` are known | R4 |
| a fact about a fixed start or a fixed count | a helper for EVERY value of the moving argument, then one call at the fixed value | W1 |
| an induction over a prefix of workers | `if w > 0 { PerWorker(w - 1, …); }` (the call on `w - 1` is automatic) | W1, R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
