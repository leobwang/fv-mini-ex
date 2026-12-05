# H135 · Decoupled look-back single-pass scan: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R1 is the
predicate `TrackInv` and the lemma after it; W1 is `DeskInv` and `W1_step`). Toggle its step and
watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes, discriminators `d.C?` and
destructors `d.x`, sequence update `s[i := v]` and slices `s[..k]`, `exists` and `forall`; a
protocol as a ghost state machine (`Init`, named steps, `Next`) and the three obligations of an
inductive invariant (M233); designing an invariant by counterexamples to induction and the
induction over a behavior (H075). **New here:** per-block program counters whose local state
(`Looking(j, acc)`) the invariant must describe; a partial sum over a window of blocks, written
as the difference of two prefix sums; naming the block of a `Next` step with `:|` so that a lemma
can be called at its fields; and a `match` expression inside a frozen step predicate.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the conjunct of a predicate that failed. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H135` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, in `InvStep` (+ related location "this proposition could not be proved" at one conjunct of `Inv`) | some step, from a state your `Inv` allows, breaks that conjunct. The state may be one no run reaches: a counterexample to induction | find the step and the bad old state; add a conjunct that rules the state out (R1). If the conjunct is right, a `Sum` unfolding is missing (R2, R3) |
| the same error in `InvSafe` (+ related location at `WF` or at the forall in `Safe`) | `Inv` is too weak to give that fact of `Safe` | keep `WF` and `Safe`'s Prefix fact as conjuncts of `Inv` |
| upper bound below lower bound or above length of sequence, inside `Inv` | a slice `agg[..e]` where `0 <= e <= \|agg\|` is not known; `Inv` is then not even well-formed | add the range of the index to the same conjunct, before the slice |
| index out of range, inside `Inv` | an index `s.status[j]` without `0 <= j < \|agg\|`, or without `WF` known | guard each quantifier with the range and keep `WF` first |
| destructor 'j' can only be applied to datatype values constructed by 'Looking' | `s.pc[b].j` where `s.pc[b].Looking?` is not known | guard the conjunct: `s.pc[b].Looking? ==> …` |
| a precondition for this call could not be proved (+ related location at a conjunct of `Inv`) | a lemma that requires `Inv` is called where `Inv` is not known, such as `InvStep` before the induction hypothesis | call the lemma that gives it first (R4) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary bound value | the lemma call that gives it (R4) |

---

## Part 1 · `Inv`

Statement: `agg[b]` is block `b`'s tile sum, for `G = |agg| >= 1` blocks, and
`Sum(s) = s[0] + … + s[|s| - 1]`, so block `b`'s inclusive prefix is `Sum(agg[..b + 1])`. A
state has a flag `status[b]` per block, `Invalid`, `Aggregate(v)` or `Prefix(v)`, and a program
counter `pc[b]`, `Idle`, `Looking(j, acc)` (reading the flag of block `j`, with `acc` added up so
far) or `Done`. `Start(b)` publishes block `b`'s flag (`Prefix(agg[0])` for block 0, else
`Aggregate(agg[b])` and `Looking(b - 1, 0)`). `Look(b)` reads the CURRENT flag of block `j`,
written as a `match` in the frozen predicate: on `Invalid` the state is unchanged (a spin), on
`Aggregate(v)` it moves to `Looking(j - 1, acc + v)`, on `Prefix(v)` it publishes
`Prefix(acc + v + agg[b])` and is `Done`. `Safe`: every `Prefix(v)` at block `j` has
`v == Sum(agg[..j + 1])`. `Inv` is yours: its body is `true` in the stub. `Safe` holds on every
run but is not inductive, so `Inv` is `Safe`'s fact plus the facts that make it inductive.

**R1 · a strengthening conjunct** changes the **context** and the **goal** of the step lemma. The
lemma may assume the conjunct of the old state (context), and must prove it again of the new state
(goal). A property that holds on every run can still fail the step lemma: from a state the
invariant allows but no run reaches, one step breaks it. That state is a counterexample to
induction, and the error's related location names the conjunct that broke. The fix is a fact about
the old state that rules the bad state out, written as a new conjunct; it must itself be kept by
every step. When the bad state is in an agent's local state, the conjunct quantifies over the
agents and is guarded by the discriminator of that local state (`t[r].Lapping? ==> …`), which
also makes its destructors well-formed. Placeholders: the guide's running track `t: seq<Run>`,
each runner `Warmup`, `Lapping(lap, clicks)` or `Finished(total)`, with steps `Go`, `Lap` and
`Stop` (after `LAPS = 12` laps); the wanted property is "a finished runner's total is `LAPS`".

| Experiment | Verifier |
|---|---|
| off R1 `&& (forall r :: 0 <= r < \|t\| && t[r].Lapping? ==> t[r].clicks == t[r].lap)` | ✗ postcondition `&& (forall r :: 0 <= r < \|t\| && t[r].Finished? ==> t[r].total == LAPS)` |
| probe `assert Stop([Lapping(LAPS, 3)], [Finished(3)], 0);` | ✓ known |
| probe `assert TrackInv([Lapping(LAPS, 3)]);` | ✗ assertion `t[r].clicks == t[r].lap` |

The first probe is the counterexample to induction: from a runner `Lapping(LAPS, 3)` (nobody has
finished, so the wanted property holds) `Stop` records 3. The second shows that the strengthened
invariant excludes that state, at the new conjunct. In the exercise the same loop starts from
`Safe`: a `Look` that reads a `Prefix(v)` publishes `acc + v + agg[b]`, and nothing says what
`acc` is. That is the look-back role. Its range of `j` and its `Aggregate` case then ask for the
others (the `Inv` SKELETON lists the four roles). With a good `Inv` the milestones `InitInv` and
`InvSafe` need no body.

## Part 2 · `InvStep`

Statement: from `Inv(agg, s)` and one `Next` step, prove `Inv(agg, s')`. `Next` is an `exists`
over the block. With a good `Inv` the verifier handles `Start` and the `Invalid` read by itself,
and it splits the `match` in `Look` by itself too. What it lacks are two facts about `Sum`, one
element longer than it can see: the milestone `SumSnoc`, called at the right indices.

**R2 · `assert g[..k + 1][..k] == g[..k];`** changes the **context**. A recursive function on
sequences that peels off the last element (`Wins` in the guide, `Sum` in the exercise) unfolds
`Wins(g[..k + 1])` only once it knows "`g[..k + 1]` without its last element is `g[..k]`". The
verifier does not see that by itself: the assert makes it compare the two sequences element by
element (extensionality). After it, `Wins(g[..k + 1])` unfolds one element. Placeholders: the
football season `g: seq<int>` (goal differences), `Wins(g)` = the number of matches with
`g[i] > 0`.

| Experiment | Verifier |
|---|---|
| off R2 `assert g[..k + 1][..k] == g[..k];` | ✗ postcondition `ensures Wins(g[..k + 1]) == Wins(g[..k]) + (if g[k] > 0 then 1 else 0)` |

**R3 · `var r :| Begin(..) || Tick(..);`** changes the **context**. A step relation that is an
`exists` over an agent never names the agent. The such-that statement does: afterwards the step
holds at `r`, and `if Tick(g, d, d', r) { … }` gives a branch where `d[r]` and `d'[r]` are terms
you can use. There, a lemma call at `d[r].next` puts the one unfolding the new count needs into
the context. Without the call the verifier does not know the new count (the probe). Placeholders:
the press box `d: seq<Rep>`, each reporter `Waiting`, `Counting(next, wins)` or
`Filed(seen, total)`; `CountRight(g, d)` says every counting reporter's `wins` is
`Wins(g[..next])`.

| Experiment | Verifier |
|---|---|
| probe `assert d'[r].wins == Wins(g[..d'[r].next]);` | ✗ unknown |
| off R3 `R2_unfold(g, d[r].next);` | ✗ postcondition `ensures CountRight(g, d')` |

In the exercise the branch is `if Look(agg, s, s', b)`, and it needs two calls: the `Aggregate`
read moves `j` down by one, so the look-back role at the new `j` needs `Sum` one element longer at
the old `j`; the `Prefix` read publishes block `b`'s inclusive prefix, so the Prefix role at `b`
needs `Sum` one element longer at `b`. Both calls may stand in the branch unconditionally: no
`match` statement is needed. A single `forall k | 0 <= k < |agg| { SumSnoc(agg, k); }` instead of
the named block fails (measured: the look-back role is not proved).

### Worked combination

**W1 · R1 + R2 + R3:** the press box with `File`, which sends a story at any time with the count
so far. What we want, "a filed story's count is right", is not inductive alone (`File` from a
reporter with a wrong count), so `DeskInv` adds the reporters' local fact `CountRight` (R1). The
step lemma names the reporter (R3), and only `Tick` needs a fact: one unfolding at the match the
reporter looks at (R2). `File` copies a count the local fact already describes (the probe).

| Experiment | Verifier |
|---|---|
| off W1 `&& CountRight(g, d)` | ✗ postcondition `&& (forall r :: 0 <= r < \|d\| && d[r].Filed? ==>` |
| off W1 `R2_unfold(g, d[r].next);` | ✗ postcondition `&& CountRight(g, d)` |
| probe `assert File(g, d, d', r) ==> d'[r].total == Wins(g[..d'[r].seen]);` | ✓ known |

The exercise has the same shape with one difference: a reporter counts from match 0, so its count
is a prefix, `Wins(g[..next])`. A looking block has added up the blocks strictly between `j` and
`b`, a window that is not a prefix. `Sum` gives only prefixes, so write the window as the
difference of two of them; which two, and the range that keeps them valid, are yours.

## Part 3 · `BehaviorSafe`

Statement: for every behavior `tr` (`IsBehavior(agg, tr)`: `Init` at `tr[0]`, `Next` between
neighbours), every state is safe. The milestone `InvAt` proves `Inv` at every index by induction,
and `BehaviorSafe` turns it into `Safe` with `InvSafe`.

**R4 · a recursive lemma call on an index** changes the **context**: `R4_at(h, k - 1)` is the
induction hypothesis, the fact at `k - 1`, from which one more step gives the fact at `k`. Dafny's
automatic induction does not find it here. `R4_all` has the shape of `BehaviorSafe`: a forall
statement with an `ensures`, calling `R4_at` at every `k`. Placeholders: the staircase
`h: seq<int>`, step 0 at height `h[0] == 0` and each step at least 1 higher than the one below.

| Experiment | Verifier |
|---|---|
| probe `assert h[k - 1] + 1 <= h[k];` | ✓ known |
| off R4 `R4_at(h, k - 1);` | ✗ postcondition `ensures h[k] >= k` |
| off R4 `R4_at(h, k);` | ✗ forall postcondition `forall k \| 0 <= k < \|h\| ensures h[k] >= k {` |

The probe is the step from `k - 1` to `k`: known from the `requires`. What is missing without the
call is the fact at `k - 1` itself. In `InvAt` the step is `InvStep` at `(tr[k - 1], tr[k])`, and
the fact at `k - 1` is `InvAt(agg, tr, k - 1)`.

## Traps

- **`acc` is a window, not a prefix.** A looking block at `Looking(j, acc)` has added the tile sums
  of blocks `j + 1 .. b - 1`. `Sum` peels off the last element and only describes prefixes
  `agg[..e]`, so state `acc` as a difference of two prefixes. A "sum from `j + 1` to `b`"
  function of your own would need a lemma linking it to `Sum`, which `Safe` is stated in.
- **The range of `j` must keep the slices valid.** The look-back role slices `agg` at indices
  built from `j` and `b`, so it needs a lower and an upper bound on `j` before the slices, in the
  same conjunct. Without them `Inv` is not well-formed: "upper bound below lower bound or above
  length of sequence".
- **Ask how low `j` can go.** An `Aggregate` read moves `j` down by one, and `InvStep` checks
  that step from every state your `Inv` allows, including a block reading block 0. Either your
  range allows the `j` that read produces, or another conjunct rules the read out. A lower bound
  that does neither fails `InvStep` at the look-back role.
- **An `Aggregate` flag must carry its own tile sum.** The `Aggregate` read adds `v` to `acc`.
  Without the role "an Aggregate flag carries `agg[j]`", `InvStep` fails at the look-back role.
- **Name the block before calling `SumSnoc`.** `Next` is an `exists`, and the verifier never
  names its witness. Name it with `:|` (R3); then a call at its fields has something to talk
  about.
- **No `match` statement is needed.** The frozen `Look` has a `match` expression, and the verifier
  splits it by itself once `Inv` and the `Sum` facts are known.
- **Safety only.** A block spinning on an `Invalid` flag is a step that changes nothing. Nothing
  here claims that a block ever finishes; CUB's progress argument is not modeled.
- **`InitInv` and `InvSafe` need no body, and their calls are not needed.** With a good `Inv`,
  `Init` and `Inv` unfold by themselves. A failing `InitInv` means a conjunct is false at Init.
- **Five errors at a time.** Dafny reports at most five errors per lemma. After fixing them, the
  next ones appear.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. In `InvStep` the missing fact is usually a conjunct of `Inv` or one `Sum`
  unfolding.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a property that holds on every run but fails `InvStep` | find the step and the old state that break it; add a conjunct that rules the state out | R1 |
| read which conjunct broke | the related location of the `InvStep` error | R1 |
| a fact about every agent in one local state | `forall r :: 0 <= r < \|t\| && t[r].Lapping? ==> …`, with the lengths first | R1 |
| a count over a window that is not a prefix | the difference of two prefix counts, `Wins(g[..hi]) - Wins(g[..lo])`, with the range that makes both slices valid before it, in the same conjunct | R1, W1 |
| unfold a last-element recursive function one step | `assert s[..j + 1][..j] == s[..j];` in a lemma (`SumSnoc`) | R2 |
| name the agent of an `exists` step | `var r :\| Begin(g, d, d', r) \|\| Tick(g, d, d', r);` | R3 |
| work in one kind of step | `if Tick(g, d, d', r) { … }`, nothing for the others | R3, W1 |
| an unfolding fact at a field of the named agent | `R2_unfold(g, d[r].next);` inside the branch | R3 |
| `Inv` at every state of a behavior | `InvAt(agg, tr, k)`: `if k == 0 { InitInv(…); } else { InvAt(agg, tr, k - 1); InvStep(…); }` | R4 |
| `Safe` at every state | `forall k \| 0 <= k < \|tr\| ensures Safe(agg, tr[k]) { InvAt(…); InvSafe(…); }` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
