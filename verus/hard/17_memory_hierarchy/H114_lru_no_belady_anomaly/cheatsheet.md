# H114 · LRU has no Belady anomaly: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, a lemma call; `Seq`, `seq![..]` literals, `s.drop_first()`; E132 (a state threaded
through a recursion over a trace). **New here:** induction lemmas over front-peeling recursions,
unfolding a recursive fn on `seq![a] + r`, calling a lemma at a second point, recursion on a
`nat` argument with `(n - 1) as nat`, generalizing the start state of a run, a recursive call's
`requires` as a goal, comparing two counts.

**Terms.** *LRU* (least recently used): on a miss with all frames full, evict the page whose last
use is oldest. *Belady's anomaly*: more frames giving more misses on the same trace; FIFO has it
(E132). *Mattson's inclusion property*: after any trace, the pages LRU holds with c frames are
among those it holds with c + 1 frames; here, more strongly, the c-frame state is the first c
entries of the (c + 1)-frame state. A policy with this property is a *stack algorithm*, and a
stack algorithm never shows Belady's anomaly: every hit with c frames is a hit with c + 1.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H114` checks that.
The exercise's SKELETON checkpoints can be tried on a copy of your file:
`tools/check-file <copy>.rs`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the recursive call (R1, R4), a lemma call (R3, R7), or a `drop_first` assert (R2) |
| precondition not satisfied (at a lemma call, often the recursive one) | that call's `requires`, at the arguments you passed, is not known there | a lemma call before it that supplies it (R6) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `reached fuel limit for recursion` in the tree | the verifier unfolded a recursive spec fn one level and stopped | an induction (R1) or an unfolding fact (R2), not more fuel |
| `s =~= t` followed by `datatype is opaque here` | a failed `==` between two Seqs, compared element by element | the equal parts' unfolding facts (R2) or the lemma that equates them |
| `empty().push(a).add(r)` in the tree | how the tree prints `seq![a] + r` | |

In the trees Verus writes `old(s)` for the parameter `s`, `clip(nat, e)` for `e as nat`, and
`tmp%…` for a value it computed for a call argument (in R6, the next log
`log_step(s, t[0], k)` passed to the recursive call).

---

## Part 1 · `lru_inclusion`

Statement: for every trace `t` and every `c`, starting from the empty state, the `c`-frame LRU
state after `t` is the first `c` pages of the `(c + 1)`-frame state:
`lru_run(t, c, seq![]) == trunc(lru_run(t, c + 1, seq![]), c)`. The proof is the five
milestones; this part's entries are the constructs they use, in SKELETON order.

### Induction on a Seq

**R1 · an induction lemma on a front-peeling recursion** changes the **context**. With
`decreases s.len()`, the call `r1_fits_up(s.drop_first(), k)` is allowed, since the Seq is
shorter, and adds its `ensures` for the tail: `fits(s.drop_first(), k + 1)`. The verifier unfolds
`fits(s, …)` one level by itself, so the tail fact is all it lacks; without the call it knows
nothing about the tail at `k + 1`. A fact about every `Seq` needs the induction. Placeholders:
`fits(s, k)` (every ticket below `k`), the goal `fits(s, k + 1)`.

| Experiment | Verifier |
|---|---|
| probe `assert(fits(s.drop_first(), k + 1));` | ✗ unknown |
| off R1 `r1_fits_up(s.drop_first(), k);` | ✗ postcondition `fits(s, k + 1)` · ✘ `fits(old(s).drop_first(), clip(nat, old(k) + 1))` |

The probe sits before the call: that is the tail fact the call supplies. In the exercise
`lemma_erase`, `lemma_trunc` and `lemma_erase_trunc` are inductions of this shape, on
`r = s.drop_first()`.

### Unfolding a fn on `seq![a] + r`

**R2 · `assert((seq![a] + r).drop_first() =~= r);`** changes the **context**. A front-peeling fn
applied to `seq![a] + r` unfolds into `(seq![a] + r)[0]`, which the verifier knows is `a`, and
`f((seq![a] + r).drop_first())`, which it does **not** see is `f(r)`: the two Seqs are equal only
element by element. `=~=` asks for that comparison; afterwards the unfolding reaches `r`.
Placeholders: `a < k`, `fits(r, k)`, the goal `fits(seq![a] + r, k)`.

| Experiment | Verifier |
|---|---|
| probe `assert((seq![a] + r)[0] == a);` | ✓ known |
| off R2 `assert((seq![a] + r).drop_first() =~= r);` | ✗ postcondition `fits(seq![a] + r, k)` · ✘ `fits(empty().push(old(a)).add(old(r)).drop_first(), old(k))` |

In the exercise `erase(s, x)` (when `s[0] != x`), `trunc(s, c)` and `lru_step` all build
`seq![a] + r`, so milestones 1-4 have asserts of this form: one per `seq![a] + r` that `mem`,
`distinct`, `erase` or `trunc` must look into. The run lemma (milestone 5) has none: its
stepped states are reached through `lemma_step_inclusion`, which does that unfolding.

### A lemma at a second point

**R3 · a lemma call at the element you need** changes the **context**. The goal is
`nodup(below(s, k))`. When `s[0] < k`, `below(s, k)` is `s[0]` followed by `below(r, k)` (with
`r = s.drop_first()`), so the goal asks whether `s[0]` is still in `below(r, k)`: it must not
be. The call `seen_below(r, k, s[0])`, with its extra argument set to `s[0]`, gives
`seen(below(r, k), s[0]) ==> seen(r, s[0])`; the `requires` `nodup(s)` says the right side is
false, so the left side is too (the implication read backwards). A recursive lemma can call itself the same way, at
`y = s[0]` instead of its own `y`. Placeholders: `nodup(s)` (no ticket twice), `below(s, k)` (the
tickets below `k`).

| Experiment | Verifier |
|---|---|
| off R3 `seen_below(r, k, s[0]);` | ✗ postcondition `nodup(below(s, k))` · ✘ `!(seen(below(old(s), old(k)).drop_first(), below(old(s), old(k)).index(0)))` |

In the exercise: `lemma_erase(r, x, s[0])` and `lemma_trunc(r, …, s[0])` for the distinct facts,
`lemma_trunc(r, …, x)` and `lemma_erase(·, x, x)` in `lemma_erase_trunc`, and the calls at `x` in
`lemma_step_inclusion`.

### Recursion on a `nat` argument too

**R4 · `(n - 1) as nat` in the recursive call** changes the **context** as R1 does, with a `nat`
argument stepped down as well. `n - 1` is an `int` in spec code; under the guard `n > 0` the cast
keeps its value. The call's arguments follow the fn's own recursion (`skip(s, n)` is defined from
`skip(s.drop_first(), n - 1)`), or the facts do not meet. Placeholders: `skip(s, n)` (`s`
without its first `n` tickets).

| Experiment | Verifier |
|---|---|
| probe `assert(skip(s, n) == skip(s.drop_first(), (n - 1) as nat));` | ✓ known |
| off R4 `r4_fits_skip(s.drop_first(), (n - 1) as nat, k);` | ✗ postcondition `fits(skip(s, n), k)` · ✘ `fits(skip(old(s), old(n)).drop_first(), old(k))` |

The probe: one unfolding is free; the recursion is what is missing. In the exercise `trunc(s, c)`
recurses on `s` and `c` together, so `lemma_trunc` calls itself at `(c - 1) as nat` (and
`(d - 1) as nat`), and `lemma_erase_trunc` at `(c - 1) as nat`.

### Generalizing the start state

**R5 · a lemma for every start state** changes the **goal**. `tally(t, 0)` unfolds to
`tally(t.drop_first(), t[0])`: the tail starts from `t[0]`, not `0`, so an induction on the
statement about `0` has no usable hypothesis. State the lemma for any start `a` (and a shift
`d`), let the recursive call pass the next start `a + t[0]`, and get the special case with one
call. Placeholders: `tally(t, a)` (a running total from `a`).

| Experiment | Verifier |
|---|---|
| off R5 `r5_tally_shift(t.drop_first(), a + t[0], d);` | ✗ postcondition `tally(t, a) + d == tally(t, a + d)` |
| off R5 `r5_tally_shift(t, 0, 5);` | ✗ postcondition `tally(t, 0) + 5 == tally(t, 5)` |

In the exercise the start states are two LRU states, `small` and `big`, related by
`small == trunc(big, c)` with `big` distinct: `lemma_run_inclusion`. Both main proof fns are one
call to it at `seq![]`, `seq![]`.

### The recursive call's `requires`

**R6 · `requires` on the recursive call** changes the **goal list**: the call is a goal, its
`requires` at the **next** state ("precondition not satisfied" when not known). Here the next
state is `log_step(s, t[0], k)`; that it fits needs R2's lemma, called first. Placeholders:
`log_step(s, x, k)` (put `x` in front when `x < k`), `log_run(t, k, s)` (replay `t` onto `s`).

| Experiment | Verifier |
|---|---|
| probe `assert(fits(log_step(s, t[0], k), k));` | ✗ unknown |
| off R6 `r2_unfold(t[0], s, k);` | ✗ precondition `fits(s, k)` · ✘ `fits(tmp%.drop_first(), k)` |

In the exercise `lemma_run_inclusion`'s recursive call needs `distinct` of the stepped big state
and `stepped small == trunc(stepped big, c)`: both are `lemma_step_inclusion(big, t[0], c)`.

### Comparing two counts

**R7 · a hit implication for a count** changes the **goal** to arithmetic on `if` terms. From
`m <= n` the verifier proves `(if A {1} else {0}) + m <= (if B {1} else {0}) + n` by itself once
`A ==> B` is known; nothing else is missing. A lemma call supplies `A ==> B`: a hit on the left
is a hit on the right. Placeholders: `seen(s, x)` (ticket `x` in `s`), the counts `m <= n`.

| Experiment | Verifier |
|---|---|
| probe `assert(seen(below(s, k), x) ==> seen(s, x));` | ✗ unknown |
| off R7 `seen_below(s, k, x);` | ✗ postcondition `(if seen(below(s, k), x) { 1nat } else { 0nat }) + m <= (if seen(s, x) { 1nat } else { 0nat }) + n` |

In the exercise `A` is `mem(trunc(big, c), t[0])` and `B` is `mem(big, t[0])`:
`lemma_trunc(big, c, c, t[0])`'s first fact.

### Worked combination

**W1 · R2 + R5 + R6 + R7:** two logs replay the same trace, one recording tickets below `k` and
one below `k + 1`. If the small log is the big log's tickets below `k`, that stays true after
every ticket, and the small log never has more hits. The lemma is stated for any two related
start states (R5); the recursive call at the stepped states has the relation as its `requires`
(R6), which needs `below(seq![x] + big, k)` unfolded (R2); `seen_below` gives the hit (R7).

| Experiment | Verifier |
|---|---|
| off W1 `assert((seq![x] + big).drop_first() =~= big);` | ✗ precondition `small == below(big, k)` |
| off W1 `seen_below(big, k, x);` | ✗ postcondition `log_hits(t, k, small) <= log_hits(t, k + 1, big)` |
| off W1 `w1_log_filter(t.drop_first(), k, log_step(small, x, k), log_step(big, x, k + 1));` | ✗ postcondition `log_run(t, k, small) == below(log_run(t, k + 1, big), k)` · ✗ postcondition `log_hits(t, k, small) <= log_hits(t, k + 1, big)` |
| off W1 `w1_log_filter(t, k, seq![], seq![]);` | ✗ postcondition `log_hits(t, k, seq![]) <= log_hits(t, k + 1, seq![])` |

`lemma_run_inclusion` has exactly this shape, with `trunc` for `below` and LRU steps for log
steps; the difference is that the relation's preservation there is a milestone of its own
(`lemma_step_inclusion`), and it needs the big state distinct.

## Part 2 · `lru_no_belady_anomaly`

Statement: for every trace `t` and every `c`, from the empty state, `c + 1` frames hit at least as
often as `c`: `lru_hits(t, c, seq![]) <= lru_hits(t, c + 1, seq![])`. No new entry: the second
clause of `lemma_run_inclusion` at `seq![]`, `seq![]` (R5), whose count step is R7.

## Traps

- **The empty start state is not inductive** (R5). An induction on `t` straight from `seq![]`
  needs the claim for `lru_step(seq![], t[0], c)`, which is not empty. Generalize first.
- **`seq![a] + r` does not unfold by itself** (R2). Every `mem`, `distinct`, `erase` or `trunc`
  of such a Seq needs `assert((seq![a] + r).drop_first() =~= r);`, even when `r`'s own facts are
  known.
- **distinct is needed.** With a page twice, `erase(trunc(s, c), x)` loses both copies inside the
  first `c` entries but `trunc(erase(s, x), c - 1)` refills from further back: `s = x x a`, `c = 2`
  gives `[]` against `[a]`. LRU states are distinct, so carry `distinct(big)` in the run lemma.
- **The distinct fact needs the membership fact at another point** (R3): `distinct(seq![a] + r)`
  asks `!mem(r, a)`, so call the lemma at `y = a` too.
- **`c - 1` is an `int`.** Write `(c - 1) as nat` for a `nat` argument, under `c > 0` or
  `c >= 1` (R4). When `c == 0`, `trunc(·, 0)` is `seq![]` and most cases close by themselves.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about every Seq, for a front-peeling fn | `decreases s.len()` and `if s.len() > 0 { lemma(s.drop_first(), …); }` | R1 |
| unfold `f(seq![a] + r)` to `f(r)` | `assert((seq![a] + r).drop_first() =~= r);` | R2 |
| a fact about `s[0]` inside the tail | call the lemma at `(r, …, s[0])` | R3 |
| recurse on a `nat` too | `lemma(s.drop_first(), (n - 1) as nat)` under `n > 0` | R4 |
| a claim about a run from the empty state | a lemma for any related start states, called at `seq![]` | R5 |
| "precondition not satisfied" at the recursive call | call the step lemma that gives it first | R6 |
| `(if A {1} else {0}) + m <= (if B {1} else {0}) + n` | a lemma call that gives `A ==> B` | R7 |
| the run lemma's shape | W1: drop_first assert, hit lemma, recursive call at the stepped states | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
