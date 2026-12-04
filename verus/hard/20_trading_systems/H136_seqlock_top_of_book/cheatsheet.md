# H136 · Seqlock top of book: no torn quote: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R2 is
`tr_inv` with its step lemma `r2_step`, R3 is the marked line of `cp_inv` with `r3_copy`, R5 is
`r5_take`, `r5_full` and the Restart arm of `r6_step`), and **W1** is `ca_inv` with `w1_step`. Toggle its step, save, and
watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` and `proof fn` with `requires`/`ensures`, structs and enums,
`match`, `Seq` with `push`, `update`, `subrange`, `last`, recursive proof fns with `decreases`.
From H078 (TLB shootdown) or H146, if you did one: a state machine as a struct, a `Step` enum and
a step relation written with struct update syntax, a learner-found inductive invariant, and
induction over a run (R1, R2, R7 and R8 recap these). **New here:** a ghost history (`hist`) that
the safety property indexes, and a counter tied to it (`seq` counts the entries of `hist`, plus
the writer's phase), not just its parity; a conjunct quantified over word indices for a copy in
progress; `=~=` for a Seq equality that sits inside a spec fn: a finished copy, and a prefix
`subrange(0, k)` that grows by a push, starts empty, or reaches full length (R4, R5).

**The model** (all frozen in the spec). A *seqlock* protects data that one writer changes and
readers copy, without making the writer wait: the writer bumps a counter before and after it
writes, and a reader keeps its copy only if the counter was even and unchanged across the copy.

| Name | Meaning |
|---|---|
| `words: Seq<int>` | the top of book, 4 words: bid price, bid quantity, ask price, ask quantity. The best bid is the highest price someone will buy at, the best ask the lowest price someone will sell at; prices are in ticks (the minimum price increment), quantities in lots (the unit of order size). The model allows any ints: the theorem does not depend on the values |
| `seq: nat` | the seqlock counter; it starts at 0 |
| `writing`, `wi`, `pend` | the writer is between WBegin and WEnd; the index of the next word it writes; the quote it is writing |
| `reading`, `ri`, `s1`, `got` | the reader is between RBegin and RDone; the index of the next word it reads; the `seq` it saved at RBegin; the words read so far |
| `hist: Seq<Seq<int>>` | ghost history: `hist[n]` is the n-th published quote, `hist[0]` the initial words |
| `WBegin { q }` | writer idle, `q` has 4 words: `seq + 1` (odd), `pend = q`, `wi = 0` |
| `WWord` | `wi < 4`: `words[wi] = pend[wi]`, `wi + 1` |
| `WEnd` | `wi == 4`: `seq + 1` (even again), writer idle, `hist.push(pend)` |
| `RBegin` | reader idle: `s1 = seq`, `ri = 0`, `got` empty |
| `RWord` | `ri < 4`: `got.push(words[ri])`, `ri + 1` |
| `RRetry` | `ri == 4` and (`seq != s1` or `s1` odd): start over, `s1 = seq`, `ri = 0`, `got` empty |
| `RDone` | `ri == 4`, `seq == s1`, `s1` even: the reader accepts `got` and is idle |
| `safe(s)` | if the reader holds 4 words with `seq == s1` and `s1` even, then `got == hist[s1 / 2]` |

The theorem `no_torn_quote`: in every run (an `init` state, then `next` steps), every state is
`safe`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H136` checks that.
To try a step of the exercise on its own, copy the file and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on step_inv's `inv(t)`, a conjunct ✘ | some step, from some state satisfying `inv`, reaches a state that breaks that conjunct | find the step with `match st { … }` (R6); add the conjunct that rules out the bad pre-state (R2), or an `=~=` assert in that arm (R4, R5) |
| postcondition not satisfied, every conjunct ✔, and a NOTE that the proof may be "flaky" | a real failure: the tree re-checks each conjunct on its own and finds what the first attempt missed, often a Seq equality. The same missing fact can also show as a plain ✘ on that conjunct: which form you get depends on how `inv` is written | the `=~=` assert for that equality (R5) |
| assertion failed on an `assert(a =~= b)` | an entry of `a` and `b` is not known to agree (or the lengths) | a conjunct that says what those entries are (R3) |
| postcondition not satisfied on inv_safe's `safe(s)` | `inv` does not pin `got` down when the read is clean | strengthen `inv` (count, idle writer, clean read), then the full-prefix `=~=` (R5) |
| precondition not satisfied at a lemma call, ✘ `inv(tmp%)` or ✘ on inv's conjuncts | the caller does not know the lemma's `requires` (in an induction: the recursive call that gives it is missing) | the call that supplies the fact, before this one (R7) |
| assertion failed on an `assert forall … implies … by` | the block does not prove the property for an arbitrary `i` | call the per-state lemmas at `i` inside the block (R8) |
| struct literals are not allowed here; try surrounding the struct literal with parentheses | a struct literal `T { .. }` directly in a `requires`/`ensures` clause | write `t == (T { .. })` |
| error[E0283]: type annotations needed, at `if c { 1 } else { 0 }` | a bare integer literal in an `if` arm of a spec expression has no type | write `1int` and `0int` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts: they name the conjunct that broke |

In the trees Verus writes a parameter `t` as `old(t)` (the parameter as passed), `s[k]` as
`s.index(k)`, a value it already computed (the argument of a call) as `tmp%`, and `1int` as `1`.

---

## Part 1 · `inv` (with the milestones `init_inv` and `inv_safe`)

Statement: write `inv(s)` so that `init(s) ==> inv(s)`, `inv(s) && next(s, t, st) ==> inv(t)` and
`inv(s) ==> safe(s)` all verify. With the right `inv`, `init_inv` verifies with an empty body;
`step_inv` and `inv_safe` need a few `=~=` asserts (Part 2).

### Reading a step

**R1 · struct update `Tr { b: e, busy: false, ..s }`** changes the **context**: a fact
`t == Tr { b: e, busy: false, ..s }` says `t.b == e` and `t.busy == false` for the fields
written, and `t.f == s.f` for every other field. That is how each arm of `next` reads: whatever it
does not name is unchanged (WWord leaves `seq`, the reader and `hist` alone). Placeholders: `Tr`,
a two-step transfer (`a`, `b`, `held`, `busy`).

| Experiment | Verifier |
|---|---|
| probe `assert(t.a == s.a && t.held == s.held);` | ✓ known |
| probe `assert(!t.busy);` | ✓ known |
| probe `assert(t.b == s.b);` | ✗ unknown |

### Strengthening until it is inductive

**R2 · an inductive invariant** changes the **goal list**: safety is proved through three lemmas,
init ⟹ inv, inv ∧ next ⟹ inv (the step lemma), inv ⟹ safe. The step lemma's goal `inv(t)` is
one goal per conjunct. A safety property is often not inductive by itself: `a + b <= 100` allows
a busy state with `held` large, and Credit then breaks it. No run reaches that state, so a
conjunct rules it out, here the conserved total, with an `if` on the phase. Each missing
conjunct shows up as a failure of the step lemma. Placeholders: `Tr`, moves `Mv::Debit { x }`,
`Mv::Credit`.

| Experiment | Verifier |
|---|---|
| off R2 `&&& s.a + s.b + if s.busy { s.held } else { 0 } == 100` | ✗ postcondition `tr_inv(t)` |

The exercise needs the same move twice: `seq` relates to how many quotes were published, with
an `if` on the writer's phase, and the reader's facts depend on whether its read is still clean.

### An invariant over word indices

**R3 · `forall|k: int| 0 <= k < s.i ==> s.snap[k] == s.disk[k]`** in an invariant changes the
**context** wherever the invariant is known: every block before `i` is already copied. The
verifier keeps it across `snap.update(i, disk[i])` and `i + 1` by itself, because `update`
changes entry `i` only. Without it, nothing is known about `snap`'s entries. Placeholders: `Cp`,
a backup job copying the 3 blocks of `disk` into `snap`.

| Experiment | Verifier |
|---|---|
| off R3 `&&& forall\|k: int\| 0 <= k < s.i ==> s.snap[k] == s.disk[k]` | ✗ postcondition `t.i == 3 ==> t.snap[1] == t.disk[1]` · ✗ assertion `assert(s.snap =~= s.disk);` · ✘ `old(t).snap.index(1) == old(t).disk.index(1)` |
| probe `assert(t.snap[s.i as int] == s.disk[s.i as int]);` | ✓ known |

The assertion is R4's: with no fact about the entries, the finished copy cannot be compared.

### Worked combination

**W1 · R1 + R2 on a cache with a version number:** `Set { v }` bumps `ver` and writes `val`
in one step; `Load` copies `val` into `c` and `ver` into `cv`. The safety clause "while `cv` still
equals `ver`, `c` is `val`" is not kept by `Set` alone: a state with `cv == ver + 1` would make
the old copy look current after the bump. No run reaches it, because a saved stamp never runs
ahead of the counter, and that conjunct makes `w1_step` verify with an empty body.

| Experiment | Verifier |
|---|---|
| off W1 `&&& s.loaded ==> s.cv <= s.ver` | ✗ postcondition `ca_inv(t)` |

The exercise is W1 with a copy that takes four steps instead of one, and a counter bumped twice per
write: the clean-read clause says `got` is a prefix of `words` (R5), and it needs the writer
idle, which only `seq`'s parity tells you. The bump that plays W1's `Set` is the second one,
WEnd's: it is the step the stamp conjunct protects.

## Part 2 · `step_inv` (and the asserts in `inv_safe`)

Statement: from `inv(s)` and one step `next(s, t, st)`, prove `inv(t)`. Most arms verify with no
proof; the ones that do not are Seq equalities inside `inv(t)`.

### Seq equalities inside an invariant

**R4 · `assert(s.snap =~= s.disk);`** changes the **context**: it compares the two sequences
element by element (lengths and every entry), and afterwards `s.snap == s.disk` is known. An `==`
written directly in an `assert` or `ensures` is compared that way by itself; one inside a spec fn
call (`backed_up(t)`, `inv(t)`) or behind a `push(..).last()` is not. Placeholders: `Cp` with
`saved`, the list of finished copies; `backed_up(t)` says the last one is `disk`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(s.snap =~= s.disk);` | ✗ postcondition `backed_up(t)` |

In the exercise this is WEnd: `hist.push(pend).last()` must be the new `words`.

**R5 · `assert(t.out =~= t.src.subrange(0, t.k as int));`** changes the **context**: "a prefix
with one more element pushed is the longer prefix". The same step gives the two edge cases: a
prefix of full length is the whole sequence (`r5_full`), and `Seq::empty()` is the prefix of
length 0 (the Restart arm of `r6_step`, below). Placeholders: `Sc`, with `sc_inv(s)`: `out == src.subrange(0, k)`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(t.out =~= t.src.subrange(0, t.k as int));` | ✗ postcondition `sc_inv(t)` · ✘ `old(t).out == old(t).src.subrange(0, old(t).k)` |
| off R5 `assert(s.src.subrange(0, s.k as int) =~= s.src);` | ✗ postcondition `sc_full(s)` |
| off R5 `assert(t.out =~= t.src.subrange(0, 0));` | ✗ postcondition `sc_inv(t)` · ✘ `old(t).out == old(t).src.subrange(0, old(t).k)` |

In the exercise: RWord (the longer prefix, when the read is clean), RBegin and RRetry (length 0),
and `inv_safe` (length 4 is all of `words`).

### One step at a time

**R6 · `match m { … }` in a proof fn** changes the **context** in each arm: the arm knows its
variant, so it knows that step's arm of the step relation (its guard and its new state), and
nowhere else. A line that holds for one step only goes in that arm, here the call
`r5_take(s, t)`, whose `requires` is exactly Take's guard and new state; `_ => {}` covers the
steps that need nothing. The `match` itself has no line to toggle: the probes show what is known
before it and inside each arm. Placeholders: `Sc`, a scanner with steps `ScStep::Take` (append
`src[k]` to `out`) and `ScStep::Restart` (empty `out`).

| Experiment | Verifier |
|---|---|
| probe `assert(t.k == s.k + 1);` | ✗ unknown |
| probe `r5_take(s, t);` | ✗ precondition `s.k < s.src.len(),` · ✘ `s.k < s.src.len()` |
| probe `assert(t.k == s.k + 1 && t.src == s.src);` | ✓ known |
| probe `assert(t.k == 0 && t.out.len() == 0);` | ✓ known |

The first two probes sit before the `match`: there the step could be either, so Take's facts are
unknown and the call's `requires` fails. The third sits in the Take arm, the fourth in the Restart
arm, where each step's new state is known.

## Part 3 · `no_torn_quote` (with the milestone `lemma_inv_prefix`)

Statement: from `run(tr, steps)`, every `tr[i]` is `safe`. The three obligations give `inv` at
one state from the one before; the induction carries it along the run.

### Induction over a run

**R7 · a recursive proof fn with `decreases k`** is induction over the positions of a run. The
recursive call at `k - 1` gives the invariant at the state before, and the step lemma carries it
to `xs[k]`. At `k == 0` the state is initial, and Verus unfolds `tr_init` and `tr_inv` by itself.
Placeholders: `tr_run(xs, ms)`, a run of `Tr` with moves `ms`.

| Experiment | Verifier |
|---|---|
| off R7 `r7_prefix(xs, ms, k - 1);` | ✗ precondition `tr_inv(s)` · ✘ `tr_inv(tmp%)` |
| off R7 `r2_step(xs[k - 1], xs[k], ms[k - 1]);` | ✗ postcondition `tr_inv(xs[k])` |

### Every state of the run

**R8 · `assert forall|i: int| R(i) implies Q(i) by { … }`** changes the **context**: inside the
block `i` is an arbitrary index with `R(i)` known; once `Q(i)` is proved there,
`forall i. R(i) ==> Q(i)` is known, which is the theorem's `ensures`. Placeholders: the run of
`Tr`, with `Q(i)` the safety `xs[i].a + xs[i].b <= 100`.

| Experiment | Verifier |
|---|---|
| off R8 `r7_prefix(xs, ms, i);` | ✗ assertion `assert forall\|i: int\| 0 <= i < xs.len() implies` |

In the exercise the block calls `lemma_inv_prefix` and then `inv_safe`: `safe` needs the
full-prefix step that lives in `inv_safe`, so `inv` alone does not unfold to it.

## Traps

- **The parity check is what stops a torn quote.** A reader that starts while the writer is busy
  saves an odd `s1`, and `seq` still equals it until WEnd, while `words` is a mix of the old and
  the new quote. `safe` and RDone both require `s1` even; `inv` must say why that means the
  writer is idle (count).
- **Parity is not a count.** `seq % 2 == if s.writing { 1int } else { 0int }` passes step_inv
  but not inv_safe (✘ `s1 / 2 < hist.len()`): `safe` indexes `hist` with `s1 / 2`, so `seq`
  must be tied to `hist.len()`.
- **The clean-read assert in RWord goes under an `if`** on t's clean-read condition. Unguarded
  it is "assertion failed": on a read that is no longer clean, `got` need not be a prefix.
- **The ✘ in step_inv's tree names the conjunct that broke, not the one that is missing** (R2).
  Ask which pre-state, allowed by your `inv`, let that step break it. WEnd breaking the clean
  read means your `inv` allows a reader with `s1 == seq + 1` while the writer is busy: WEnd's
  bump makes `seq == s1`, even, and `got` is whatever was read.
- **A Seq equality inside `inv(t)` is not compared element by element by itself** (R4, R5). A tree
  with every conjunct ✔ plus a "flaky" NOTE is still a failure: add the `=~=` assert in that arm.
  With a slightly different `inv` the same missing assert shows as an ordinary ✘ instead.
- **Write `1int`, not `1`, in `if s.writing { 1int } else { 0int }`**: a bare literal there is
  "type annotations needed".
- **`Seq` indices are `int`.** `s.hist[(s.s1 / 2) as int]`, `s.words.subrange(0, s.ri as int)`:
  `s1` and `ri` are `nat`.
- **A struct literal in `requires` needs parentheses**: `t == (St { .. })`. Inside a spec fn
  body, as in `next`, it does not.
- **`safe` is about the check, not about a field the reader sets.** Its condition is RDone's
  guard, word for word, so the theorem says the seqlock's validation (same `seq`, even) is
  enough: whatever RDone accepts is a published quote.
- **`init_inv` looks like nothing to do.** With the right `inv` it verifies with an empty body; a
  failure there means a conjunct that the initial state does not satisfy (`init` gives
  `hist == seq![words]`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read a step written with `..s` | every field it does not name is unchanged: `t.f == s.f` | R1 |
| rule out an unreachable bad state | add a conjunct to `inv`, guided by the ✘ in step_inv | R2 |
| a number that depends on a phase | `s.x == … + if s.busy { 1int } else { 0int }` | R2 |
| every entry before `i` already copied | `forall\|k: int\| 0 <= k < s.i ==> s.dst[k] == s.src[k]` | R3 |
| a finished copy equals its source | `assert(s.dst =~= s.src);` | R4 |
| a pushed prefix is the longer prefix | `assert(t.out =~= t.src.subrange(0, t.k as int));` | R5 |
| the full prefix, or the empty one | `assert(s.src.subrange(0, n) =~= s.src);`, `assert(t.out =~= t.src.subrange(0, 0));` | R5 |
| the facts of one step | `match st { Step::WEnd => { … }, _ => {} }` | R6 |
| a saved stamp never runs ahead | `s.loaded ==> s.cv <= s.ver` | W1 |
| induction over a run | `if k > 0 { lemma(tr, steps, k - 1); step_lemma(tr[k - 1], tr[k], steps[k - 1]); }` with `decreases k` | R7 |
| a property of every state of a run | `assert forall\|i: int\| 0 <= i < tr.len() implies P(tr[i]) by { lemma(tr, steps, i); }` | R8 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
