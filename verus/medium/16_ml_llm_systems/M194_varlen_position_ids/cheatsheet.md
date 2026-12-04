# M194 · Packed varlen position ids: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and entry
**W1** is `w1_minutes_left`. Toggle its step, save, and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `while` loops with
invariants and `decreases`, `u32`/`usize`, `Vec`, its view `v@` and `push`, `spec fn`, `if`/`else`,
and loop isolation (inside a loop the function's `requires` are not known). **New here:** a
`forall` whose trigger is a spec fn term, unsigned subtraction in a loop, nested loops, an index
bound carried inside an invariant's `forall`, an induction lemma (a recursive `proof fn`), and
`choose` to name the witness of an `exists`.

**Domain words.** FlashAttention's *varlen* kernels, and vLLM's prefill batches, run attention on
several *sequences* (prompts) at once without padding: the tokens of sequence 0, then those of
sequence 1, and so on, all in one batch of `T` tokens. A vector `cu` of `S + 1` offsets
(`cu_seqlens`, cumulative sequence lengths) marks where each sequence starts: sequence `k` is the
tokens `i` with `cu[k] <= i < cu[k + 1]`, written `in_seg(cu, k, i)`, so `cu[0] == 0` and
`cu[S] == T`. The *position id* of token `i` is its position inside its own sequence,
`i - cu[k]`, which rotary embeddings (RoPE) use. The *block-diagonal causal mask* lets token `i`
attend to token `j` when `j <= i` and both lie in the same sequence (`same_seq(cu, i, j)`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M194` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the assert (R1), invariant or lemma call (R5, R6) that supplies the missing fact |
| invariant not satisfied before loop | the invariant is not known when the loop starts | prove it before the loop: in the exercise, `start <= end` comes from firing `packed` at `k` (R1) |
| invariant not satisfied at end of loop body | invariant + guard at the start of a pass, then the body, do not give the invariant again | restate in the inner loop what the outer loop needs (R3), or keep the index bound in the `forall` (R4) |
| possible arithmetic underflow/overflow | an exec `-` may go below 0 (or `+` above the maximum) | an invariant `lo <= x` before `x - lo` (R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it (for `packed(cu@)` inside a loop: restate it in the invariant) |
| precondition not satisfied | a call's `requires` (a lemma's, or an index's `i < v.len()`) is not known at the call | prove it first; for a lemma call on a chosen witness, make the call inside the `if` that knows the `exists` (R6) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `old(x)` is `x` at the start of the function |
| note: recommendation not met: cannot prove that there exists values that satisfy the condition of the choose expression | printed beside a "precondition not satisfied" on a lemma call that uses the chosen witness, at a point where the `exists` is not known: the witness then satisfies nothing | move the calls that use the witness inside the `if` that knows the `exists`; where the `let … = choose` line itself stands does not matter (R6) |
| note: recommendation not met, pointing at `pos[j]` or `cu[k2]` (and at `std_specs/vec.rs`) | printed beside another error: an index inside a spec formula is not known to be in range there. Spec indexing is not checked, so the note causes no error of its own | fix the error it accompanies; in the exercise this is the missing `j < pos.len() &&` (R4) or a missing invariant |
| note: function body check: not all errors may have been reported | Verus stopped listing failures in that function | fix the listed one and save again |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`.

---

## Part 1 · `position_ids`

Statement: given a packed `cu` (at least two entries, `cu[0] == 0`, every sequence at least one
token long), return `pos` with one entry per token (`pos.len() == cu.last()`), where token `i` of
sequence `k` gets `pos[i] == i - cu[k]`.

### Using a forall that has a spec fn trigger

**R1 · a `forall` with the trigger `seq_len(cu, k)`** changes the **context** only where its
trigger term appears. `packed(cu)` says `seq_len(cu, k) >= 1` for every `k`, but a goal about
`cu[k]` and `cu[k + 1]` does not mention `seq_len`, so the forall is not used.
`assert(seq_len(cu@, k as int) >= 1);` writes the term: the forall fires at `k`, the assert
verifies, and `cu[k + 1] - cu[k] >= 1` is known afterwards. Placeholders: a timetable `t` of
departure minutes with `gap(t, k) = t[k + 1] - t[k]` and `spaced(t)`, every gap at least 1.

| Experiment | Verifier |
|---|---|
| probe `assert(t[k] < t[k + 1]);` | ✗ unknown |
| off R1 `assert(gap(t, k) >= 1);` | ✗ postcondition `t[k] < t[k + 1],` |

### Unsigned subtraction in a loop

**R2 · exec `x - lo` on `u32`** adds an **underflow goal** to the goal list: `lo <= x`. In a loop
that counts `x` up from `lo`, the invariant `lo <= x <= hi` gives it. The guard `x < hi` gives only
the upper side. Placeholders: `lo hi: u32`, the minutes since `lo` collected in `w`.

| Experiment | Verifier |
|---|---|
| off R2 `lo <= x <= hi,` | ✗ overflow `w.push(x - lo);` · ✗ postcondition `forall\|j: int\| 0 <= j < w.len() ==> w[j] < hi - lo,` · ✘ `0 <= x - lo` |
| probe `let back: u32 = lo - x;` | ✗ overflow `let back: u32 = lo - x;` · ✘ `0 <= lo - x` |

The probe subtracts the other way round: nothing says `x <= lo`.

### Nested loops

**R3 · an inner loop** changes the **context** like any loop: inside it, the outer loop's invariant
and guard are not known, and a variable the inner loop changes is described only by the inner
invariant. So an inner loop that pushes to `w` restates the outer invariant's facts about `w`.
Placeholders: `n` rows of 3 seats, every seat gets 5.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|j: int\| 0 <= j < w.len() ==> w[j] == 5,` | ✗ invariant maintained `forall\|j: int\| 0 <= j < w.len() ==> w[j] == 5,` |
| probe `assert(r < n);` | ✗ unknown |

The error is on the **outer** invariant: after the inner loop the verifier knows only the inner
invariant about `w`. The probe shows that even the outer guard `r < n` is unknown in the inner body.

### Pushing keeps only what is below the old length

**R4 · `j < w.len() &&` inside an invariant's `forall`** changes the **goal list**. `w.push(x)`
keeps `w[j]` for every `j` below the **old** length, and only there. When the forall's condition
does not bound `j` by `w.len()` (in the exercise the condition is `in_seg(cu@, k2, j)` with
`k2 < k`, and `j < cu[k]` would need induction), the forall carries the bound itself: it is proved
once, when the entry is written, and every later push keeps it. Write the bound on its own line, so
the two conjuncts read clearly. Placeholders: `within(j, h)` (`0 <= j < h`), the first `h` entries
of `w` are 0, then `n` more pushes.

| Experiment | Verifier |
|---|---|
| off R4 `j < w.len() &&` | ✗ invariant maintained `w[j] == 0,` |

### Worked combination

**W1 · R1 + R3:** for a timetable `t` with `t[0] == 0`, `w[m]` is the number of minutes left before
the next departure, so every entry is at least 1. Outer loop over the trips: restate the timetable
facts, keep `w.len() == t[k]` and the fact about `w`'s entries. Before the inner loop, fire `spaced`
at `k` (R1), so `m <= next` holds at entry. Inner loop over the minutes of trip `k`, pushing
`next - m`: keep `m <= next`, `w.len() == m`, and restate the fact about `w`'s entries (R3). The
guard `m < next` keeps `next - m` from underflowing, so W1 needs no R2 invariant.

| Experiment | Verifier |
|---|---|
| off W1 `assert(gap(t@, k as int) >= 1);` | ✗ invariant on entry `m <= next,` |
| off W1 `forall\|j: int\| 0 <= j < w.len() ==> w[j] >= 1,` | ✗ invariant maintained `forall\|j: int\| 0 <= j < w.len() ==> w[j] >= 1,` |

The second row fails on the **outer** invariant, as in R3.

`position_ids` has W1's two loops and its length facts (`pos.len() == cu[k]` outside, `pos.len() == i`
inside), but differs in two ways. Its entries depend on the sequence, so the facts about them are
`forall`s indexed by sequence: one over the finished sequences, triggered by `in_seg`, which must
carry its index bound (R4), restated in the inner loop (R3); and one over sequence `k`'s entries so
far. And it pushes `i - start`, a subtraction the guard does not protect (R2). The `forall`
formulas are yours to write.

## Part 2 · `mask_from_positions`

Statement: let token `i` lie in sequence `k`, with position id `p = i - cu[k]`. Then for any `j`,
`j <= i && i - j <= p` holds exactly when `j <= i` and `i`, `j` lie in one sequence. By Part 1,
`p == pos[i]`, so the causal mask of a packed batch can be computed from the position ids alone.

Why `p` and not the whole `pos`: if the lemma required all of Part 1's postcondition about `pos`,
the verifier would prove it with an empty body. That forall pins `pos[i]` once for every sequence
`i` lies in, so a second sequence `k2` containing `i` would force `cu[k2] == cu[k]` at once, and
the uniqueness argument below would never be needed. With only `p`, it is.

The `==>` direction needs no proof text: `k` is a witness for `same_seq`, and the verifier finds it
because the `requires` already contain the trigger term `in_seg(cu, k, i)`. The `<==` direction
needs "`i` lies in only one sequence", which needs the two entries below.

If the postcondition fails, the ✔/✘ tree marks parts of **both** directions with ✘, including
`old(j) <= old(i) ✘` and `same_seq(…) ✘` under the `==>` branch. Those marks on the `==>` branch
are spurious: the `==>` direction holds with no proof text (asserting it alone verifies). Read only
the `<==` branch, whose ✘ line is `old(i) - old(j) <= old(p) ✘`.

### Induction over neighbours

**R5 · a recursive `proof fn` with `decreases`** is an induction. It changes the **context** of every
caller: after a call, its `ensures` at the call's arguments is known. `packed` speaks of neighbours
only, and comparing `cu` at two indices `a < b` that are further apart needs a chain of `b - a`
steps, which no single forall instance gives. Call the lemma on the shorter chain `(a, b - 1)`,
then add the last step with R1. When `a == b` there is nothing to do. Placeholders: the timetable
`t`; `t[a] + (b - a) <= t[b]` (the gaps add up).

| Experiment | Verifier |
|---|---|
| probe `assert(t[a] <= t[b]);` | ✗ unknown |
| off R5 `r5_lift(t, a, b - 1);` | ✗ postcondition `t[a] + (b - a) <= t[b],` |
| off R5 `assert(gap(t, b - 1) >= 1);` | ✗ postcondition `t[a] + (b - a) <= t[b],` |

In the exercise the lemma states less (`cu[a] <= cu[b]`), and it is a helper you write outside the
spec.

### Naming a witness

**R6 · `let k = choose|k: int| P(k);`** changes the **context**: when `exists|k: int| P(k)` is
known, `P(k)` holds for the chosen `k`, and nothing else is known about it. The `exists` hides its
witness, and `choose` names it, so a lemma can be called at it. Placeholders: some departure is at
minute `m`, so trip 0 leaves no later than `m`.

| Experiment | Verifier |
|---|---|
| probe `assert(t[0] <= t[k]);` | ✗ unknown |
| off R6 `r5_lift(t, 0, k);` | ✗ postcondition `t[0] <= m,` |

In the exercise, work inside `if j <= i && same_seq(cu, i, j) { … }`, where the `exists` is known:
choose the witness with the same condition as `same_seq`'s body, and make the helper calls on it
there. Then split on `k2 < k` and
`k < k2`. In each case, one call of your helper shows that `i` would lie below the end of one
sequence and at or above the start of a later one. Which two indices to pass is yours to work out.

## Traps

- **`packed(cu)`'s forall does nothing until you mention `seq_len`** (R1). Without the assert before
  the inner loop, `start <= i <= end` is "not satisfied before loop", although `packed` implies it.
- **`i - start` is a `u32` subtraction** (R2). Keep `start <= i` in the inner invariant.
- **The inner loop forgets the outer invariant** (R3). Restate the forall over the finished
  sequences in the inner invariant exactly as in the outer one. The error then appears on the outer
  invariant, at the end of the outer body.
- **`j < pos.len() &&` belongs inside the forall** (R4). Without it the inner copy is "not
  satisfied at end of loop body": for a token `j` of an earlier sequence `k2`, `j < cu[k]` would
  need `cu[k2 + 1] <= cu[k]`, which is the induction of Part 2.
- **`packed(cu@)` must be restated in the outer invariant** (loop isolation), or the R1 assert
  fails.
- **Use the chosen witness only where the `exists` is known.** The `let k2 = choose|…|` line may
  stand anywhere, but the helper calls on `k2` belong inside `if j <= i && same_seq(cu, i, j)`.
  Moved outside it, each call reports "precondition not satisfied", with the note "recommendation
  not met: cannot prove that there exists values that satisfy the condition of the choose
  expression".
- **The helper lemma is not in the spec.** Write it above `mask_from_positions`'s SKELETON, outside
  the BEGIN/END SPEC regions.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a forall whose trigger is a spec fn term | `assert(seq_len(cu@, k as int) >= 1);` | R1 |
| `x - lo` on `u32` in a loop | `invariant lo <= x <= hi,` | R2 |
| an inner loop that changes `w` | restate every outer fact about `w` in the inner invariant | R3 |
| keep entries across `push` | `forall\|…\| #[trigger] P(…, j) ==>` then `j < w.len() &&` then `w[j] == …` | R4 |
| relate non-neighbour entries | recursive `proof fn` with `decreases b - a`: call `(a, b - 1)`, then R1 at `b - 1` | R5 |
| name the witness of a known `exists` | `let k2 = choose\|k2: int\| …same condition…;` | R6 |
| nested fill over packed ranges | outer: `w.len() == t[k]` + the entry fact; R1 before the inner loop; inner: `m <= next`, `w.len() == m`, the entry fact restated | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
