# M009 · First zero with loop/break: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`; loop isolation (a loop does not see the function's
`requires`). **New here:** `loop` with `break`, the loop's own `ensures`, `invariant_except_break`
next to `invariant`, an `exists` invariant that keeps an index in range, `decreases` on a `loop`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M009` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows after the loop (about the variables the loop changes: its `invariant` and its `ensures`; plus the `requires` and facts on unchanged variables) does not imply that clause | add the missing fact to the loop's `ensures` (R1) or to its `invariant` (R2) |
| loop invariant not satisfied, `failed this invariant` … `at this loop exit` (pointing at a `break`) | an `invariant` clause, or a clause of the loop's `ensures`, is not known at that `break` | move a clause the break makes false to `invariant_except_break` (R2); for an `ensures` clause, add the fact it needs to `invariant_except_break` |
| invariant not satisfied at end of loop body | invariant + what the body learned do not give the invariant for the next pass | a stronger invariant, e.g. the witness clause (R3) |
| invariant not satisfied before loop | the invariant is false on entry | fix the start values or the invariant |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound in the invariant; with no guard, it must come from there (R2, R3) |
| decreases not satisfied at end of loop | a pass that goes round again does not make the measure smaller, or the measure may be negative | put the fact the measure needs in the invariant (R4) |
| loop must have a decreases clause | a `loop` with no `decreases`; reported before verification starts | add `decreases e` (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: while loop: not all errors may have been reported | information: Verus stopped after the first errors of that loop | fix those first, then re-run |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(n)` is `n` at the start of the function.

---

## Part 1 · `first_zero`

Statement: `v` contains at least one `0`. Return the index `r` of the first one: `r < v.len()`,
`v[r] == 0`, and `v[j] != 0` for every `j < r`. The intended loop is a `loop` that exits by
`break`. The checker bans only `while`, `for` and `rlimit`: an early `return` from inside the loop,
or a recursive helper, also verifies, but skips the constructs practised here.

### Leaving the loop

**R1 · `loop { … break; … }` with `ensures E`** changes the **context** after the loop. About the
variables the loop changes, the verifier knows there only the loop's `invariant` clauses and its
`ensures` clauses; the function's `requires` and facts on variables the loop does not change stay
known. A `loop` has no guard
whose negation could say why it stopped, so the `ensures` says it: `E` is proved at every `break`,
from what is known at that point (the `if` condition that led to it), and afterwards it is known.
Placeholders: `n: u64`, the counter `i: u64`.

| Experiment | Verifier |
|---|---|
| off R1 `i == n,` | ✗ postcondition `r == n` |
| probe `assert(i <= n);` | ✓ known |

The probe shows the other half: an `invariant` clause is still known after the loop.

### Two kinds of invariant

**R2 · `invariant_except_break P` and `invariant Q`** split the **goal list**. `P` must hold on
entry and be kept by every pass that goes round again, but not at a `break`, and it is **not**
known after the loop. `Q` must hold on entry, be kept by every pass **and** hold at every `break`;
it is known after the loop. A fact that the break makes false can only be an
`invariant_except_break`. Placeholders: `n: u64` with `1 <= n`, the counter `i: u64`, which the
loop increments first and breaks when it reaches `n`.

| Experiment | Verifier |
|---|---|
| off R2 `i < n,` | ✗ invariant maintained `i <= n,` · ✗ termination `loop` · ✗ overflow `i += 1;` · ✘ `i + 1 < 18446744073709551616` |
| off R2 `i <= n,` | ✗ postcondition `r <= n` |
| probe `i + 1 <= n,` | ✗ unknown |

Without `i < n` the top of a pass knows nothing that stops `i` from passing `n`: the increment may
overflow, `n - i` may go negative, and `i <= n` is no longer kept. The probe adds `i + 1 <= n` (the
same fact as `i < n`) as a plain `invariant`: it fails with "loop invariant not satisfied … at this
loop exit", pointing at the `break`, where `i == n`.

### Why the index stays in range

**R3 · `exists|k: int| lo <= k < i && P(k)` in the invariant** changes the **context** inside the
loop: "a wanted element still lies in the part not yet scanned". It keeps the index in range when
the loop has no guard. In the guide the loop scans `v` backwards for a `7`, so a witness `k` with
`0 <= k < i` forces `i > 0`, and `i - 1` cannot underflow. A pass that does not break has just seen
`v[i] != 7`, so the witness is not `i`: it lies in the smaller unscanned part, and the clause is
kept. On entry it is the `requires`. Placeholders: `v: &Vec<u8>` containing a `7`, the index
`i: usize`, `lo` a lower bound (here `0`), `P(k)` the property sought (here `v[k] == 7`).

| Experiment | Verifier |
|---|---|
| off R3 `exists\|k: int\| 0 <= k < i && v[k] == 7,` | ✗ overflow `i = i - 1;` · ✘ `0 <= i - 1` |
| probe `assert(i > 0);` | ✓ known |

In the exercise the scan goes forwards, so the clause bounds `i` from above: a witness with
`i <= k < v.len()` gives `i < v.len()`.

### Termination

**R4 · `decreases e` on a `loop`** adds a **goal**: every pass that goes round again (not the pass
that breaks) must make `e` smaller, and `e` must stay `>= 0`. A `loop` without `decreases` is
rejected before verification ("loop must have a decreases clause"). The facts the measure needs
must be in the invariant (the function's `requires 1 <= k` is not visible inside the loop, so it
is restated). Placeholders: `n k: u64`; `i` grows by `k`, so `n - i` shrinks only if
`k >= 1`.

| Experiment | Verifier |
|---|---|
| off R4 `1 <= k,` | ✗ termination `loop` |

### Worked combinations

**W1 · R1 + R2 + R4:** the least power of two `p >= n`, for `2 <= n <= 2^62`, so that also
`p < 2n`. The loop doubles `p` first and breaks once `p >= n`. `invariant_except_break`: `p < n` at
the top of every pass; it is false after the break, and it bounds `p * 2` against overflow (R2).
`invariant`: `1 <= p`, so doubling makes `n - p` shrink (R4), and the bound on `n` restated from
`requires`. `ensures`: at the break `n <= p`, and `p < 2n` because `p` was doubled from a value
below `n` (R1).

| Experiment | Verifier |
|---|---|
| off W1 `1 <= p,` | ✗ termination `loop` |
| off W1 `n <= p,` | ✗ postcondition `n <= p` · ✘ `old(n) <= p` |
| off W1 `p < 2 * n,` | ✗ postcondition `p < 2 * n` · ✘ `p < 2 * old(n)` |
| probe `assert(p < n);` | ✓ known |

The exercise uses the same three parts on a forward scan: the bound and the witness (R3) as
`invariant_except_break`, "no zero so far" as `invariant`, and "`v[i]` is the zero" as `ensures`.

## Traps

- **After a `loop`, about the variables it changes, only its `invariant` and `ensures` are known**
  (R1). The `requires` and facts on variables the loop does not change stay known. Nothing says why
  the loop stopped unless the `ensures` says it; `invariant_except_break` clauses are forgotten.
  (In the exercise the loop's `ensures i < v.len()` is even redundant: the `requires`' witness and
  the "no zero so far" invariant already give it.)
- **An `invariant` must also hold at every `break`** (R2). A clause the break makes false gives
  "loop invariant not satisfied … at this loop exit"; it belongs in `invariant_except_break`.
- **In this exercise both `invariant_except_break` clauses happen to hold at the break too**
  (there `v[i] == 0`, so `i` itself is a witness). Plain `invariant` would also verify; the split
  is the habit to practise, and W1 shows a loop that needs it.
- **`i < v.len()` follows from the witness clause** (R3): with only `i < v.len()` the verifier
  cannot show it is kept after `i += 1`; with the witness clause, `i < v.len()` adds nothing new.
- **A `loop` always needs `decreases`** (R4), and a missing one is an error before verification,
  not a failed goal. `v.len() - i` is an `int` in spec code, so it is `>= 0` only because the
  invariant keeps `i < v.len()`.
- **`while` and `for` are banned** in this exercise (the checker rejects them outside comments).
  That is all it enforces about the loop: `if v[i] == 0 { return i; }` in place of `break`, with
  every clause in a plain `invariant` and no loop `ensures`, also verifies. Write the `break`
  version: it is the one that needs R1 and R2.
- **`rlimit` is banned:** `#[verifier::rlimit(N)]` on a function would override the checker's limit.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop that stops at a `break` | `loop invariant … ensures … decreases … { if done { break; } … }` | R1 |
| what is known after the loop | about what it changes: its `invariant` and `ensures` clauses; the `requires` and unchanged variables stay known | R1 |
| why the loop stopped, after it | `ensures E` on the loop, proved at each `break` | R1 |
| a fact true at each pass's top, false at the break | `invariant_except_break P` | R2 |
| a fact true always, after the loop included | `invariant Q` | R2 |
| keep an index in range with no guard (`P(k)`: the property sought) | `invariant_except_break exists\|k: int\| i <= k < v.len() && P(k)` | R3 |
| prove a `loop` terminates | `decreases e`, with the facts `e` needs in the invariant | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
