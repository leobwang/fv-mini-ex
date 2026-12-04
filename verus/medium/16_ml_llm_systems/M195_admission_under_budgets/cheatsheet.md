# M195 · FCFS admission under token and block budgets: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entry **W1** is `w1_load`. Toggle its step, save, and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `for` loops with
invariants, `u32`/`u64` and widening with `as u64`, `Vec` and its view `v@`, `spec fn`,
`if`/`else`. Unfolding a recursive spec fn on a prefix with `=~=` (M037 R6). A maximality
`ensures k == n || …` (E128). The exec form of `blocks` (E126). **New here:** one `=~=` assert
that unfolds two spec fns at once, `return` inside a `for` loop as the "does not fit" exit, and a
budget invariant that doubles as the overflow bound.

**Domain words.** A *request* waiting in vLLM's queue carries a *prompt* of `lens[i]` *tokens*.
Running a request's prompt for the first time (the *prefill*) writes one *KV cache* entry (the
attention keys and values) per token. The KV cache is cut into *blocks* of 16 token slots, so a
prompt of `len` tokens needs `blocks(len) = (len + 15) / 16` free blocks. Each scheduler step has a
*token budget* (`max_num_batched_tokens`): the prompt tokens of all requests it admits must fit in
it. *FCFS* (first-come first-served) admission walks the queue in order and stops at the first
request that breaks one of the two budgets, even if a later, shorter one would fit: that is
*head-of-line blocking*, and it is what keeps FCFS fair. (vLLM does skip a prompt that can never
fit, one longer than `prompt_limit` or bigger than the whole cache: it marks it ignored and goes
on. The model leaves such requests out.) The answer is the number `k` of requests
admitted, always a prefix of the queue.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M195` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause, `at this exit` under a `return`) | at that exit the context does not imply that clause. A function with an early return has two exits, and the same clause can fail at each: it is then reported twice | an invariant (R2, R3) or the unfold assert before the return (R1) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | the unfold assert (R1), or a stronger invariant |
| possible arithmetic underflow/overflow | an exec `+` may leave `u64` | keep the running total below its budget in the invariant (R3) |
| note: while loop: not all errors may have been reported | Verus stopped listing failures in that loop | fix the listed one and save again |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `clip(u64, x)` is `x as u64`, `tmp%` an operand already computed (`v[i]`) |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function, and `A || B || C` is printed as
`!(A || B) ==> C`.

---

## Part 1 · `admit_prefix`

Statement: given the prompt lengths `lens` of the waiting queue, the token budget `budget` and the
number of free KV blocks `free_blocks`, return `k <= lens.len()` such that the first `k` prompts
fit both budgets (`sum` of their lengths `<= budget`, `sum_blocks` of their block counts
`<= free_blocks`), and either `k` is the whole queue or the first `k + 1` prompts break one of the
budgets.

### Unfolding two sums at once

**R1 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the
**context** for every spec fn that peels off the last element. `kg` and `heavy` in the guide
(`sum` and `sum_blocks` in the exercise) are both defined from `f(s.drop_last())`, so both need
"the longer prefix without its last element is the shorter prefix" to unfold on
`s.subrange(0, k + 1)`. The verifier does not see it by itself; after the one `=~=` assert, both
unfold. Placeholders: parcel weights `s: Seq<u32>`, `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(kg(s.subrange(0, k + 1)) == kg(s.subrange(0, k)) + s[k]);` | ✗ unknown |
| off R1 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `kg(s.subrange(0, k + 1)) == kg(s.subrange(0, k)) + s[k]` · ✗ postcondition `heavy(s.subrange(0, k + 1)) == heavy(s.subrange(0, k))` · ✘ `kg(old(s).subrange(0, old(k) + 1)) == kg(old(s).subrange(0, old(k))) + old(s).index(old(k))` |

### Stopping at the first that does not fit

**R2 · `return i;` inside a `for` loop** changes the **goal list**. On that path the loop ends:
the `ensures` is a goal right at the `return`, proved from the invariant (for `i`) and the
branch condition, and no "invariant maintained" goal arises for it. The code after the loop is
the other exit, where the invariant holds at `i = v.len()`. So a maximality clause
`k == v.len() || P(k)` is proved with `P(i)` at the early return (from the test) and with
`k == v.len()` after the loop. Placeholders: `v: &Vec<u32>`, the first parcel of 50 kg or more.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|j: int\| 0 <= j < i ==> v[j] < 50,` | ✗ postcondition `forall\|j: int\| 0 <= j < k ==> v[j] < 50` · ✘ `old(v).view().index(j) < 50` |
| probe `assert(v[i as int] >= 50);` | ✓ known |

The postcondition is reported twice, once at `return i` and once at `v.len()`. The probe sits in
the `if` branch, where the test is known.

### A budget is an overflow bound

**R3 · `invariant t <= cap`** (with `cap: u32` and `t: u64`) changes the **goal list**: it adds
"the bound holds and is kept", and in exchange the next `t + v[i] as u64` is below
`2^32 + 2^32`, so it cannot overflow `u64`. The loop keeps the bound because it adds `v[i]` only
when the new total is still `<= cap`, and returns otherwise. No product, no lemma and no
`requires` on lengths are needed. Placeholders: weights `v: &Vec<u32>`, a weight cap `cap: u32`.

| Experiment | Verifier |
|---|---|
| off R3 `t <= cap,` | ✗ overflow `let n = t + v[i] as u64;` · ✗ postcondition `t <= cap` · ✘ `tmp% + clip(u64, tmp%) < 18446744073709551616` |
| probe `assert(t + v[i as int] < 0x2_0000_0000);` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3:** load parcels in queue order while the heavy ones (50 kg or more) still
have trolleys, `tr` of them, and return how many were loaded. A running count `c: u64`, kept
equal to `heavy` of the loaded prefix (the invariant `c == heavy(v@.subrange(0, i as int))`) and
`<= tr` (R3). The body unfolds `heavy` FIRST (R1): the test `n > tr` is about the prefix
`v[0..i+1)`, so the early return (R2) needs the unfolded fact, not only the next pass. The
ensures has the exercise's shape with one cap instead of two.

| Experiment | Verifier |
|---|---|
| off W1 `c == heavy(v@.subrange(0, i as int)),` | ✗ postcondition `heavy(v@.subrange(0, k as int)) <= tr` · ✗ postcondition `heavy(v@.subrange(0, k + 1)) > tr` · ✘ `heavy(old(v).view().subrange(0, k)) <= old(tr)` |
| off W1 `c <= tr,` | ✗ overflow `let n = if v[i] >= 50 { c + 1 } else { c };` · ✗ postcondition `heavy(v@.subrange(0, k as int)) <= tr` · ✘ `c + 1 < 18446744073709551616` |
| off W1 `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | ✗ postcondition `heavy(v@.subrange(0, k + 1)) > tr` · ✗ invariant maintained `c == heavy(v@.subrange(0, i as int))` · ✘ `heavy(old(v).view().subrange(0, k + 1)) > old(tr)` |

`admit_prefix` is W1 with two caps. It has two running totals, `toks` and `blks`, each with its
own pair of invariants (equal to its spec fn on `lens@.subrange(0, i as int)`, and at most its
budget). One unfold assert serves both sums (R1). The exit test is one `if` joining the two
over-budget comparisons with `||`. In that branch only the disjunction is known,
which is exactly what the last `ensures` asks for. The block count of one prompt is E126's exec
form, `let q = len / 16; if len % 16 == 0 { q } else { q + 1 }`; with the literal 16 it equals
`blocks(len as int)` with no proof text. The widened `(len as u64 + 15) / 16` also verifies.

## Traps

- **Unfold before the early return** (R1, W1). Placed below the `return i`, the assert still
  keeps the invariants, but the return's maximality clause, about `lens[0..i+1)`, fails.
- **Keep both budget bounds in the invariant** (R3). `toks <= budget` is the second
  postcondition at the early exit, and it is also what stops `toks + len as u64` from
  overflowing. The same holds for `blks <= free_blocks`.
- **Never add 15 to a `u32` length:** `(len + 15) / 16` on `u32` overflows for the 15 largest
  lengths. Use E126's form, or widen first.
- **Round up the block count.** With `need = len / 16` the `blks` invariant is "not satisfied at
  end of loop body": a 17-token prompt needs 2 blocks, not 1.
- **Do not skip a request that does not fit.** Admitting later requests after a misfit is not a
  prefix; returning at the first misfit is both FCFS and what the spec says.
- **`subrange` takes `int`.** Write `lens@.subrange(0, i as int)`; `i + 1` is already an `int`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold every last-element spec fn on a prefix | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | R1 |
| stop at the first item that does not fit | `for i in 0..n invariant … { …; if over { return i; } … } n` | R2 |
| maximality at the two exits | `return i` proves the test's disjunct; after the loop, `k == n` | R2 |
| a running total cannot overflow | `invariant t <= cap` with `cap: u32`, `t: u64` | R3 |
| one cap, a running total and an early exit | invariants `c == f(v@.subrange(0, i as int))`, `c <= cap`; unfold first; test; return | W1 |
| two caps | two totals, two invariant pairs, `if t > c1 as u64 \|\| b > c2 as u64 { return i; }` | W1 |
| blocks for a `u32` length | `let q = len / 16; if len % 16 == 0 { q } else { q + 1 }` | E126 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
