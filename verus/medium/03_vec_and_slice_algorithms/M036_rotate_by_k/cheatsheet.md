# M036 · Rotate by k: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants, `u8`/`u64`/`usize`,
`Vec` and its view `v@`, `spec fn`, `proof fn`, `proof { }` blocks in exec code. **New here:** the
remainder lemmas of `vstd::arithmetic::div_mod` (`lemma_small_mod`, `lemma_add_mod_noop_right`,
`lemma_mod_sub_multiples_vanish`), branching so exec arithmetic stays in range, restating values
computed before a loop.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M036` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | a lemma call (R1–R3) or an invariant that supplies the missing fact |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a lemma call in the body (R1–R3), or a restated fact (R5) |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values or the invariant at `i = 0` |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | reduce first (R2), or branch so each path computes only what fits (R4) |
| precondition not satisfied | a call's `requires` is not known; for `v[idx]` it is `idx < v.len()` | restate `n == v.len()` in the invariant (R5) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function. A `usize` check shows two `✘` lines, one per possible
size of `usize` (32 and 64 bits).

---

## Part 1 · `rotate`

Statement: return a new `Vec<u64>` `r` of the same length as `v`, with `r[i] == v[(i + k) % n]` where
`n = v.len() > 0`: `v` rotated left by `k`. `k` is any `usize`, so `i + k` may not fit in a `usize`.
In spec code `%` is the remainder on `int`, in `0 .. n - 1`.

### Remainder facts from vstd

All three lemmas come from `use vstd::arithmetic::div_mod::*;` (before `verus! {`). The verifier does
not reason about `%` by a variable on its own, so each fact below is a lemma call. In exec code the
call goes inside `proof { … }`.

**R1 · `lemma_small_mod(x, m)`** changes the **context**: from `x < m` it gives `x % m == x`. Its
arguments are `nat`, so cast: `lemma_small_mod((x + 1) as nat, m as nat);`. Placeholders:
`x m: u64` with `x + 1 < m`.

| Experiment | Verifier |
|---|---|
| probe `assert((x + 1) % (m as int) == x + 1);` | ✗ unknown |
| off R1 `proof { lemma_small_mod((x + 1) as nat, m as nat); }` | ✗ postcondition `r == (x + 1) % (m as int),` |

**R2 · `lemma_add_mod_noop_right(x, y, m)`** changes the **context**: for `m > 0` it gives
`(x + y % m) % m == (x + y) % m`. So a huge `y` can be reduced to `y % m` first, and the exec code
adds only the small `y % m`. Exec `d % m` on an unsigned type cannot overflow, and the verifier knows
`d % m < m` by itself. Placeholders: `p d m: u64` with `0 < m <= 1_000_000`, `p < m`, `d` any.

| Experiment | Verifier |
|---|---|
| probe `let bad: u64 = p + d;` | ✗ overflow `let bad: u64 = p + d;` · ✘ `p + d < 18446744073709551616` |
| probe `assert(e < m);` | ✓ known |
| off R2 `proof { lemma_add_mod_noop_right(p as int, d as int, m as int); }` | ✗ postcondition `r == (p + d) % (m as int),` |

**R3 · `lemma_mod_sub_multiples_vanish(b, m)`** changes the **context**: for `m > 0` it gives
`(-m + b) % m == b % m`, so taking one lap `m` off `b` keeps its remainder. The verifier reorders
`-m + b` into `b - m` by itself. Called twice (on `b`, then on `b - m`) it takes two laps off.
Placeholders: `b m: int` with `m > 0`.

| Experiment | Verifier |
|---|---|
| off R3 `lemma_mod_sub_multiples_vanish(b, m);` | ✗ postcondition `(b - 2 * m) % m == b % m,` |
| off R3 `lemma_mod_sub_multiples_vanish(b - m, m);` | ✗ postcondition `(b - 2 * m) % m == b % m,` |

### Exec arithmetic that stays in range

**R4 · branching before exec arithmetic** changes the **goal list**: an exec `+` or `-` adds an
overflow goal only on the path where it runs. Compare first, then compute only what fits. On a ring
of `m` slots, the slot `d` behind `p` is `p - d` when `p >= d`, else `p + (m - d)`: there `m - d > 0`
and `p + (m - d) < m`. Written `p + m - d`, the intermediate `p + m` can pass the type's range.
Placeholders: `p d m: u8` with `p < m`, `d < m`.

| Experiment | Verifier |
|---|---|
| off R4 `return p - d;` | ✗ overflow `p + (m - d)` · ✗ postcondition `r < m,` |
| probe `let bad: u8 = p + m - d;` | ✗ overflow `let bad: u8 = p + m - d;` · ✘ `p + m < 256` |

Without the early return, the `p >= d` case also reaches `p + (m - d)`, which is at least `m` there.

### The loop

**R5 · loop isolation for values computed before the loop** changes the **context** inside the loop:
a fact about a `let` before the loop (`h = x % 4`, so `h < 4`) is known before the loop and **not**
inside it, even though `h` never changes. Restate it in the invariant. Placeholders: `n x: u32` with
`n <= 1000`, `h = x % 4`, the total `c: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(h < 4);` | ✓ known |
| off R5 `h < 4,` | ✗ overflow `c = c + h;` · ✗ invariant maintained `c <= 3 * i,` · ✘ `c + h < 4294967296` |

The probe sits before the loop, where the fact is still known.

**R6 · `w.len() == i` and `forall|j: int| 0 <= j < i ==> w[j] == F(j)`** change the **goal list**:
the invariant "every entry pushed so far is right" plus the length, which says where the next push
lands. `push` leaves earlier entries unchanged, so writing entry `i` keeps both. `F` may read another
`Vec` at a computed index. Placeholders: `v: &Vec<u64>`, `n = v.len()`, the rule
`F(j) = v[n - 1 - j]`.

| Experiment | Verifier |
|---|---|
| off R6 `w.len() == i,` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> w[j] == v[n - 1 - j],` · ✗ postcondition `w.len() == v.len(),` · ✘ `spec_vec_len(w) == spec_vec_len(old(v))` |
| off R6 `forall\|j: int\| 0 <= j < i ==> w[j] == v[n - 1 - j],` | ✗ postcondition `forall\|j: int\| 0 <= j < v.len() ==> w[j] == v[v.len() - 1 - j],` · ✘ `w.view().index(j) == old(v).view().index(spec_vec_len(old(v)) - 1 - j)` |
| probe `assert(w[i as int] == v[n - 1 - i]);` | ✓ known |

### Worked combinations

**W1 · R4 + R1 + R3:** `back(p, d, m) == (p - d) % m` computed without leaving `u8`. The branch is
R4's. Each path gets a proof block saying why its value is the remainder: `p - d` is already below
`m` (R1); `p + (m - d)` is `p - d` plus one lap, which R3 takes off before R1 applies.

| Experiment | Verifier |
|---|---|
| off W1 `proof { lemma_small_mod((p - d) as nat, m as nat); }` | ✗ postcondition `r == back(p as int, d as int, m as int),` |
| off W1 `lemma_mod_sub_multiples_vanish(p - d + m, m as int);` | ✗ postcondition `r == back(p as int, d as int, m as int),` |
| probe `assert((p - d) % (m as int) == p - d + m);` | ✗ unknown |
| off W1 `lemma_small_mod((p - d + m) as nat, m as nat);` | ✗ postcondition `r == back(p as int, d as int, m as int),` |

The probe sits after the R3 call and before the R1 call: R3 alone gives
`(p - d) % m == (p - d + m) % m`, and only R1 turns the right side into `p - d + m`.

**W2 · R2 + R5 + R6:** a new `Vec` `w` with `w[j] == (v[j] + d) % m`, every slot of `v` moved
forward by `d` on a ring of `m` slots, `d` any `u64`. Reduce `d` before the loop and call R2 in the
body; restate `e == d % m` (R5); keep every pushed entry right (R6).

| Experiment | Verifier |
|---|---|
| off W2 `e == d % m,` | ✗ overflow `w.push((v[i] + e) % m);` · ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> w[j] == (v[j] + d) % (m as int),` |
| off W2 `forall\|j: int\| 0 <= j < i ==> w[j] == (v[j] + d) % (m as int),` | ✗ postcondition `forall\|j: int\| 0 <= j < v.len() ==> w[j] == (v[j] + d) % (m as int),` · ✘ `w.view().index(j) == (old(v).view().index(j) + old(d)) % old(m)` |
| off W2 `proof { lemma_add_mod_noop_right(v[i as int] as int, d as int, m as int); }` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> w[j] == (v[j] + d) % (m as int),` |

The exercise combines the two: W2's loop (reduce before, restate, push) with W1's per-branch proof,
where the branch adds rather than subtracts.

## Traps

- **`i + k` can overflow `usize`** (k is any `usize`). Reduce `k` modulo `n` first (R2). Even
  `i + s` with `s = k % n` can pass the `usize` range when `n` is near it: branch on `i < n - s`
  first and compute `i + s` only on the branch where that guarantees it fits (R4).
- **`%` by a variable is opaque to the verifier.** `x < m ==> x % m == x` and the lap-removal fact
  are lemma calls (R1, R3), not automatic.
- **`lemma_small_mod` takes `nat`.** Cast both arguments: `lemma_small_mod((i + s) as nat, n as nat)`.
  The other two take `int`: `i as int`, `n as int`.
- **Values computed before the loop are forgotten inside it** (R5). Restate `n == v.len()` (or
  `v[idx]` fails its precondition) and `s == k % n`.
- **`s < n` needs no lemma.** Exec `k % n` on `usize` gives the verifier `s < n` by itself;
  `lemma_mod_bound` is not needed.
- **The spec indexes with `int`.** `(i + k) % (v.len() as int)` is spec arithmetic on `int`: no
  overflow there, only in exec code.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the remainder lemmas | `use vstd::arithmetic::div_mod::*;` before `verus! {` | R1–R3 |
| `x % m == x` when `x < m` | `proof { lemma_small_mod(x as nat, m as nat); }` | R1 |
| replace a huge `y` by `y % m` inside `(x + y) % m` | `lemma_add_mod_noop_right(x as int, y as int, m as int);` | R2 |
| take one lap off: `(b - m) % m == b % m` | `lemma_mod_sub_multiples_vanish(b, m as int);` | R3 |
| `x + y` or `x - y` that might leave the type | compare first: `if p >= d { p - d } else { p + (m - d) }` | R4 |
| a fact about a value from before the loop | restate it in the invariant | R5 |
| "every entry pushed so far is right" | `invariant w.len() == i, forall\|j: int\| 0 <= j < i ==> w[j] == …` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
