# H021 · Sieve of Eratosthenes: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants
(and loop isolation: restate the `requires` a loop needs), `usize`, `Vec` with `v@` and `push`,
`spec fn`, `proof fn`, lemma calls in `proof { … }` blocks, `assert forall|x| R(x) implies Q(x) by { … }`.
**New here:** `choose`, `by (nonlinear_arith) requires …`, proving an `exists` and a `!exists`, ghost
variables, `Vec::set` on a `&mut Vec`, `#[trigger]`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H021` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing step: a lemma call, a witness (R3), a nonlinear_arith step (R2) |
| assertion failed, on an `assert forall … by { … }` | for some `x` the block does not prove the claim | a case split, or the lemma call that covers that case |
| assertion failed, on `assert(F) by (nonlinear_arith)` | `F` does not follow from the `requires` written after it (nothing else is visible there) | list the facts it needs in its own `requires` (R2) |
| precondition not satisfied (on a lemma call) | the caller does not know the lemma's `requires` at those arguments | supply the missing fact first; a `✘` line names it |
| invariant not satisfied before loop | the invariant is false at the start | a step before the loop (here: the gap between `i` and `i + i`) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again | a step in the body (R2, R5), or a stronger invariant |
| possible arithmetic underflow/overflow | an exec `+` may leave its type's range | restate the `requires` bound in the invariant (loop isolation) |
| decreases not satisfied at end of loop | the measure did not shrink, or became negative: an `int` measure must still be `>= 0` after the last pass | an invariant that bounds it, such as `j <= n + i` for `decreases n + i - j` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing, or a `#[trigger]` of your own (R7) |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`. For a
`&mut v` parameter, `old(v)` (v at the start) appears as `mut_ref_current(old(v))` and `final(v)`
(v at the end) as `mut_ref_future(old(v))`.

---

## Part 1 · `sieve`

Statement: return `r: Vec<bool>` with `r.len() == n + 1` and `r[m] == is_prime(m)` for every
`m <= n`. `divides(d, m)` says `k * d == m` for some integer `k`, and `is_prime(m)` says `m >= 2` and
no `d` with `2 <= d < m` divides `m`. The milestones split the work: two lemmas about `divides`, and
`mark_multiples`, which clears `r[2i], r[3i], …` up to `n`.

### Exists and choose

**R1 · `let k = choose|k: int| P(k);`** changes the **context**: when `exists|k| P(k)` is known, `k`
is a value with `P(k)`. An `exists` in the context is a fact about *some* value the proof cannot
name; `choose` names it, so a lemma, or the `requires` of a nonlinear_arith step, can be applied to
it. `P` can be any predicate whose `exists` is known, also the negation of a forall: from
`!(forall|d| A(d) ==> !B(d))` you can choose `A(d) && B(d)`. Placeholders: `m: int` with
`requires is_square(m)`, the root `k`.

| Experiment | Verifier |
|---|---|
| probe `assert(m >= 0);` | ✗ unknown |
| probe `assert(k * k == m);` | ✓ known |
| off R1 `lemma_sq_nonneg(k);` | ✗ postcondition `m >= 0` |

Before the `choose` the verifier knows that some square root exists, but not that `m >= 0`: that
needs the lemma at one particular root, and `choose` provides it.

**R2 · `assert(F) by (nonlinear_arith) requires A, B;`** changes the **goal**: `F` is proved with
nonlinear reasoning (products of variables), from `A` and `B` **only**. The ordinary solver treats
`a * b` like an unknown function, so a plain `assert(F);` fails, and nonlinear_arith without the
`requires` does not see the function's own `requires`. Placeholders: `a b: int` with
`0 <= a <= b`.

| Experiment | Verifier |
|---|---|
| probe `assert(a * a <= b * b);` | ✗ unknown |
| probe `assert(a * a <= b * b) by (nonlinear_arith);` | ✗ unknown |
| off R2 `assert(a * a <= b * b) by (nonlinear_arith) requires 0 <= a <= b;` | ✗ postcondition `a * a <= b * b` |

**R3 · a witness term** proves an `exists` **goal**. The verifier proves `exists|k| #[trigger] (k * k) == m`
only when a term `w * w` with `w * w == m` is in the context; it never invents `w` by itself. An
assert that mentions the term is enough. Placeholders: the goal `is_square(9)`, the witness `3`.

| Experiment | Verifier |
|---|---|
| probe `assert(is_square(9));` | ✗ unknown |
| off R3 `assert(3 * 3 == 9);` | ✗ postcondition `is_square(9)` |

**R4 · `assert forall|k: int| #[trigger] (k * k) != m by { … }`** proves a `!exists`: it changes the
**context**. `!is_square(m)` means every `k` has `k * k != m`, a forall. Its trigger is the exists's
trigger term, so a supposed witness `k` with `k * k == m` would match it. The block proves the claim
for one arbitrary `k`. Placeholders: `m = -1`, the helper `lemma_sq_nonneg(k)` (`k * k >= 0`).

| Experiment | Verifier |
|---|---|
| probe `assert forall\|k: int\| #[trigger] (k * k) != -1 by { }` | ✗ unknown |
| off R4 `assert forall\|k: int\| #[trigger] (k * k) != -1 by { lemma_sq_nonneg(k); }` | ✗ postcondition `!is_square(-1)` |

### The marking loop

**R5 · a ghost loop counter**, `let ghost mut t: int = 0;` updated by `proof { t = t + 1; }`,
changes the **goal list**: an invariant may mention `t` (here `s == t * t`), although no exec
variable holds it. Ghost code is erased when the program runs. The counter is also the witness that
`s` is a square (R3), and keeping `s == t * t` needs one nonlinear_arith step for `(t + 1) * (t + 1)`
(R2). Placeholders: `n: u64` with `n <= 1_000_000`; `s` runs through `0, 1, 4, 9, …` by adding
`d = 1, 3, 5, …`.

| Experiment | Verifier |
|---|---|
| off R5 `s == t * t,` | ✗ postcondition `is_square(s as int)` · ✘ `is_square(s)` |
| off R5 `assert((t + 1) * (t + 1) == t * t + 2 * t + 1) by (nonlinear_arith);` | ✗ invariant maintained `s == t * t` |
| off R5 `proof { t = t + 1; }` | ✗ invariant maintained `s == t * t` · ✗ invariant maintained `d == 2 * t + 1` |
| probe `assert(is_square(s as int));` | ✓ known |

**R6 · `v.set(j, x);`** on a `&mut Vec` changes the **context**: afterwards `v@` is the previous `v@`
with entry `j` replaced by `x`, so `v[j] == x` and every other entry is unchanged. It requires
`j < v.len()`. In a function with a `&mut v` parameter, `old(v)` is `v` at the start and `final(v)`
in the `ensures` is `v` at the end; a caller of such a function (`mark_multiples(&mut r, i, n)`)
afterwards knows about `r` exactly what the callee's `ensures` say. Placeholders: `v: &mut Vec<bool>`,
`j < old(v).len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(!v[j as int]);` | ✗ unknown |
| off R6 `v.set(j, false);` | ✗ postcondition `!final(v)[j as int]` · ✘ `!((mut_ref_future(old(v))).view().index(old(j)))` |
| probe `assert(v@ == old(v)@.update(j as int, false));` | ✓ known |

No snapshot of `v` before the `set` is needed: `set`'s own `ensures` relates the new `v` to the old.

**R7 · `#[trigger]`** picks the term that makes the verifier use a forall, and so changes what the
**context** yields. With `#[trigger] v[m]`, the fact `forall|m| … ==> v[m] == F(m)` is applied at
every `m` for which some `v[m]` occurs (reading `v[i]` in code, a `requires` about `v[i]`). Without
it Verus picks a trigger itself, here `F(m)`, and a fact about `v[i]` alone never brings in `F(i)`.
The guide puts `#[trigger]` on its own line so that it can be toggled. Placeholders: `v: Seq<bool>`
with `v[i]` true and `v[m] == is_square(m)` for every `m`.

| Experiment | Verifier |
|---|---|
| off R7 `#[trigger]` | ✗ postcondition `exists\|k: int\| #[trigger] (k * k) == i` |
| probe `assert(is_square(i));` | ✓ known |

### Worked combinations

**W1 · R1 + R2 + R3:** a product of two squares is a square. Choose both roots `x` and `y` (R1);
one nonlinear_arith step, with the two choose facts as its `requires` (R2), proves the product
equation, and its term `(x * y) * (x * y)` is the witness the `exists` goal needs (R3).

| Experiment | Verifier |
|---|---|
| probe `assert((x * y) * (x * y) == a * b);` | ✗ unknown |
| off W1 `assert((x * y) * (x * y) == a * b) by (nonlinear_arith) requires x * x == a, y * y == b;` | ✗ postcondition `is_square(a * b)` |

**W2 · R2 + R4:** no square lies strictly between `t * t` and `(t + 1) * (t + 1)`. Prove the forall
for one `k` at a time (R4), splitting on where `k` lies, with one nonlinear_arith step per case (R2).

| Experiment | Verifier |
|---|---|
| off W2 `assert(k * k <= t * t) by (nonlinear_arith) requires -t <= k <= t;` | ✗ assertion `assert forall\|k: int\| #[trigger] (k * k) != m by {` |
| off W2 `assert(k * k >= (t + 1) * (t + 1)) by (nonlinear_arith) requires k > t \|\| k < -t, t >= 0;` | ✗ assertion `assert forall\|k: int\| #[trigger] (k * k) != m by {` |

**W3 · R5 + R6 + R7 + W2:** clear every square entry of `v`. `s` runs through the squares by adding
`d = 2t + 1`; the ghost `t` is the root of `s` (R5). The invariant says what is cleared so far,
`v[m] == (old(v)[m] && !(m < s && is_square(m)))`, triggered on `v[m]` (R7). In the body: `set`
`v[s]` (R6); `s` itself is a square (R3: the witness `t * t` is in the invariant), and nothing
between `s` and the next square is one (W2, for every `m` at once with assert forall). The measure
is `v.len() - t`, with `t <= s` in the invariant: `v.len() - s` would go negative when `s` jumps past
the end.

| Experiment | Verifier |
|---|---|
| off W3 `s == t * t,` | ✗ precondition `w2_between(t, m)` · ✗ invariant maintained `!(m < s && is_square(m))` |
| off W3 `forall\|m: int\| 0 <= m < v.len() ==> #[trigger] v[m] == (old(v)[m] && !(m < s && is_square(m))),` | ✗ postcondition `final(v)[m] == (old(v)[m] && !is_square(m))` |
| off W3 `v.set(s, false);` | ✗ invariant maintained `!(m < s && is_square(m))` |
| off W3 `assert((t + 1) * (t + 1) == t * t + 2 * t + 1) by (nonlinear_arith);` | ✗ precondition `w2_between(t, m)` · ✗ invariant maintained `s == t * t` |
| off W3 `assert forall\|m: int\| s < m < s + d implies !is_square(m) by { w2_between(t, m); }` | ✗ invariant maintained `!(m < s && is_square(m))` |
| off W3 `proof { t = t + 1; }` | ✗ invariant maintained `s == t * t` · ✗ invariant maintained `d == 2 * t + 1` |

The exercise follows the same plan with multiples of `i` in place of squares: `lemma_divides_trans`
is W1's shape, `lemma_no_multiple_between` W2's, and `mark_multiples` W3's loop with `j == kj * i`.

## Traps

- **Marking starts at `2 * i`, not `i * i`.** So no "smallest factor <= sqrt(m)" argument is needed:
  every multiple of `i` above `i` is cleared, and `no_div_below(m, i + 1)` is `no_div_below(m, i)`
  without the multiples of `i`.
- **nonlinear_arith sees only its own `requires`** (R2). Write there the facts it needs, such as the
  two choose facts `k1 * a == b, k2 * b == c`; the function's `requires` are not visible inside.
- **An `exists` needs its witness term** (R3). `divides(a, c)` is proved once a term `w * a` with
  `w * a == c` is in the context; a nonlinear_arith step that mentions it is enough.
- **`!divides(i, m)` is a forall** (R4). Prove `k * i != m` for an arbitrary `k`, with the trigger
  `#[trigger] (k * i)`, the same term as in `divides`.
- **`choose` needs the `exists` to be known.** In the outer loop, `r[i] == false` gives
  `!no_div_below(i, i)`; the negated forall is the `exists` you choose from (R1), and the invariant
  must be triggered on `r[m]` (R7) for `r[i]` to bring it in.
- **`decreases` must stay `>= 0` after the last pass.** `j` steps past `n`, so the invariant bounds
  it with `j <= n + i` for `decreases n + i - j`.
- **Inside a loop the `requires` are not known.** Restate `2 <= i <= n, n < 1_000_000` in
  `mark_multiples`' invariant: without `n < 1_000_000`, `j + i` may overflow; without `2 <= i`,
  the `decreases` is not shown to go down.
- **The outer invariant needs `2 <= i`.** The `else` branch chooses a divisor `d` with
  `2 <= d < i`; without `2 <= i` the call `lemma_divides_trans(d, i, m)` fails with `✘ divides(d, i)`.
  An upper bound is optional, but `i <= n + 1` is false before the loop when `n == 0`.
- **`final(r)` and `old(r)`.** In `mark_multiples`' `ensures`, `final(r)` is `r` at the end and
  `old(r)` at the start; in its loop invariant, `old(r)` is still `r` at the start of the function.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| name the witness of a known `exists` | `let k = choose\|k: int\| #[trigger] (k * d) == m;` | R1 |
| use the witness | a lemma call or a nonlinear_arith `requires` at `k` | R1 |
| a fact about products of variables | `assert(F) by (nonlinear_arith) requires A, B;` | R2 |
| prove an `exists` | mention the witness term: `assert(w * w == m);` | R3 |
| prove a `!exists` | `assert forall\|k: int\| #[trigger] (k * d) != m by { … }` | R4 |
| a counter only the proof needs | `let ghost mut kj: int = 2;` … `proof { kj = kj + 1; }` | R5 |
| overwrite one entry of a `&mut Vec` | `v.set(j, x);` | R6 |
| make a forall over `v[m]` fire on `v[i]` | `forall\|m: int\| … ==> #[trigger] v[m] == F(m)` | R7 |
| a product of witnesses is a witness | two `choose`, one nonlinear_arith | W1 |
| nothing of the form `k * d` between two values | assert forall, case split, nonlinear_arith | W2 |
| a marking loop | ghost counter + `set` + "cleared so far" invariant + gap lemma | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
