# M199 · Nucleus (top-p) cutoff: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entry **W1** is `w1_load`. Toggle its step, save, and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `while` and `for` loops
with invariants and `decreases`, `u32`/`u64`/`usize`, `Vec` and its view `v@`, `spec fn`. M037's
running total: a recursive sum spec fn unfolded one element with
`assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`, a linear bound `t <= i * K` on the
total, and the final `assert(v@.subrange(0, v.len() as int) =~= v@);`. E128's two-conjunct guard
(here the order of the conjuncts is free). M191's `assert(F) by (nonlinear_arith) requires A;`. **New here:** a fraction
threshold by cross-multiplication, an overflow bound needed by a loop **guard** (it must be an
invariant), a minimality invariant `k == 0 || …`, and the two product facts (common factor,
positivity) that the verifier does not see by itself.

**Domain words.** At each decoding step a language model gives every token of its vocabulary a
score; normalised, these are probabilities. *Nucleus* or *top-p sampling* (Holtzman et al.; the
`top_p` parameter of vLLM's sampler) keeps the smallest set of most likely tokens whose total
probability (their *mass*) reaches a threshold `p`, and samples the next token only from that set,
the *nucleus*. Here the candidates arrive sorted, largest first (as *top-k* selection outputs
them), with integer *weights* `w[i]`: candidate `i` has probability `w[i] / total`, where `total`
is the sum of all weights. The *cutoff* `k` is the nucleus size: the first `k` candidates. With
`p = num / den`, "the first `k` hold mass `>= p`" is `sum(w[..k]) / total >= num / den`, and
without floats `den * sum(w[..k]) >= num * total`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M199` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the invariant (R4, W1) or nonlinear assert (R2) that supplies the missing fact |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | bound the product by a literal (R1); in a loop guard, as an invariant (R3) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for the new values | the step in the body that re-proves it (the R3 assert, the W1 unfold) |
| requires not satisfied, on an `assert … by (nonlinear_arith) requires A` | one of the assert's own `requires` `A` is not known at that point | prove it first; inside a loop, restate the function's `requires` in the invariant |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `clip(u64, x)` is `x as u64` |
| `verification results:: N verified, M errors` with fewer errors printed than `M`, or a postcondition error that appears only after an overflow is fixed | a failed overflow check is assumed afterwards, so it can hide later errors | fix the overflow first, then save again |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function.

---

## Part 1 · `top_p`

Statement: given the candidates' weights `w` (sorted largest first, `1..=65536` of them, each
`<= 65536`, total `> 0`) and `p = num / den` with `0 < num <= den <= 65536`, return the cutoff
`k`: `1 <= k <= w.len()`, `den * sum(w[..k]) >= num * total` (the first `k` reach `p`) and
`den * sum(w[..k - 1]) < num * total` (the first `k - 1` do not). Two passes: the total, then
the scan.

### A threshold without floats

**R1 · cross-multiplication, and an exec product bounded by a literal** changes the **goal list**.
"`filled / cap >= a / b`" for positive `b`, `cap` is `b * filled >= a * cap`: two products, no
division, no rounding. In spec code both are `int`. In exec code each product of two variables
adds an overflow goal, and the verifier does not multiply bounds: `b <= 65536` and
`filled <= 2^32` do not prove `b * filled < 2^64`. A nonlinear assert bounding the product by a
**literal** closes it: either a chain ending in a literal (`x * y + c < n * m <= LIT`) or the
product bounded by the literal directly (`x * y <= LIT`). A bound by another product alone
(`x * y < n * m`) leaves `n * m` unbounded. Inside the assert, only its own `requires` `A` are
known, not the function's `requires`; exec variables (`filled: u64`, `a: u32`) may appear in `F`
and `A` beside `int` terms, each as a plain number in its type's range. Placeholders: a shelf with
`filled` of `cap` places, a fraction `a / b`.

| Experiment | Verifier |
|---|---|
| probe `let bad = (b as u64) * filled;` | ✗ overflow `let bad = (b as u64) * filled;` · ✘ `clip(u64, b) * filled < 18446744073709551616` |
| off R1 `assert(b * filled <= 0x1_0000_0000_0000) by (nonlinear_arith) requires b <= 65536, filled <= 0x1_0000_0000;` | ✗ overflow `(b as u64) * filled >= (a as u64) * cap` · ✘ `clip(u64, b) * filled < 18446744073709551616` |
| off R1 `assert(a * cap <= 0x1_0000_0000_0000) by (nonlinear_arith) requires a <= 65536, cap <= 0x1_0000_0000;` | ✗ overflow `(b as u64) * filled >= (a as u64) * cap` · ✘ `clip(u64, a) * cap < 18446744073709551616` |

In `top_p` only one product needs this before the scan: `need = num * total`. The sums fit:
`total <= 65536 * 65536 = 2^32` by M037's linear bound, so `num * total <= 2^48`.

### Products the verifier does not see

**R2 · a common factor, and positivity** change the **context**. From `a <= b` and `t >= 0` the
verifier does not get `a * t <= b * t`, and from `0 < a`, `0 < t` it does not get `0 < a * t`:
both are nonlinear. One assert `0 < a * t <= b * t` by `nonlinear_arith`, with both facts in its
`requires`, gives them. As in R1, `F` and `A` may mix exec variables and `int` terms.
Placeholders: `a b t: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(a * t <= b * t);` | ✗ unknown |
| probe `assert(0 < a * t);` | ✗ unknown |
| off R2 `assert(0 < a * t <= b * t) by (nonlinear_arith) requires 0 < a <= b, 0 < t;` | ✗ postcondition `0 < a * t,` · ✗ postcondition `a * t <= b * t,` · ✘ `0 < old(a) * old(t)` · ✘ `old(a) * old(t) <= old(b) * old(t)` |

`top_p` needs both, before the scan. **Positivity**: `0 < num * total` means the empty prefix
(mass `0`) does not reach `p`, so the scan takes at least one step and `k >= 1`. Put it in the
same assert as R1's literal bound: `0 < num * total <= 0x1_0000_0000_0000`. **Common factor**:
`den * total >= num * total`, from `num <= den`, means the whole list reaches `p`, so a scan that
stops at the end still meets the second ensures. This is where `p <= 1` is used.

### A product in the loop guard

**R3 · the guard's overflow bound is an invariant** changes the **goal list**. The guard is
evaluated at the start of every pass, before any line of the body, and the verifier checks its
overflow from the invariant alone (and the function's facts are gone: loop isolation). There is
no place to put an assert in front of it. So `d * i <= LITERAL` is an invariant, and the body,
after changing `i`, re-proves it with a nonlinear assert. That assert's `requires` need
`d <= 65536`, which inside the loop is known only if the invariant restates it. Placeholders:
rows of `d` seats; add rows until they hold at least `lim` seats, at most `n` rows.

| Experiment | Verifier |
|---|---|
| off R3 `d * i <= 0x1_0000_0000,` | ✗ overflow `while i < n && (d as u64) * (i as u64) < lim` · ✘ `clip(u64, d) * clip(u64, i) < 18446744073709551616` |
| off R3 `assert(d * i <= 0x1_0000_0000) by (nonlinear_arith) requires d <= 65536, i <= 65536;` | ✗ invariant maintained `d * i <= 0x1_0000_0000,` |

Commenting out the restated `d <= 65536,` gives "requires not satisfied" on the body's assert
(the checker has no row kind for that message, so it is not a step).

### Smallest, not just large enough

**R4 · a minimality invariant `i == 0 || g(i - 1) < lim`** changes the **goal list**. It says "the
count before this one had not reached the goal", and says nothing at `i = 0`. It is kept for
free: at the start of a pass the guard says `g(i) < lim`, and after `i = i + 1` that is the
invariant for the new `i`. After the loop it is the "smallest" half of the result; the negated
guard is the "reaches" half. Only the previous count is needed, not all earlier ones, because `g`
only grows (in `top_p`, prefix sums of non-negative weights). Placeholders: `g(i) = 3 * i`, a
limit `lim <= 3000`.

| Experiment | Verifier |
|---|---|
| off R4 `i == 0 \|\| 3 * (i - 1) < lim,` | ✗ postcondition `i == 0 \|\| 3 * (i - 1) < lim,` · ✘ `3 * (i - 1) < old(lim)` |

### Worked combination

**W1 · R3 + M037's running total:** walk shelves from the front, adding each shelf's items `v[k]`
to a running total `c`, while the load `d * c` is below a limit `q`; stop at the end or once the
load reaches `q`. Guard: two conjuncts; their order is free here (unlike E128, the guard reads no element, and the
R3 invariant already bounds `d * c`), bounds first is only a habit. Invariants: `c` is the stock of
the scanned shelves (M037), with its linear bound `c <= k * 65536`; `d * c <= 0x1_0000_0000_0000`
for the guard (R3). Body: unfold `stock` one shelf, add, step, re-prove the R3 bound. It has no
minimality clause (R4) and no fraction (R1).

| Experiment | Verifier |
|---|---|
| off W1 `c == stock(v@.subrange(0, k as int)),` | ✗ postcondition `k == v.len() \|\| d * stock(v@.subrange(0, k as int)) >= q,` · ✘ `old(d) * stock(old(v).view().subrange(0, k)) >= old(q)` |
| off W1 `d * c <= 0x1_0000_0000_0000,` | ✗ overflow `while k < v.len() && (d as u64) * c < q` · ✘ `clip(u64, d) * c < 18446744073709551616` |
| off W1 `assert(v@.subrange(0, k + 1).drop_last() =~= v@.subrange(0, k as int));` | ✗ invariant maintained `c == stock(v@.subrange(0, k as int)),` |
| off W1 `assert(d * c <= 0x1_0000_0000_0000) by (nonlinear_arith) requires d <= 65536, c <= 0x1_0000_0000;` | ✗ invariant maintained `d * c <= 0x1_0000_0000_0000,` |

The body's assert uses `c <= 0x1_0000_0000` (2^32), which follows from `c <= k * 65536` and
`k <= 65536` without help (a variable times a literal is linear).

`top_p`'s scan is W1 with `den` for `d` and `need = num * total` for `q`, plus R4's minimality
invariant (for the third ensures, on the first `k - 1` weights), and R1 + R2 before it. Pass 1 is
M037's running total.

## Traps

- **The guard's product needs an invariant, not an assert** (R3). Nothing runs before the guard
  is checked, so a bound asserted in the body comes too late for the next pass unless the
  invariant carries it.
- **`nonlinear_arith` sees only its own `requires`** (R1). The function's `requires`, earlier
  asserts and the loop invariant are invisible inside it: restate each fact it needs. Inside a
  loop, a `requires` fact (`den <= 65536`) must also be restated in the invariant, or the
  assert's own `requires` is "not satisfied".
- **Bound each exec product by a literal** (R1): `0x1_0000_0000_0000` is `2^48`, enough for
  `65536 * 2^32`.
- **`0 < num * total` is not free** (R2). Without it, `k == 0` is not ruled out: the empty prefix's
  mass `den * 0` is not known to be below `need`.
- **Existence uses `num <= den`** (R2). Without `den * total >= num * total`, a scan that ends at
  `k == w.len()` has no proof that the whole list reaches `p`.
- **`sum(w@.subrange(0, k - 1))` at `k = 0`** is outside `subrange`'s recommends. The ensures
  states it only next to `1 <= k`; write the minimality invariant so that it says nothing at
  `k == 0` (`k == 0 || …`).
- **The two inequalities pin `k` down.** Returning `w.len()` passes the second ensures but fails
  the third whenever a shorter prefix already reaches `p`; returning `1` fails the second.
- **The descending order is not used by the proof.** It is in the `requires` because top-p is
  defined on sorted candidates; any order would verify the same way.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "`x / y >= a / b`" without floats | `b * x >= a * y` (spec `int`; exec after R1) | R1 |
| an exec product cannot overflow | `assert(x * y <= LIT) by (nonlinear_arith) requires x <= A, y <= B;` or a chain `x * y + c < n * m <= LIT` | R1 |
| `a * t <= b * t`, `0 < a * t` | `assert(0 < a * t <= b * t) by (nonlinear_arith) requires 0 < a <= b, 0 < t;` | R2 |
| a product in a loop guard | `invariant d * c <= LIT,` + in the body, after the update, `assert(d * c <= LIT) by (nonlinear_arith) requires d <= A, c <= B;` | R3 |
| "the previous count had not reached it" | `invariant k == 0 \|\| g(k - 1) < lim,` | R4 |
| a running total, scanned with a stop test | W1: `while k < v.len() && (d as u64) * c < q` + R3 + M037's unfold | W1 |
| a `requires` fact inside the loop | restate it in the invariant | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
