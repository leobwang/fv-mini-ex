# M007 · Ackermann grows: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`, `assert`,
calling a lemma, and a recursive `proof fn` on one argument (`decreases n`) as an induction.
**New here:** a lexicographic `decreases m, n` on a lemma, induction hypotheses at pairs where the
second argument grows, lemma calls at a spec-fn value, unfolding a recursive spec fn one level more
with `assert`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M007` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | what the verifier knows at the end of the lemma (or of one branch) does not imply the clause | the missing recursive call (R2, R3) or unfolding `assert` (R4) |
| could not prove termination (pointing at a recursive call) | the call's arguments are not shown smaller than the lemma's in the `decreases` measure | a lexicographic `decreases m, n` (R1), in the right order; or call at a smaller pair |
| recursive function must have a decreases clause | a recursive `proof fn` has no `decreases`; this stops Verus before it verifies anything | add `decreases …` after `END SPEC`, before `{` |
| assertion failed | the asserted fact is not known at that point | the step that would supply it (a call before the assert) |
| mismatched types: expected `nat`, found `int` | `m - 1` in spec code is an `int`; a `nat` parameter needs a `nat` | `(m - 1) as nat` (safe once `m > 0` is known) |
| a note under `note: diagnostics via expansion` | the failed clause, written with `old(n)` for the argument `n` and `clip(nat, x)` for an `int` value turned into a `nat` | read it as the clause itself |

---

## Part 1 · `lemma_ack_gt`

Statement: for all `m, n: nat`, `ack(m, n) > n`. `ack` calls itself at `(m - 1, 1)` when `n == 0`,
and at `(m, n - 1)` and then `(m - 1, ack(m, n - 1))` otherwise; its frozen `decreases m, n` says
those pairs are smaller lexicographically. The proof is an induction with the same shape.

### The measure

**R1 · `decreases i, j,` on a recursive proof fn** changes the **goal list**: every recursive call
adds a termination goal, "the arguments `(i2, j2)` are smaller than `(i, j)` lexicographically":
`i2 < i`, or `i2 == i` and `j2 < j`. With `decreases i` alone, a call that keeps `i` and lowers `j`
is not shown to terminate. In the guide the second component sits on a line of its own, so the
step removes only it. Placeholders: the guide's `clock(i, j)` (a countdown with `i` laps left and
`j` ticks left in the current lap; when the ticks run out a lap is spent and the ticks reset to 5).

| Experiment | Verifier |
|---|---|
| off R1 `j,` | ✗ termination `r1_lex(i, (j - 1) as nat);` |
| probe `r1_lex(i, j);` | ✗ termination `r1_lex(i, j);` |
| probe `r1_lex((i - 1) as nat, j + 100);` | ✓ known |

A call at the same pair never terminates. A call with the first argument smaller is fine even
when the second jumps up by 100.

### Induction hypotheses

**R2 · a recursive call is the induction hypothesis**: it changes the **context** by adding the
lemma's own `ensures` at the smaller pair. A lexicographic induction may call itself with the first
argument smaller and the second anything (in the guide, 5 when `j == 0`). Each branch needs a call
at every pair its unfolded definition mentions. Placeholders: `clock(i, j) >= i + j`.

| Experiment | Verifier |
|---|---|
| probe `assert(clock((i - 1) as nat, 5) >= i + 4);` | ✗ unknown |
| off R2 `r2_ih((i - 1) as nat, 5);` | ✗ postcondition `clock(i, j) >= i + j,` |
| off R2 `r2_ih(i, (j - 1) as nat);` | ✗ postcondition `clock(i, j) >= i + j,` |

The probe sits before the call: the fact is not known until the call adds it.

**R3 · a lemma call at a spec-fn value**: the argument of a lemma call may be any spec expression,
including a value such as `clock(i, j)`. The call changes the **context** with the `ensures` at that
value: `r2_ih(i, clock(i, j))` gives `clock(i, clock(i, j)) >= i + clock(i, j)`. Placeholders:
`clock(i, clock(i, j)) >= clock(i, j)`.

| Experiment | Verifier |
|---|---|
| probe `assert(clock(i, clock(i, j)) >= clock(i, j));` | ✗ unknown |
| off R3 `r2_ih(i, clock(i, j));` | ✗ postcondition `clock(i, clock(i, j)) >= clock(i, j),` |

### Worked combination

**W1 · R2 + R3:** two calls chained. The inner call bounds `clock(i, j)`; the outer call, at the
value `clock(i, j)`, bounds `clock(i, clock(i, j))` in terms of it. Together they give
`clock(i, clock(i, j)) >= 2 * i + j`. Each call alone is not enough.

| Experiment | Verifier |
|---|---|
| off W1 `r2_ih(i, j);` | ✗ postcondition `clock(i, clock(i, j)) >= 2 * i + j,` |
| off W1 `r2_ih(i, clock(i, j));` | ✗ postcondition `clock(i, clock(i, j)) >= 2 * i + j,` |

The exercise's `n > 0` branch chains an inner and an outer call the same way, inside the
recursive lemma itself.

## Part 2 · `lemma_ack_one`

Statement: `ack(1, n) == n + 2` for all `n: nat`. An induction on `n` alone (`decreases n`). Each
case unfolds `ack(1, _)` once, and what that unfolding produces is a term `ack(0, _)` that the
verifier does not unfold again by itself.

### Unfolding one more level

**R4 · `assert(f(a) == v);`** changes the **context**. The verifier unfolds a recursive spec fn one
level per use (fuel 1): `clock(1, 0)` unfolds to `1 + clock(0, 5)`, and the new term `clock(0, 5)`
is not unfolded again. Mentioning it in an `assert` unfolds it once more; after the assert its value
is known. The argument may be any expression, not only a literal. Placeholders: `clock(1, 0) == 6`.

| Experiment | Verifier |
|---|---|
| probe `assert(clock(1, 0) == 1 + clock(0, 5));` | ✓ known |
| off R4 `assert(clock(0, 5) == 5);` | ✗ postcondition `clock(1, 0) == 6,` |

The probe shows the first unfolding is automatic; only the second level needs the step.

### Worked combination

**W2 · R4 + induction on one argument:** the closed form `clock(1, j) == j + 6`. The base case needs
the unfold of R4; the step case needs only the induction hypothesis, because `clock(1, j)` unfolds
straight to `1 + clock(1, j - 1)`.

| Experiment | Verifier |
|---|---|
| off W2 `assert(clock(0, 5) == 5);` | ✗ postcondition `clock(1, j) == j + 6,` |
| off W2 `w2_closed_form((j - 1) as nat);` | ✗ postcondition `clock(1, j) == j + 6,` |

In the exercise the step case also produces a term `ack(0, k)` with `k = ack(1, n - 1)`: it needs
the induction hypothesis **and** an R4 assert at that `k`.

## Traps

- **`decreases` is not part of the frozen signature.** Write it after `// END SPEC`, between the
  `ensures` and the `{` of the body.
- **No `decreases` at all** on a recursive lemma gives "recursive function must have a decreases
  clause": Verus stops before verifying anything, so no other error of the file shows.
- **The order matters.** `decreases n, m` in `lemma_ack_gt` gives "could not prove termination" on
  both calls whose first argument is `m - 1`, since their second argument (`1`, or `ack(m, n - 1)`)
  is not smaller than `n`. Use `decreases m, n`, the measure of `ack` itself.
- **`m - 1` is an `int`** in spec code; a `nat` argument needs `(m - 1) as nat`.
- **Each recursive spec call unfolds only once** (R4). `ack(1, 0)` becomes `ack(0, 1)`, which is not
  unfolded further: say what it is with an `assert`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **`rlimit` is banned:** `#[verifier::rlimit(N)]` on a function would override the checker's limit.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a pair, lexicographic | `decreases m, n,` after `END SPEC`, before `{` | R1 |
| the lemma's fact at a smaller pair | a recursive call `lemma((m - 1) as nat, 1);` | R2 |
| the lemma's fact at a spec-fn value | `lemma((m - 1) as nat, f(m, (n - 1) as nat));` | R3 |
| chain two bounds (inner, then outer) | two calls, the second at the value the first bounds | W1 |
| unfold a recursive spec fn one more level | `assert(f(0, t) == …);` for the term `f(0, t)` left after one unfolding | R4 |
| a closed form by induction on one argument | `decreases n,`, base case with an R4 assert, step case calls the lemma at `n - 1` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
