# M010 · Loop isolation: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, overflow checks on exec arithmetic, and a `Vec` built by `push` in a loop
(E015).
**New here:** `#[verifier::loop_isolation(false)]`, nonlinear steps
`assert(F) by (nonlinear_arith) requires …;` that rule out an overflow of a product.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M010` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant that supplies the missing fact (R3) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a stronger invariant, e.g. the length next to the entries (R3) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound the loop can see (R1), and for a product a nonlinear step (R2) |
| requires not satisfied, pointing at a clause after `by (nonlinear_arith) requires` | that bound is not known where the step stands | make the bound visible there: in a loop, R1 (or restate it in the invariant) |
| precondition not satisfied (pointing at an index `v[i]` or a call) | a precondition of that operation, e.g. `i < v.len()`, is not known there | make the fact visible there: in a loop, R1 or an invariant that states it |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function.

---

## Part 1 · `axpy`

Statement: return a new `Vec<u64>` `r` as long as `x`, with `r[i] == a * x[i] + y[i]`. The
`requires` say `x` and `y` have the same length and bound `a <= 1000`, every `x[i] <= 1000` and
every `y[i] <= 1_000_000`, so every `a * x[i] + y[i] <= 2_000_000` fits in `u64` easily. The work is
to let the loop see those bounds, and to convince Verus that the product cannot overflow.

### Letting the loop see what holds before it

**R1 · `#[verifier::loop_isolation(false)]`** above a `fn` changes the **context** inside its
loops. By default a loop is *isolated*: its body and its invariant see only the invariant and the
loop's own facts (for `for i in lo..hi`, that `i` lies between `lo` and `hi`). The function's
`requires` and the facts known before the loop are gone. Without the attribute the remedy is to
copy each needed `requires` into the invariant: an invariant is known at the start of every pass,
so the copied fact is visible in the body again (and it holds after every pass for free when it
is about variables the loop does not modify). With the attribute the loop also sees every fact
that held before it about variables the loop does not modify: the `requires` (here `n <= 1000`)
and earlier `let`s (here `m == 7`). Variables the loop modifies (here `c`) are still described
only by the invariant. The attribute goes above `fn`, outside the spec region. Placeholders: `n: u32` with `requires n <= 1000`, a
counter `c: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `#[verifier::loop_isolation(false)]` | ✗ overflow `c = c + 1000;` · ✘ `c + 1000 < 4294967296` |
| probe `assert(n <= 1000);` | ✓ known |
| probe `assert(m == 7);` | ✓ known |
| probe `assert(c == 0);` | ✗ unknown |

With the attribute off, both `assert(n <= 1000);` and `assert(m == 7);` fail in the body as well:
they are facts from before the loop. `c == 0` fails either way: `c` changes in the loop, and the
invariant says only `c == i * 1000`.

### A product that cannot overflow

**R2 · `assert(F) by (nonlinear_arith) requires A, B;`** changes the **goal**: `F` is proved from
`A` and `B` alone, with reasoning about products of variables (`h * w`) that Verus does not do by
default. The `requires` list is the whole context of that proof: facts known around the step are
not used, so list every bound `F` needs. Afterwards `F` is known, and here it is exactly what rules
out the overflow of the exec `h * w` (a linear step from `h * w <= 1_000_000`). Placeholders:
`h: u32, w: u32` with `h <= 1000` and `w <= 1000`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(h * w <= 1_000_000) by (nonlinear_arith) requires h <= 1000, w <= 1000;` | ✗ overflow `h * w` · ✘ `h * w < 4294967296` |
| probe `assert(h * w <= 1_000_000);` | ✗ unknown |
| probe `assert(h * w <= 1_000_000) by (nonlinear_arith);` | ✗ unknown |

The first probe fails although `h <= 1000` and `w <= 1000` are known: the default solver does not
multiply bounds. The second fails although it is nonlinear: without `requires` the step knows
nothing about `h` and `w`.

### Entries pushed so far

**R3 · `w.len() == i` and `forall|k: int| 0 <= k < i ==> w[k] == F(k)`** change the **goal list**:
the invariant "every entry pushed so far is right" plus the length, which says where the next push
lands. `push` leaves earlier entries unchanged, so writing entry `i` keeps both. `F` may read the
input `Vec` `v`, which the loop does not modify. Placeholders: `v: &Vec<u32>`, `w: Vec<u64>`, the
rule `F(k) = 2 * v[k]`.

| Experiment | Verifier |
|---|---|
| off R3 `w.len() == i,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w[k] == 2 * v[k]` · ✗ postcondition `w.len() == v.len()` · ✘ `spec_vec_len(w) == spec_vec_len(old(v))` |
| off R3 `forall\|k: int\| 0 <= k < i ==> w[k] == 2 * v[k],` | ✗ postcondition `forall\|k: int\| 0 <= k < v.len() ==> w[k] == 2 * v[k]` · ✘ `w.view().index(k) == 2 * old(v).view().index(k)` |
| probe `assert(w[i as int] == 2 * v[i as int]);` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3:** a new `Vec<u32>` of squares, `w[j] == v[j] * v[j]`, where `requires` bounds
every `v[j]` by `10_000`, so every square fits in `u32`. The attribute lets the loop see that bound
(R1), so the probe `vi <= 10_000` is known; a nonlinear step turns it into a bound on the square
(R2); the invariant is "every square pushed so far is right" (R3).

| Experiment | Verifier |
|---|---|
| off W1 `forall\|j: int\| 0 <= j < i ==> w[j] == v[j] * v[j],` | ✗ postcondition `forall\|j: int\| 0 <= j < v.len() ==> w[j] == v[j] * v[j]` · ✘ `w.view().index(j) == old(v).view().index(j) * old(v).view().index(j)` |
| probe `assert(vi <= 10_000);` | ✓ known |
| off W1 `assert(vi * vi <= 100_000_000) by (nonlinear_arith) requires vi <= 10_000;` | ✗ overflow `w.push(vi * vi);` · ✘ `vi * vi < 4294967296` |

The exercise is W1 with two input `Vec`s and a scalar factor: the same three entries, and the
nonlinear step needs two bounds instead of one.

## Traps

- **Without the attribute a loop sees ONLY its invariant** (the default, `loop_isolation(true)`),
  not the `requires`. In the exercise that shows up as "requires not satisfied" on the bounds of
  the nonlinear step. With that step missing too, it shows up as an overflow on `a * xi` and
  "precondition not satisfied" on the index `y[i]` (the loop no longer knows `y.len() == x.len()`).
- **The attribute goes above `fn axpy`,** outside the `BEGIN SPEC` / `END SPEC` region: the spec
  region must stay unchanged.
- **The attribute does not help with what the loop changes.** Facts about `r` (its length, its
  entries) still have to be invariants (R3); only facts about `a`, `x`, `y` come for free.
- **`by (nonlinear_arith)` sees only its own `requires`** (R2). Write both `a <= 1000` and
  `xi <= 1000` there, or the step fails even though the facts are known around it.
- **Name the element first:** `let xi = x[i];` lets the nonlinear step and the push talk about the
  same value, and keeps the step's `requires` short.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **`rlimit` is banned:** `#[verifier::rlimit(N)]` on a function would override the checker's limit.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop that sees the `requires` and earlier facts | `#[verifier::loop_isolation(false)]` above `fn` | R1 |
| the same without the attribute | restate each needed fact in the invariant | R1 |
| bound a product of two variables | `assert(a * b <= K) by (nonlinear_arith) requires a <= A, b <= B;` | R2 |
| "every entry pushed so far is right" | `invariant w.len() == i, forall\|k: int\| 0 <= k < i ==> w[k] == …` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
