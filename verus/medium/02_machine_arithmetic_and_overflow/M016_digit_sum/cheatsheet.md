# M016 · Digit sum: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `u64`, `spec fn`, `proof fn`, recursive spec fns with `decreases`. **New here:** a
lemma by induction on `n / 2` (or `n / 10`), calling a lemma from exec code with `proof { … }`, the
"done + todo == total" invariant, and carrying a lemma's fact into a loop.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M016` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant (R3), or in a lemma the recursive call (R1) |
| invariant not satisfied before loop | the invariant is false, or not known, at the start | prove it before the loop: call the lemma that gives it (R2) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | a stronger invariant, or a step in the body |
| possible arithmetic underflow/overflow | an exec `+ -` may leave `u64`'s range | a bound in the invariant (R4), proved by a lemma (R1, R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `n` as `old(n)` when it means `n` at the start of the function.

---

## Part 1 · `digit_sum_loop`

Statement: return the sum of the decimal digits of `n: u64`, as defined by the spec fn
`digit_sum(n) = n % 10 + digit_sum(n / 10)` (and `digit_sum(0) == 0`), computed by a loop whose
`u64` accumulator never overflows.

### The bounding lemma

**R1 · induction on `n / 2`**: a `proof fn` that calls itself on `n / 2` changes the **context**.
The call puts its `ensures` at `n / 2`, the induction hypothesis `bits(n / 2) <= n / 2`, into the
context. With the one-level unfolding `bits(n) == 1 + bits(n / 2)`, which the verifier does by
itself, and the linear fact `1 + n / 2 <= n` for `n > 0`, that gives `bits(n) <= n`. The
`decreases n` clause adds the goal that the call is on a smaller argument. Division and `%` by a
literal are linear arithmetic, so no `by(nonlinear_arith)` (Verus's opt-in mode for multiplication
and division by variables) is needed. Placeholders: the guide's `bits(n)`, the number of binary
digits of `n`.

| Experiment | Verifier |
|---|---|
| probe `assert(bits(n / 2) <= n / 2);` | ✗ unknown |
| off R1 `r1_bits_le(n / 2);` | ✗ postcondition `bits(n) <= n` |
| probe `assert(1 + n / 2 <= n);` | ✓ known |

The first probe sits before the call: the induction hypothesis is not known until the call.

### Calling the lemma from exec code

**R2 · `proof { lemma(x); }`** inside an exec `fn` changes the **context**: the lemma's `ensures` at
`x` become known for the rest of the function. Exec code cannot call a `proof fn` directly; the
`proof` block is ghost code and costs nothing at run time. Placeholders: `n k: u64` with
`k <= bits(n)`; the fact `bits(n) <= n` makes `n - k` safe.

| Experiment | Verifier |
|---|---|
| probe `assert(bits(n as nat) <= n);` | ✗ unknown |
| off R2 `proof { r1_bits_le(n as nat); }` | ✗ overflow `n - k` · ✘ `0 <= n - k` |

### The loop invariant

**R3 · "done combined with todo == total"** changes the **goal list**. A loop that peels digits off
`m` keeps the answer for the digits already peeled (done) next to the spec fn of what is left
(todo); together they give the spec fn of the input. At the end `m == 0`, the todo part is the base
case, and the done part is the answer. For a sum the combination is `+`; in the guide's example it
is `&&`. Placeholders: the guide's `all_ones(n)` (every binary digit is 1), `b: bool`.

| Experiment | Verifier |
|---|---|
| off R3 `(b && all_ones(m as nat)) == all_ones(n as nat),` | ✗ postcondition `b == all_ones(n as nat)` · ✘ `all_ones(old(n))` |
| probe `assert(all_ones(m as nat));` | ✓ known |

The probe sits after the loop: there `m == 0`, so the todo part is `all_ones(0)`, which is true.

### Carrying the bound into the loop

**R4 · restating a lemma's fact in the invariant** changes the **goal list**. Inside a loop the
verifier knows only the invariant and the guard (loop isolation): a fact proved before the loop,
such as a lemma's `ensures`, is forgotten. A counter `c` next to the todo part `bits(m)` has
`c + 1 <= bits(n)`, but only a bound on `bits(n)` itself rules out that `c + 1` overflows. The
lemma proves `bits(n) <= n` before the loop; the invariant carries it in. Placeholders:
`n: u64`, the counter `c: u64`.

| Experiment | Verifier |
|---|---|
| off R4 `bits(n as nat) <= n,` | ✗ overflow `c = c + 1;` · ✘ `c + 1 < 18446744073709551616` |

### Worked combination

**W1 · R2 + R3 + R4:** `n - bits(n)` by counting down: `r` starts at `n` and loses `1` per binary
digit of `n`. Call the lemma before the loop (R2). Invariant: what was subtracted so far plus
`bits(m)` is `bits(n)` (R3), written `r + bits(n) == n + bits(m)`; and the lemma's fact, restated
(R4), so that `r - 1` cannot go below `0`.

| Experiment | Verifier |
|---|---|
| off W1 `proof { r1_bits_le(n as nat); }` | ✗ invariant on entry `bits(n as nat) <= n` |
| off W1 `r + bits(n as nat) == n + bits(m as nat),` | ✗ postcondition `r + bits(n as nat) == n` · ✗ overflow `r = r - 1;` · ✘ `0 <= r - 1` |
| off W1 `bits(n as nat) <= n,` | ✗ overflow `r = r - 1;` · ✘ `0 <= r - 1` |

The exercise is the same plan with `+ m % 10` instead of `- 1` and `/ 10` instead of `/ 2`, and
its own lemma about `digit_sum`.

## Traps

- **`s + m % 10` needs a bound on `s`.** Nothing in the spec bounds the digit sum; `digit_sum(n) <= n`
  is true and easy to prove by induction (R1), and it is what makes the addition safe.
- **A lemma called before the loop is forgotten inside it** (R4). Restate its fact in the invariant,
  or the overflow check has nothing to stand on.
- **Exec code calls a lemma only inside `proof { … }`** (R2), and the argument is a spec value:
  `n as nat`, not `n`.
- **The lemma needs `decreases n`** and the recursive call under `if n > 0`: for `n == 0` there is
  nothing smaller to call it on, and the base case unfolds by itself.
- **Without the done + todo invariant** (R3) the loop forgets how `s` relates to `n`: the
  postcondition fails, and so does the overflow check.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about a recursive spec fn on `n / 10` | `proof fn l(n: nat) ensures … decreases n { if n > 0 { l(n / 10); } }` | R1 |
| use a lemma in exec code | `proof { l(n as nat); }` | R2 |
| relate the accumulator to the answer | `invariant s + f(m as nat) == f(n as nat)` | R3 |
| a fact from before the loop, inside it | restate it in the invariant | R4 |
| peel the last decimal digit | `s = s + m % 10; m = m / 10;` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
