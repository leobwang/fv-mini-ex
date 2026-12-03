# E038 · Powers of three, recursively: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: an exec `fn` with `requires`/`ensures`, `u64`, a recursive `spec fn` with
`decreases`, `assert`, the type `nat` (integers `>= 0`, unbounded) and the cast `n as nat`.
**New here:** a recursive exec `fn` (one that calls itself) with a `decreases` clause, and the
recursive call's `ensures` as the induction hypothesis.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E038` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| recursive function must have a decreases clause (pointing at the signature) | the fn calls itself, and Verus accepts recursion only with a termination measure | `decreases n,` between the signature and the body (R1) |
| could not prove termination (pointing at a recursive call) | the call's argument is not shown smaller than `n` in that branch | make the call only in a branch that rules out the case where it would not shrink (`n == 0` for `n / 3`) (R1) |
| possible arithmetic underflow/overflow (pointing at an exec `+` on a recursive result) | the call's `ensures` says nothing that bounds the result | add the bound to the `ensures`: the call then knows it for the smaller argument (R2) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | in some branch the returned value is not the spec fn's value | compare your branches with the spec fn's, one by one; or put a probe `assert(is_pow3(n as nat) == v);` before the value `v` each branch returns: the probe that fails is in the faulty branch |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts. For `r == spec_fn(…)` the tree expands only the spec fn's body and marks `✘` every branch it cannot match to `r`, correct branches included; the branch you got wrong may even be marked `✔` | do not trust a single `✘` to point at the bug: use the tree to list the spec fn's branches, then compare them one by one or probe each branch as above |

In the trees Verus writes the parameter `n` of a fn as `old(n)`, and a recursive spec fn unfolded
further than one level as "reached fuel limit for recursion".

---

## Part 1 · `check_pow3`

Statement: decide `is_pow3(n)` for a `u64` `n`, where `is_pow3` is the frozen recursive spec fn:
`0` is not a power of three, `1` is, a number not divisible by `3` is not, and otherwise `n` is a
power of three exactly when `n / 3` is. The result `r` must equal `is_pow3(n as nat)`.

### Recursion needs a measure

**R1 · `decreases n,`** on a recursive exec fn changes the **goal list**, exactly as on a recursive
`spec fn`. Verus accepts a fn that calls itself only with a termination measure, and then every
recursive call adds a goal: the measure at the call's argument is smaller than `n` (a `u64` is
`>= 0` by itself). The clause goes after the `ensures`, before the body; in the exercise that is the
line just below `// END SPEC`. A call on `n / 2` (or `n / 3`) shrinks only when `n > 0`, so it must
sit in a branch that knows that. Placeholders: `r1_halve_down(n: u64)`, which calls itself on
`n / 2` while `n > 0`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases n,` | ✗ termination `fn r1_halve_down(n: u64)` |
| probe `r1_halve_down(n / 2);` | ✗ termination `r1_halve_down(n / 2);` |

Without the clause the error is "recursive function must have a decreases clause". The probe is a
second call outside the `if`, where `n == 0` is possible and `0 / 2 < 0` is false: "could not prove
termination".

### The recursive call's ensures is the induction hypothesis

**R2 · a recursive call** changes the **context** like any call: after `let h = f(m);` the verifier
knows `f`'s `ensures` at `m`, and nothing else about `h`. For a call to itself this is the
induction hypothesis: the `ensures`, assumed for the smaller argument. So the `ensures` must carry
every fact a caller needs, the recursive caller included. Placeholders: `halvings(n)`, how many
times `n` can be halved before it drops below `2`, and `r2_halvings(n: u64) -> (r: u64)`, which
returns `1 + h` for `h` the result at `n / 2`. The exec `1 + h` needs a bound on `h`, and the only
place it can come from is the extra `ensures` clause `r <= n`.

| Experiment | Verifier |
|---|---|
| off R2 `r <= n,` | ✗ overflow `1 + h` · ✘ `1 + h < 18446744073709551616` |
| probe `assert(h == halvings((n / 2) as nat));` | ✓ known |
| probe `assert(h <= n / 2);` | ✓ known |
| probe `assert(halvings(n as nat) == 1 + halvings((n / 2) as nat));` | ✓ known |
| probe `assert(h == halvings((n - 1) as nat));` | ✗ unknown |

The first two probes are the call's `ensures` at `n / 2`. The third is `halvings` unfolded one
level, which Verus does by itself; together they give the postcondition `r == halvings(n as nat)`.
The exec `n / 2` and the spec `(n as nat) / 2` agree with no help. The last probe shows the
hypothesis is only about the argument the call was made on.

### Worked combinations

**W1 · R1 + R2:** decide `odd_digits(n)` (every decimal digit of `n` is odd) with an exec fn whose
branches are the spec fn's branches, in the same order: `n < 10`, then the last digit `n % 10` and
a recursive call on `n / 10`. That call's `ensures` is `odd_digits` at `n / 10`, exactly what
`odd_digits(n)` unfolds to in that branch, and `&&` combines it with the digit test.

| Experiment | Verifier |
|---|---|
| off W1 `decreases n,` | ✗ termination `fn w1_odd_digits(n: u64) -> (r: bool)` |
| probe `fn w1_bad(n: u64) -> (r: bool) ensures r == odd_digits(n as nat), decreases n, { if n < 10 { n % 2 == 1 } else { w1_bad(n / 10) } }` | ✗ postcondition `r == odd_digits(n as nat)` · ✘ `odd_digits(old(n))` · ✘ `old(n) % 2 == 1` · ✘ `old(n) % 10 % 2 == 1` · ✘ `odd_digits(old(n) / 10)` |

`w1_bad` drops the digit test from the last branch: its branches no longer mirror the spec fn's.
The tree does not point at that branch. It expands only the spec fn's body and marks `✘` every
branch it cannot match to `r`: here all of them, the `n < 10` branch (which `w1_bad` left unchanged)
and the recursive part it kept (`odd_digits(old(n) / 10)`, "reached fuel limit for recursion")
included. In the exercise it can even mark the branch you dropped `✔` (without the `n == 1` branch
the tree shows `old(n) == 1 ==> true ✔` and `old(n) == 0 ==> false ✘`). So to find the faulty branch,
compare your branches with the spec fn's one by one, or add a probe per branch,
`assert(odd_digits(n as nat) == v);` before the value `v` the branch returns, and see which one
fails. Do not trust a single `✘`. The exercise has the same shape with four branches.

## Traps

- **`decreases` goes between the signature and the body,** i.e. on the line just below the frozen
  region (`// END SPEC`), before `{` (R1).
- **Keep the `n == 0` branch before the recursive one.** `0 % 3 == 0`, so without it `n == 0` reaches
  the call `check_pow3(0)`, which does not shrink: "could not prove termination" (R1).
- **Mirror the spec's branches exactly.** Dropping `n == 1` or `n % 3 != 0` gives "postcondition not
  satisfied": in that branch the returned value is not `is_pow3`'s (W1's `w1_bad`).
- **A caller knows only the `ensures`** (R2). Here `r == is_pow3(n as nat)` is all the recursion
  needs; a function that does arithmetic on its own result also needs a bound in the `ensures`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an exec fn that calls itself | `fn f(n: u64) -> (r: T) ensures … decreases n, { … f(n / 3) … }` | R1 |
| where `decreases` goes | between the `ensures` and `{`: below `// END SPEC` | R1 |
| a call that shrinks | `f(n / 3)` in a branch that knows `n > 0` | R1 |
| use the recursive result | `let h = f(n / 3);` then `h` satisfies `f`'s `ensures` at `n / 3` | R2 |
| a fact the recursion must keep (a bound) | add it to the `ensures` | R2 |
| decide a recursive spec predicate | the same branches as the spec fn, recursive call in the last | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
