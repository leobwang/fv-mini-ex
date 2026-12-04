# M137 · Booth radix-2 signed multiplier: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, structs, `if`/`else` in
proofs, and induction by a `proof fn` that calls itself on a smaller argument (M132, R1).
**New here:** a lemma about a datapath after k cycles, with one clause per field; a positivity
lemma that a library lemma's `requires` needs; calling a vstd lemma by its full path;
`nonlinear_arith` over `let` names; stating a factor's value inside a product; `by (compute)`.

**The model (this topic's convention).** A datapath is a frozen state struct with a frozen
`cycle(s)` (one clock cycle), `run(s, k)` (k cycles, defined from `run(s, k - 1)`) and
`init(..)`. Theorems are about `run(init(..), N)` for a fixed N. Here the state is `Booth`: the
operand registers `x`, `y` (32-bit words, read as two's complement by `signed`), the accumulator
`acc` (an `int`), the step counter `i` and `prev`, the bit of `y` scanned in the previous cycle.
`bit(y, i)` is bit `i` of `y`, `(y / 2^i) % 2 == 1`. Cycle `i` adds the **Booth digit**
`b2n(prev) - b2n(bit(y, i))` (one of -1, 0, +1) times `signed(x) * 2^i`. A run of 1s in `y` costs
one subtraction at its low end and one addition above its high end, which is why Booth's recoding
was used to save adder steps. The digits telescope: after k cycles they add up to the low k bits of
`y`, less the weight of the last bit scanned, which the next digit pays back. After 32 cycles the
bit not yet paid back is bit 31, the sign bit, with weight 2^32, and the low 32 bits less that
weight are exactly `signed(y)`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M137` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing fact: the induction call (R1), a factor's value (R5), a computed value (R6) |
| precondition not satisfied, at a lemma call, with the tree `0 < tmp%` | an argument of the lemma is not known to be positive, as its `requires` asks (`tmp%` is that argument) | call the positivity lemma on it first (R2, R3) |
| requires not satisfied (on a `requires` line of a `nonlinear_arith` assert) | that fact is not known where the assert stands | the call that supplies it: the induction hypothesis, or the step lemma |
| assertion failed, on `assert(F) by (nonlinear_arith)` | the solver could not prove `F` from its `requires` alone | add the facts `F` depends on to its `requires`, over `let` names (R4) |
| postcondition not satisfied on a field clause (`x`, `y`, `i` or `prev`), with requires not satisfied on the `nonlinear_arith` assert | nothing is known about the state one cycle earlier | the induction call on `(k - 1) as nat` (R1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `e as nat` as `clip(nat, e)`, and `old(k)` for a parameter `k` (a proof
fn's parameters never change, so `old(k)` is just `k`).

---

## Part 1 · `booth_correct`

Statement: for all 32-bit words `x`, `y`, the accumulator of the Booth datapath after 32 cycles from
`init(x, y)` is `signed(x) * signed(y)`.

### A fact about every cycle count

**R1 · a lemma about `bumps(Clamp { lim, i: 0, c: 0 }, k)` for every `k`**, by induction on `k`, changes the **goal
list**: one `ensures` clause per fact, and the call on `(k - 1) as nat` makes all of them known for
the state one cycle earlier. The last cycle reads some fields of that state (here `bump` reads
`s.lim` and `s.i`), so the lemma must also say what those fields are after k cycles: the unchanged
ones are unchanged, and the counter is `k`. Without those clauses the hypothesis says nothing about
what the last cycle reads. Placeholders: the guide's clamped counter `Clamp { lim, i, c }`, where
`bump` adds 1 to `c` while `i < lim`, and `bumps(s, k)`.

| Experiment | Verifier |
|---|---|
| off R1 `bumps(Clamp { lim, i: 0, c: 0 }, k).lim == lim,` | ✗ postcondition `bumps(Clamp { lim, i: 0, c: 0 }, k).c == if k < lim { k } else { lim },` · ✘ `bumps(Clamp { lim: old(lim), i: 0, c: 0 }, old(k)).c == if old(k) < old(lim) { old(k) } else { old(lim) }` |
| off R1 `bumps(Clamp { lim, i: 0, c: 0 }, k).i == k,` | ✗ postcondition `bumps(Clamp { lim, i: 0, c: 0 }, k).c == if k < lim { k } else { lim },` · ✘ `bumps(Clamp { lim: old(lim), i: 0, c: 0 }, old(k)).c == if old(k) < old(lim) { old(k) } else { old(lim) }` |
| off R1 `r1_clamp(lim, (k - 1) as nat);` | ✗ postcondition `bumps(Clamp { lim, i: 0, c: 0 }, k).lim == lim,` · ✗ postcondition `bumps(Clamp { lim, i: 0, c: 0 }, k).c == if k < lim { k } else { lim },` · ✘ `bumps(Clamp { lim: old(lim), i: 0, c: 0 }, old(k)).lim == old(lim)` · ✘ `bumps(Clamp { lim: old(lim), i: 0, c: 0 }, old(k)).i == old(k)` |

The `run` of the exercise unfolds one level by itself where `k > 0` (`run(s, k)` is
`cycle(run(s, k - 1))`), so no step is needed to unfold it: the clauses are what matter.

### A positive power

**R2 · `pow10(n) > 0` by induction.** A recursive spec fn unfolds one level by itself, so
`pow10(n) == 10 * pow10(n - 1)` is known for `n > 0`, but `pow10(n - 1) > 0` is not: the level below
stays unknown. A lemma by induction supplies the fact for every `n`. Placeholders: the guide's
`pow10(n)` = 10^n, defined like `pow2`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow10(n) > 0);` | ✗ unknown |
| off R2 `r2_pow10_pos((n - 1) as nat);` | ✗ postcondition `pow10(n) > 0` |

The probe sits before the call: there the hypothesis is not known yet.

### A library lemma about `%`

**R3 · `vstd::arithmetic::div_mod::lemma_mod_breakdown(x, a, b);`** changes the **context**:
afterwards `x % (a * b) == a * ((x / a) % b) + x % a` is known. Read with `a` = 10^i and `b` = 10:
the low i + 1 digits of `x` are digit i, weighted 10^i, plus the low i digits. The full path needs
no `use` line. Its `requires` (`0 <= x`, `0 < a`, `0 < b`) are goals at the call, so `a = pow10(i)`
needs R2 first. Placeholders: the guide's `digit(t, i) = (t / pow10(i)) % 10`, `t i: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `r2_pow10_pos(i);` | ✗ precondition `lemma_mod_breakdown(t as int, pow10(i) as int, 10)` · ✘ `0 < tmp%` |
| off R3 `vstd::arithmetic::div_mod::lemma_mod_breakdown(t as int, pow10(i) as int, 10);` | ✗ postcondition `t % (pow10(i) * 10) == pow10(i) * digit(t, i) + t % pow10(i)` |

### Regrouping products

**R4 · `assert(F) by (nonlinear_arith) requires A1, A2;`** changes the **goal**: `F` is proved from
the listed facts alone, by a solver that regroups products. The ordinary solver does not:
`u * d * p` is `(u * d) * p`, and it does not see that as `u * (d * p)`. The solver behind
`nonlinear_arith` sees a `let` name as a plain unknown, not as its definition. So name every part
first (`let d = digit(w, m); let p = pow10(m); let lo = w % pow10(m);`) and state `F` and the
`requires` over the names: `F` becomes an identity between products of unknowns. With the parts
written out, the solver also tries to reason about their `/` and `%`, and gives up (first probe).
Without the `requires`, it does not know how `t` relates to the names (second probe).
Placeholders: `u t: int`, `w m: nat`, with `t == u * (w % pow10(m))`.

| Experiment | Verifier |
|---|---|
| probe `assert(t + u * digit(w, m) * pow10(m) == u * (pow10(m) * digit(w, m) + w % pow10(m))) by (nonlinear_arith) requires t == u * (w % pow10(m));` | ✗ unknown |
| probe `assert(t + u * d * p == u * (p * d + lo)) by (nonlinear_arith);` | ✗ unknown |
| off R4 `assert(t + u * d * p == u * (p * d + lo)) by (nonlinear_arith) requires t == u * lo;` | ✗ postcondition `t + u * digit(w, m) * pow10(m) == u * (pow10(m) * digit(w, m) + w % pow10(m))` |

### A factor's value

**R5 · `assert(e == v);` for a factor `e` of a product** changes the **context**. With `n == 0` the
factor `w % pow10(n) + pow10(n)` is provably 1, and each of its parts is known (the probes). The
verifier still does not evaluate the factor inside `u * (…)` by itself. Asserting the whole
factor's value, written exactly as it appears in the product, puts it where the arithmetic uses it
(M132's R5 did this for a single factor). Placeholders: `u: int`, `w n: nat` with `n == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow10(n) == 1);` | ✓ known |
| probe `assert(w % pow10(n) == 0);` | ✓ known |
| off R5 `assert(w % pow10(n) + pow10(n) == 1);` | ✗ postcondition `u * (w % pow10(n) + pow10(n)) == u` |

### A closed value

**R6 · `assert(F) by (compute);`** changes the **goal**: Verus's interpreter evaluates `F` first,
unfolding `pow10(5)` all the way down, and the solver proves what is left. Afterwards `F` is known.
Without it `pow10(5)` unfolds one level only, to `10 * pow10(4)`. Placeholders: `w: u16`, so
`w < 2^16 < 10^5`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow10(5) == 100000);` | ✗ unknown |
| off R6 `assert(pow10(5) == 100000) by (compute);` | ✗ postcondition `(w as nat) % pow10(5) == w` |

Once the divisor is a known literal, `x % 10^5 == x` for `x < 10^5` needs nothing more.

### Worked combinations

**W1 · R2 + R3:** the low i + 1 digits of `t` are digit i times 10^i plus the low i digits. The
lemma's `x % (a * b)` matches `t % pow10(i + 1)` by itself, since `pow10(i + 1)` unfolds to
`10 * pow10(i)`. Write the product in the lemma's order, `pow10(i) * digit(t, i)`: see Traps.

| Experiment | Verifier |
|---|---|
| off W1 `r2_pow10_pos(i);` | ✗ precondition `lemma_mod_breakdown(t as int, pow10(i) as int, 10)` · ✘ `0 < tmp%` |
| off W1 `vstd::arithmetic::div_mod::lemma_mod_breakdown(t as int, pow10(i) as int, 10);` | ✗ postcondition `t % pow10(i + 1) == pow10(i) * digit(t, i) + t % pow10(i)` |

**W2 · R1 + R4 + R5 with W1:** a decimal shift-and-add machine (`tick` adds `u * digit(w, i) *
10^i` to `t`) holds `u` times the low k digits of `w` after k ticks. One clause per field (R1).
Base first: the factor `w % pow10(k)` is 0 inside the product (R5). Step: the hypothesis for
`(k - 1) as nat`, W1 for digit k - 1, then `let` names and one `nonlinear_arith` assert whose
`requires` restate the hypothesis and W1 over the names (R4).

| Experiment | Verifier |
|---|---|
| off W2 `assert(w % pow10(k) == 0);` | ✗ postcondition `ticks(start(u, w), k).t == u * (w % pow10(k))` · ✘ `ticks(start(old(u), old(w)), old(k)).t == old(u) * (old(w) % pow10(old(k)))` |
| off W2 `assert(s.t + u * d * p == u * lo2) by (nonlinear_arith) requires s.t == u * lo, lo2 == p * d + lo;` | ✗ postcondition `ticks(start(u, w), k).t == u * (w % pow10(k))` · ✘ `ticks(start(old(u), old(w)), old(k)).t == old(u) * (old(w) % pow10(old(k)))` |

Without the W1 call, the `nonlinear_arith` assert reports "requires not satisfied" on its
`requires` line. Without the hypothesis call it reports that too, and a field clause fails as a
postcondition. Those two lines are not toggles here, because the cheatsheet's rows cannot record
"requires not satisfied".

The exercise is W2 in base 2 with one more field, `prev`, whose weight appears in the `acc`
clause, and R6 at the end to read the clause at k = 32.

## Traps

- **`y % pow2(k)` does not typecheck**: `y` is a `u32` and `pow2(k)` a `nat` ("mismatched types …
  expected `u32`, found `nat`"). Write `(y as nat) % pow2(k)`.
- **Every field the cycle reads needs a clause** (R1). The `prev` clause is the subtle one: without
  it `booth_inv` still verifies, since its `acc` clause holds either way, but `booth_correct` fails,
  because at k = 32 nothing says `prev` is bit 31.
- **The lemma's product order is the safe one.** On the guide's decimal version (W1) the order
  matters: `t % pow10(i) + digit(t, i) * pow10(i)` after the two calls fails, and so does
  `digit(t, i) * pow10(i) + t % pow10(i)`; `pow10(i) * digit(t, i) + …` verifies. (The other order
  also verifies once `assert(digit(t, i) * pow10(i) == pow10(i) * digit(t, i));` is added.) On the
  exercise's binary step lemma all four orders verify, so there it does not matter.
- **Keep the step lemma's body to the two calls.** Measured in one scratch layout (the lemma stated
  with `k` and `m = (k - 1) as nat`): adding the true `assert(pow2(k) == pow2(m) * 2);` after the
  calls made it fail. If it fails after you added lines, delete them first.
- **`nonlinear_arith` sees neither the hypothesis nor the step lemma** unless they are in its
  `requires`. Restate them over the `let` names (R4); the facts are checked where the assert stands,
  where the names have their values.
- **The base case needs the factor's value** (R5): `acc` is 0, but `signed(x) * (…)` is not
  evaluated to 0 until you assert the second factor, as written in the clause, is 0.
- **Compute the right power** (R6): `pow2(31)` by compute turns bit 31 into `y >= 2^31`, and
  `pow2(32)` then unfolds by itself to `2 * pow2(31)`, which turns the low 32 bits into `y`. The
  other way round does not work: with `pow2(32)` computed alone, `booth_correct` still fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about a machine after `k` steps | a proof fn with `decreases k`, the call on `(k - 1) as nat`, one `ensures` clause per fact | R1 |
| the fields the step reads | clauses such as `bumps(s0, k).lim == lim`, `bumps(s0, k).i == k` | R1 |
| a recursive power is positive | `if n > 0 { pow10_pos((n - 1) as nat); }` with `ensures pow10(n) > 0` | R2 |
| split off digit `i` | `vstd::arithmetic::div_mod::lemma_mod_breakdown(t as int, pow10(i) as int, 10);` | R3 |
| regroup products | `let d = …; let p = …;` then `assert(F) by (nonlinear_arith) requires t == u * lo;` | R4 |
| a factor's value inside a product | `assert(w % pow10(n) + pow10(n) == 1);` | R5 |
| a closed value of a recursive spec fn | `assert(pow10(5) == 100000) by (compute);` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
