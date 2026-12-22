# M275 · Bounded particle: no overflow over any number of steps: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is the function or functions **rn_…** there
(**Wn**: **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `i32`, `Vec` and
its view `v@`, `spec fn`, `proof fn`, arithmetic in spec code on `int`. **New here:** `>>` on signed
integers and `by (bit_vector)`; overflow goals proved from a range that every step keeps; mirroring at a
limit; a `&mut` struct with `old`/`final`; a state defined by recursion on a sequence of inputs
(`take`, `drop_last`, `=~=`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M275` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow | an exec `+`, `-` or `*` may leave its type's range | say what the shifted operand is (R1), or bound the operands (R2) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | for a clause about `next`: compare your code with the half (`.x` or `.v`) marked `✘` in the tree |
| precondition not satisfied | a `requires` of the called `fn` is not known at the call | in a loop: a missing invariant (R4, R5) |
| invariant not satisfied at end of loop body | invariant + body do not give the invariant for `i + 1` | unfold the recursive spec fn by one entry (R6) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the assert | check that the divisor is `2^k` for a shift by `k` (R1) |
| unsupported for bit-vector: expression conversion … Field … | a struct field stands inside a `by (bit_vector)` assert | copy the field into a variable first (W1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts only |

In the trees Verus writes `old(p)` as `mut_ref_current(old(p))`, `final(p)` as
`mut_ref_future(old(p))`, unnamed values as `tmp%`, and literals in decimal.

---

## Part 1 · `step`

Statement: one step of dt = 1/16 s for a particle between two walls. `wf` says `|x| <= ARENA` and
`|v| <= V_MAX`; `state()` is the pair (x, v) as `int`s. `next(s, a)` is the frozen step: the velocity
`v1 = v + a / 16`, cut to `±V_MAX`; the position `x1 = x + v1 / 16`; and if `x1` lies beyond a wall,
the mirror image of `x1` at that wall with the velocity `-v1`. `step` must move the particle exactly as
`next` says and keep `wf`. All its arithmetic is on `i32`, so each `+` and `-` must be shown to fit.

The guide's object is a heating pad with a temperature `t` in `±T_MAX`. In a tick the heater input `q`
adds `q / 8`, and the pad loses `t / 32`. `after(t, q)` is the temperature one tick later.

### Dividing by a power of two, rounding down

**R1 · `assert((q >> k) == q / 2^k) by (bit_vector);`** changes the **context**. `/` in spec code
rounds down, and so does exec `>>` on a signed integer. But the verifier gives `q >> 3` no arithmetic
meaning until this assert, which a separate solver for fixed-width integers proves for every `q`.
Exec `/` rounds toward zero: `-1 / 8` is `0` in exec code and `-1` in spec code, so it does not match
the spec for negative values. Placeholders: `q: i32`, `k = 3`, so `2^k = 8`.

| Experiment | Verifier |
|---|---|
| probe `let bad = q / 8; assert(bad == q as int / 8);` | ✗ unknown |
| probe `assert((q >> 3) == q / 8);` | ✗ unknown |
| off R1 `assert((q >> 3) == q / 8) by (bit_vector);` | ✗ postcondition `r == q as int / 8` |

### Sums that fit

**R2 · bounds on both operands** discharge the overflow goal that every exec `+`, `-`, `*` adds to the
**goal list**. The goal is checked at the operation, so cutting the result afterwards does not help: the
sum must already fit. Here both ranges together stay far below `2^31`. Placeholders: `t: i32` within
`±T_MAX`, a change `d: i32` within `±0x2000`.

| Experiment | Verifier |
|---|---|
| off R2 `-T_MAX <= t <= T_MAX,` | ✗ overflow `let u = t + d;` · ✘ `t + d < 2147483648` |
| off R2 `-0x2000 <= d <= 0x2000,` | ✗ overflow `let u = t + d;` · ✘ `t + d < 2147483648` |

### Mirroring at a limit

**R3 · mirroring** changes the **goal**: a point `y` beyond the end `100` goes to `200 - y`, and that
must lie in `0 ..= 100` again. The upper end follows from the branch condition `y > 100`. The lower end
needs `y <= 200`: the overshoot is at most the whole length. A bound on one move gives it.
Placeholders: a position `x` in `0 ..= 100`, a move `d >= 0`.

| Experiment | Verifier |
|---|---|
| off R3 `d <= 100,` | ✗ postcondition `0 <= r <= 100` |
| probe `assert(y <= 200);` | ✓ known |

In the exercise the same bound comes from `V_MAX`, and there are two limits.

### A range that every call keeps

**R4 · the same predicate about `old(h)` in `requires` and about `final(h)` in `ensures`** changes the
**goal list**: the function must show that `h` is in range again at its return. A caller knows about
`h` only what the `ensures` clauses say, so with this clause it can call again, any number of times. A
bound such as "`t` grew by at most 1 per call" would get worse with every call. Placeholders:
`h: &mut Pad`, `ok()` is `-T_MAX <= t <= T_MAX`.

| Experiment | Verifier |
|---|---|
| off R4 `final(h).ok(),` | ✗ precondition `old(h).ok()` · ✗ postcondition `final(h).ok()` |
| probe `assert(h.t >= old(h).t);` | ✓ known |
| probe `assert(h.t <= old(h).t + 1);` | ✗ unknown |

In the first row both errors are in the caller `r4_twice`. The last probe is true, but no `ensures`
clause of `r4_warm` says it.

### Worked combination

**W1 · R1 + R2 + R4:** one tick of the pad, exactly `after`. State both shifts, add, then cut. A
`by (bit_vector)` assert accepts variables but no struct field, hence `let t = h.t;`. Placeholders:
the pad `h`, an input `q: i32` within `±Q_MAX`.

| Experiment | Verifier |
|---|---|
| off W1 `assert((q >> 3) == q / 8) by (bit_vector);` | ✗ overflow `let u = t + (q >> 3) - (t >> 5);` · ✗ postcondition `final(h).t == after(old(h).t as int, q as int)` |
| off W1 `assert((t >> 5) == t / 32) by (bit_vector);` | ✗ overflow `let u = t + (q >> 3) - (t >> 5);` · ✗ postcondition `final(h).t == after(old(h).t as int, q as int)` |
| probe `assert(-T_MAX <= u <= T_MAX);` | ✗ unknown |

One missing shift fact costs both the range of the sum and its value. The exercise has two quantities:
the second one is computed from the first after its cut.

---

## Part 2 · `simulate`

Statement: do one `step` per entry of `acc`. `run(s, acc)` is the state after them, by recursion on the
sequence: with no entries it is `s`, otherwise it is one step with `acc.last()` after
`run(s, acc.drop_last())`. There is no bound on `acc.len()`: `wf` holds before every step, so no step
overflows, however many there are.

### Facts the loop body needs

**R5 · `forall|k: int| 0 <= k < qs.len() ==> lo <= qs[k] <= hi` as an invariant** changes the
**context** of the loop body. The function's `requires` are not known inside a loop, so a bound on the
entries is restated, although the loop never changes `qs`. Placeholders: `qs: &Vec<i32>`, and
`r5_double`, which needs its argument within `±1000`.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|k: int\| 0 <= k < qs.len() ==> -1000 <= #[trigger] qs[k] <= 1000,` | ✗ precondition `-1000 <= q <= 1000` |
| probe `assert(r <= 2000);` | ✓ known |

### One more input

**R6 · `assert(s.take(k + 1).drop_last() =~= s.take(k));`** changes the **context**. `s.take(k)` is the
sequence of the first `k` entries of `s`. A recursive spec fn that peels off the last entry unfolds
`temp(t0, s.take(k + 1))` to one tick after `temp(t0, s.take(k + 1).drop_last())`. The verifier knows
that the last entry is `s[k]`. It does not see that the rest is `s.take(k)`: `=~=` makes it compare the
two sequences entry by entry. In the same way `s.take(s.len() as int) =~= s` turns "all the first
entries" into `s`. Placeholders: `qs: Seq<i32>`, `0 <= k < qs.len()`, a start temperature `t0`.

| Experiment | Verifier |
|---|---|
| probe `assert(qs.take(k + 1).last() == qs[k]);` | ✓ known |
| off R6 `assert(qs.take(k + 1).drop_last() =~= qs.take(k));` | ✗ postcondition `temp(t0, qs.take(k + 1)) == after(temp(t0, qs.take(k)), qs[k] as int)` |
| off R6 `assert(qs.take(qs.len() as int) =~= qs);` | ✗ postcondition `temp(t0, qs.take(qs.len() as int)) == temp(t0, qs)` |

### Worked combination

**W2 · W1 + R5 + R6 in a loop:** the pad's temperature after a whole trace of inputs. Three invariants:
the inputs are in range, the pad is `ok`, and its temperature is the spec's after the first `i` inputs.
Placeholders: `h: &mut Pad`, `qs: &Vec<i32>`.

| Experiment | Verifier |
|---|---|
| off W2 `forall\|k: int\| 0 <= k < qs.len() ==> -Q_MAX <= #[trigger] qs[k] <= Q_MAX,` | ✗ precondition `-Q_MAX <= q <= Q_MAX` |
| off W2 `h.ok(),` | ✗ precondition `old(h).ok()` |
| off W2 `h.t == temp(old(h).t as int, qs@.take(i as int)),` | ✗ postcondition `final(h).t == temp(old(h).t as int, qs@)` |
| off W2 `assert(qs@.take(i + 1).drop_last() =~= qs@.take(i as int));` | ✗ invariant maintained `h.t == temp(old(h).t as int, qs@.take(i as int))` |
| probe `assert(h.t == temp(old(h).t as int, qs@.take(i + 1)));` | ✓ known |
| probe `assert(h.t == temp(old(h).t as int, qs@));` | ✗ unknown |
| off W2 `assert(qs@.take(qs.len() as int) =~= qs@);` | ✗ postcondition `final(h).t == temp(old(h).t as int, qs@)` |

## Traps

- **Exec `/ 16` is not the spec's `/ 16`** on a negative number. The code then has no overflow error,
  only "postcondition not satisfied" on the clause about `next` (R1).
- **The overflow error on `p.v + (a >> 4)` is about the shift.** The sum does fit, but the verifier
  knows nothing about `a >> 4` before the `bit_vector` assert (R1).
- **No fields in a `by (bit_vector)` assert.** With `p.v` inside it Verus stops with "unsupported for
  bit-vector". Use the variable that holds the value (W1).
- **The position uses the new velocity**, after the cut. With the old one, the clause about `next` fails.
- **Mirror, do not stop at the wall**: the particle ends at `2 * ARENA - x1`, not at `ARENA`, and its
  velocity changes sign.
- **`requires` are forgotten inside loops** (R5). `p` is changed by the loop, so `p.wf()` must be an
  invariant too (R4).
- **`take` needs an `int`.** `i + 1` is already an `int` in spec code, but a bare `i` is a `usize`:
  write `acc@.take(i as int)`.
- **`old(p)` in an invariant is `p` at the start of `simulate`**, not at the start of the pass.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| divide a signed integer by 8, rounding down | `assert((q >> 3) == q / 8) by (bit_vector);` then `q >> 3` | R1 |
| the same for a struct field | `let t = h.t;` first, then R1 with `t` | W1 |
| a sum that cannot overflow | a range for each operand before the `+` | R2 |
| cut to a range | `if u < -M { -M } else if u > M { M } else { u }` | R2 |
| mirror at the upper end `M` | `2 * M - y` when `y > M` | R3 |
| the struct before / after a `&mut` call | `old(h)` / `final(h)` in `ensures` | R4 |
| safe for any number of calls | `requires old(h).ok()`, `ensures final(h).ok()` | R4 |
| a range of all entries inside a loop | `invariant forall\|k: int\| 0 <= k < qs.len() ==> lo <= #[trigger] qs[k] <= hi` | R5 |
| the first `k` entries | `s.take(k)` | R6 |
| unfold a last-entry spec fn by one entry | `assert(s.take(k + 1).drop_last() =~= s.take(k));` | R6 |
| all the first entries are the whole sequence | `assert(s.take(s.len() as int) =~= s);` | R6 |
| the state after `i` inputs | `invariant h.t == temp(old(h).t as int, qs@.take(i as int))` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
