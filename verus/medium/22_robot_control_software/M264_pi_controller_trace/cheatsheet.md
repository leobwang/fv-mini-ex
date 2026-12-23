# M264 · Fixed-point PI controller over a trace: saturation, slew and anti-windup: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is the function or functions **rn_…** there
(**Wn**: **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `i16`/`i32`/`i64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`, arithmetic in spec code on `int`. **New here:** the
overflow goal of a product of two variables; signed division in fixed point; an opaque spec fn and
`reveal`; `&mut self` with `old`/`final`; a state defined by recursion on the step number; a lemma
about the spec used in exec code; a fact about neighbouring entries of a `Vec`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M264` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | for a clause about `next`: `reveal` (R3), then compare your code with the half (`.integ` or `.u`) marked `✘` |
| possible arithmetic underflow/overflow | an exec `+`, `-` or `*` may leave its type's range | bound the product (R1), or state the range in the helper's `ensures` (R1) |
| assertion failed (on a `by (nonlinear_arith)` assert) | the listed `requires` and the type ranges do not give the claim | list the range of the gain after `requires` (R1) |
| precondition not satisfied | a `requires` of the called `fn` or lemma is not known at the call | `wf` in the invariant (W2) |
| invariant not satisfied at end of loop body | invariant + body do not give the invariant for `i + 1` | the unchanged gains (R4, W2), or a fact about `next` that its name alone does not give (R5) |
| The Verus types 'nat' and 'int' can only be used in ghost code | a lemma call or a spec expression stands in exec code | wrap it in `proof { … }` (R5) |
| note: function body check: not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus listed only the first failures of that function body | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts only |

In the trees Verus writes `old(self)` as `mut_ref_current(old(self))` and `final(self)` as
`mut_ref_future(old(self))`, a cast as `clip(i64, …)`, unnamed values as `tmp%`, and literals in
decimal. After a failed clause Verus assumes it and goes on, so a clause that has its own error can
still show `✔` in the tree of an earlier one.

---

## Part 1 · `step`

Statement: one control step of a PI controller with run-time gains, in Q16.16. The struct `Pi` holds
the gains `kp`, `ki`, the integral `integ` and the last output `u_prev`; `wf` gives their ranges, and
`state()` is the pair (integral, last output) as `int`s. `next(kp, ki, s, err)` is the frozen step.
It computes `raw = q_mul(kp, err) + s.integ`, limits `raw` to
`max(-U_MAX, s.u - SLEW) ..= min(U_MAX, s.u + SLEW)` to get `u`, and then either keeps the integral
(anti-windup: no adding while the output is limited and the error pushes further) or adds
`q_mul(ki, err)` and limits it to `±I_MAX`. `step` must move the state exactly
as `next` says, return the new output, keep both gains, and keep `wf`.

The guide's object is a water tank with a `gain` and a `level` in `0 ..= 0x4000`. Each tick a valve
opening `x` changes the level by `gain * x`, rescaled from Q8.8. `after(gain, level, x)` is the level
one tick later.

### Fixed-point products

**R1 · `assert(lo <= a * b <= hi) by (nonlinear_arith) requires …;`** changes the **context**. The
solver does not multiply bounds, so `a as i64 * b as i64` has an overflow goal it cannot prove, even
though both factors are small. The assert proves both bounds first. It sees only the facts listed after
`requires` and the type range of each machine integer in the claim, so the range of `b: i16` need not
be listed, and the range of `a` must be. A caller of the function sees only its `ensures`: it can add
to the result only if the range is stated there too. Placeholders: a gain `a: i32` in `0 ..= 0x400`, a
factor `b: i16`.

| Experiment | Verifier |
|---|---|
| off R1 `-0x200_0000 <= r <= 0x200_0000,` | ✗ overflow `5 + r1_product(a, b)` |
| probe `let bad = a as i64 * b as i64;` | ✗ overflow `let bad = a as i64 * b as i64;` · ✘ `clip(i64, a) * clip(i64, b) < 9223372036854775808` |
| probe `assert(a * b <= 0x200_0000);` | ✗ unknown |
| off R1 `assert(-0x200_0000 <= a * b <= 0x200_0000) by (nonlinear_arith) requires 0 <= a <= 0x400;` | ✗ postcondition `-0x200_0000 <= r <= 0x200_0000` · ✗ overflow `a as i64 * b as i64` |

To choose the literals, multiply the largest sizes: `0x400 * 0x8000 = 0x200_0000`. For the exercise
use the widths of its gain and error.

**R2 · exec `/` on a signed integer** rounds toward zero, while `/` in spec code rounds down. A spec fn
that splits on the sign, like the guide's `q8` or the exercise's `tdiv`, says "toward zero" in spec
terms, and the exec quotient by a positive literal equals it with no proof step. So this entry has
probes only. `>> 8` has no arithmetic meaning for the verifier on signed values. Placeholders:
`p: i64`, the result `r`.

| Experiment | Verifier |
|---|---|
| probe `assert(-3i64 / 2i64 == -2);` | ✓ known |
| probe `assert(r == p as int / 0x100);` | ✗ unknown |
| probe `let s = p >> 8; assert(s == p as int / 0x100);` | ✗ unknown |

The first probe is spec code: there `-3 / 2` is `-2`. The same division in exec code gives `-1`.

### The spec of the step

**R3 · `reveal(f);`** changes the **context**. `#[verifier::opaque]` on a spec fn hides its body, so
`f(…)` is only a name: two calls with equal arguments are equal, and nothing else is known. `reveal(f)`
makes the body known from that line on, for the rest of the function. A `proof { … }` or plain `{ … }`
block around it does not end it, so in exec code `proof { reveal(f); }` serves all the lines below.
Inside an `assert(…) by { … }` it is known only there. After an `if` it is known only when every branch
revealed `f`. The body of a later loop needs its own `reveal`, except in a fn with
`#[verifier::loop_isolation(false)]`. Opacity keeps a large definition out of the proofs that only pass
its name around. Placeholders: `after(gain, level, x)`.

| Experiment | Verifier |
|---|---|
| probe `assert(after(gain, level, x) >= 0);` | ✗ unknown |
| off R3 `reveal(after);` | ✗ postcondition `0 <= after(gain, level, x) <= 0x4000` |

**R4 · `&mut self` with `old(self)` and `final(self)`** changes the **goal list**: every `ensures`
clause about `final(self)`, the struct at the return, is a goal, with `old(self)` for the struct at the
start. A caller knows only these clauses about the new struct. A field that the method never touches
still needs a clause "unchanged", or the caller loses it. Placeholders: the tank, `d` units spilled.

| Experiment | Verifier |
|---|---|
| off R4 `final(self).gain == old(self).gain,` | ✗ precondition `old(self).ok()` · ✗ postcondition `final(self).gain == old(self).gain` |
| off R4 `self.level = self.level - d;` | ✗ postcondition `final(self).level == old(self).level - d` |
| probe `assert(a == old(self).level - 1 && b == a - 1);` | ✓ known |

In the first row both errors are in the caller `r4_twice`: after its first call the gain is unknown, so
the second call's `requires` and the caller's own "unchanged" clause fail.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** one tick of the tank, exactly the opaque `after`. Reveal it, compute the
unlimited level in `i64`, limit it, and only then narrow it to `i32`. Placeholders: the tank, an
opening `x: i16`.

| Experiment | Verifier |
|---|---|
| off W1 `proof { reveal(after); }` | ✗ postcondition `final(self).level == after(old(self).gain, old(self).level as int, x)` |
| probe `assert(l as i16 == l);` | ✗ unknown |

The probe shows why the order matters: a narrowing cast keeps a value only when it is known to fit.
In the exercise there are two products and two limited results, and the second depends on whether the
first was limited.

---

## Part 2 · `run`

Statement: do one `step` per entry of `errs` and return all outputs. `state_at(p, errs, k)` is the
state after `k` steps from controller `p`, defined by recursion on `k`. Output `out[k]` is the output
in the state after `k + 1` steps, and the final state is the one after `errs.len()` steps. The gains
and `wf` are kept, so `run` can be called again on the next batch of errors. `limits_ok(u0, out)` says
what the motor sees: every output within `±U_MAX`, the first within `SLEW` of `u0`, and every later
output within `SLEW` of the one before it.

### Facts about the spec

**R5 · a lemma about a spec fn, called from exec code** changes the **context**. When an exec fn
returns exactly `after(…)`, its result has every property that `after` has. Prove the property once, in
a `proof fn` that reveals the body, and call the lemma at the arguments in use, inside
`proof { … }`. The lemma's `requires` hold what the property needs, and they are goals at the call.
Placeholders: `r5_opening_fills`, "an open inlet never lowers the level".

| Experiment | Verifier |
|---|---|
| off R5 `level <= 0x4000,` | ✗ postcondition `after(gain, level, x) >= level` |
| probe `assert(l >= t.level);` | ✗ unknown |
| off R5 `proof { r5_opening_fills(t.gain, t.level as int, x); }` | ✗ assertion `assert(l >= t.level);` |

In the first row the property is false: a tank that starts above the rim drops to `0x4000`.

### The outputs so far

**R6 · a fact about neighbouring entries**, `forall|j, k| 0 <= j && k == j + 1 && k < n ==> …`, changes
the **goal list**. The two reads `w[k]` and `w[j]` together are the trigger, so the fact is used only
when both entries appear. A push adds one new pair, (`w[i - 1]`, `w[i]`). The verifier therefore needs
to know how the last entry is related to the value that is pushed. In the guide the invariant says it
directly. Placeholders: running totals `w: Vec<u64>` of bytes, the current total `top`.

| Experiment | Verifier |
|---|---|
| off R6 `i > 0 ==> w@.last() == top,` | ✗ invariant maintained `#[trigger] w[k] - #[trigger] w[j] <= 0xFF` |
| off R6 `forall\|j: int, k: int\| 0 <= j && k == j + 1 && k < i ==> #[trigger] w[k] - #[trigger] w[j] <= 0xFF,` | ✗ postcondition `#[trigger] w[k] - #[trigger] w[j] <= 0xFF` |

The length invariant `w.len() == i` says where the next push lands: at index `i`.

### Worked combination

**W2 · W1 in a loop:** the tank's level after a whole trace of openings. Three invariants: the tank is
valid, its gain has not changed, and its level is the spec's level after `i` ticks. One pass turns the
level after `i` ticks into the level after `i + 1`, and `level_at(t, xs, i + 1)` unfolds one step by
itself. Placeholders: `xs: &Vec<i16>`, `level_at(t, xs, k)`.

| Experiment | Verifier |
|---|---|
| off W2 `self.ok(),` | ✗ precondition `old(self).ok()` |
| off W2 `self.gain == old(self).gain,` | ✗ invariant maintained `self.level == level_at(*old(self), xs@, i as int)` |
| off W2 `self.level == level_at(*old(self), xs@, i as int),` | ✗ postcondition `final(self).level == level_at(*old(self), xs@, xs.len() as int)` |
| probe `assert(self.level == level_at(*old(self), xs@, i + 1));` | ✓ known |
| probe `assert(self.level == level_at(*self, xs@, i + 1));` | ✗ unknown |

The gain line matters because `level_at` uses the starting tank's gain, and `w1_tick` uses the current
one. The last probe starts the trace from the wrong tank: `*self` is the tank now, `*old(self)` the one
passed in.

The exercise's loop also collects the outputs (R6) and must show that they respect the limits, which
takes a fact in the style of R5.

## Traps

- **Both bounds, both times.** An upper bound alone on `k * e` leaves the overflow error, because the
  error can be negative (R1). The rescaled result needs its range in the helper's `ensures` as well.
- **`>> 16` is not `/ 0x1_0000`.** On a negative product a shift rounds down, and Verus gives it no
  arithmetic value: "postcondition not satisfied" on the helper's clauses (R2).
- **Narrow last.** `raw` can be about `2^35`. `raw as i32` before the limits has an unknown value. That
  is no overflow error but "postcondition not satisfied", with `✘` on both halves (on `.u` only, if the
  anti-windup test still uses the `i64` value). A missing `reveal` gives the same tree. The difference is
  the note "value may be out of range of the target type", which points to the cast (W1).
- **The output uses the old integral.** Update `integ` after `raw` and `u` are computed.
- **"Limited" includes the slew limit.** The anti-windup test compares `raw` with the `u` you computed.
  Testing `raw` against `U_MAX` misses the steps limited only by `SLEW`.
- **The two limits can be applied in either form** (slew first, then `±U_MAX`, or one combined range)
  only because `wf` says `|u_prev| <= U_MAX`. The same fact makes "u moves by at most `SLEW`" true.
- **A fact about `next` speaks about the state before the step.** After `self.step(…)`, `self.state()`
  is the new state.
- **In spec code `errs[i]` with `i: usize` is an error** (E0308): write `errs[i as int]`. Exec code uses
  `errs[i]`.
- **`*old(self)` is the controller passed to `run`**, not the one at the start of this pass.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| bound a product of two variables | `assert(-K <= a * b <= K) by (nonlinear_arith) requires 0 <= a <= A;` | R1 |
| let callers add to a result | a two-sided literal range in the helper's `ensures` | R1 |
| multiply an `i32` by an `i16` without overflow | bound the product, then `a as i64 * b as i64` | R1 |
| rescale, rounding toward zero | exec `p / 0x100`; no proof needed | R2 |
| open an opaque spec fn | `reveal(f);`, in exec code `proof { reveal(f); }` | R3 |
| the struct before / after a `&mut self` method | `old(self)` / `final(self)`; as a value `*old(self)` | R4 |
| a field that stays the same | `final(self).gain == old(self).gain` | R4 |
| a property of an exact result | prove it for the spec fn, then `proof { lemma(args); }` | R5 |
| neighbouring entries | `forall\|j: int, k: int\| 0 <= j && k == j + 1 && k < n ==> … #[trigger] w[k] … #[trigger] w[j] …` | R6 |
| limit, then narrow | `if l < lo { lo } else if l > hi { hi } else { l as i32 }` | W1 |
| a state after `i` steps | `invariant self.level == level_at(*old(self), xs@, i as int)` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
