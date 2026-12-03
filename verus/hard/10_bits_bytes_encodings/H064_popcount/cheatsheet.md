# H064 · Popcount (Kernighan): cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `u64`, `spec fn`, `proof fn`, recursive spec fns with `decreases`, lemma calls.
**New here:** `sub(y, 1)` (fixed-width subtraction in spec code), `assert(…) by (bit_vector)` and
what it can see, `/ 2` and `% 2` as bit operations, induction on `x / 2`, lemma calls inside exec
code (`proof { … }`), the clear-the-lowest-bit loop.

Words used below: the **popcount** of `x` is the number of 1 bits in its binary form; the **lowest
set bit** is the rightmost 1 bit. `x & (x - 1)` clears exactly that bit (`x - 1` turns the lowest 1
into 0 and the 0s below it into 1s, and `&` with `x` keeps only the bits both have).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H064` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the lemma call (R5) or bit fact (R2) that supplies the missing fact |
| bitvector assertion not satisfied | the `by (bit_vector)` assert is false for some 64-bit words, given only its own `requires` | add the facts it needs to its `requires` (R2) |
| mismatched types … expected `u64`, found `int` (on `y & (y - 1)` in spec code) | spec `y - 1` is an `int`, and `&` takes two `u64` | write `sub(y, 1)` (R1) |
| assert_by_compute exceeded maximum recursion depth (inside `by (bit_vector)`) | a spec fn call inside a bit_vector assert; bit_vector does not unfold spec fns | state the bit fact without spec fns, then use it outside (R2, R3) |
| possible arithmetic underflow/overflow | an exec `+ -` may leave `u64`; for `y - 1`: `y` may be 0 | a guard `y != 0` (R1), or a bound in the invariant (W2) |
| decreases not satisfied at end of loop | the loop's `decreases y` is not shown to shrink | a bit_vector assert that the new `y` is smaller (R6) |
| could not prove termination (at a recursive call) | the recursive call's argument is not smaller | recurse on `x / 2`, not `x` (R4) |
| recursive function must have a decreases clause / loop must have a decreases clause | the `decreases` line is missing | add `decreases x` (lemma) or `decreases y` (loop) |
| invariant not satisfied before loop | the invariant is false at the start; a fact from before the loop may be missing | call the lemma that gives it before the loop (R5) |
| invariant not satisfied at end of loop body | invariant + guard, then the body, do not give the invariant again | a lemma call in the body (R5) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `sub(y, 1)` as `clip(u64, y - 1)`, and a parameter `y` as `old(y)`.

---

## Part 1 · `lemma_kernighan`

Statement: for `y != 0`, `popcount(y & sub(y, 1)) + 1 == popcount(y)`: clearing the lowest set bit
lowers the popcount by one. `popcount(x)` is defined by peeling the lowest bit: `(x % 2)` plus the
popcount of `x / 2`.

### Fixed-width arithmetic in spec code

**R1 · `sub(y, 1)`** changes the **goal**: it is `y - 1` computed in `u64`, so it wraps around
(`sub(0, 1)` is `2^64 - 1`) and stays a `u64` that `&` accepts. Plain `y - 1` in spec code is an
`int`. In exec code `y - 1` is a `u64` with an **underflow** goal; a guard `y != 0` discharges it,
and then the exec value is `sub(y, 1)`. Placeholders: `y: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(sub(y, 1) < y);` | ✗ unknown |
| off R1 `if y == 0 { return 0; }` | ✗ overflow `y & (y - 1)` · ✘ `0 <= y - 1` |
| probe `assert(sub(y, 1) == y - 1);` | ✓ known |
| probe `assert(sub(0u64, 1) == 0xFFFF_FFFF_FFFF_FFFFu64) by (bit_vector);` | ✓ known |

Before the guard `y` may be 0, where `sub(y, 1)` wraps to the largest `u64`, so `sub(y, 1) < y` is
unknown. After it, `sub(y, 1)` and the `int` `y - 1` agree.

### Bit facts

**R2 · `assert(F) by (bit_vector) requires A;`** changes the **goal**: `F` is proved about 64-bit
words (`& | ^ << >>`, and `+ -` by constants), from `A` **only**. Nothing else is visible inside: not
the function's `requires`, not earlier asserts, and no spec fn calls. The ordinary solver knows
almost nothing about `& | ^`, so a plain `assert(F);` fails. Placeholders: `x y: u64` with
`x & y == 0` (no common 1 bits, so `|` and `^` agree).

| Experiment | Verifier |
|---|---|
| probe `assert(x \| y == x ^ y);` | ✗ unknown |
| probe `assert(x \| y == x ^ y) by (bit_vector);` | ✗ unknown |
| off R2 `assert(x \| y == x ^ y) by (bit_vector) requires x & y == 0;` | ✗ postcondition `x \| y == x ^ y` |

The second probe fails although `x & y == 0` is the function's `requires`: bit_vector does not see
it until it is repeated after `requires`.

**R3 · `/ 2` and `% 2` inside `by (bit_vector)`** change the **goal**: bit_vector reads `x / 2` as
`x >> 1` and `x % 2` as `x & 1`. So a fact that links bit operations to halving, the shape a
lowest-bit-first spec fn such as `popcount` needs, is one bit_vector assert. Put it in a lemma's
`ensures` and every caller gets it in its context. Placeholders: `x: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(x / 2 == x >> 1) by (bit_vector);` | ✓ known |
| off R3 `assert((x \| 1) / 2 == x / 2 && (x \| 1) % 2 == 1) by (bit_vector);` | ✗ postcondition `(x \| 1) % 2 == 1` · ✗ postcondition `(x \| 1) / 2 == x / 2` |

The milestones `lemma_odd` and `lemma_even` are R2 + R3: each is one bit_vector assert with the
lemma's `requires` repeated.

### Induction on the halved value

**R4 · a proof fn that calls itself on `x / 2`** changes the **context**: the call puts the
`ensures` at `x / 2`, the induction hypothesis, into the context. `decreases` adds the goal that the
argument shrank (`x / 2 < x` when `x != 0`); a call on `x` itself fails it. Placeholders: `a b: u64`
with `a <= b`, the guide's `bitlen` (number of binary digits).

| Experiment | Verifier |
|---|---|
| probe `r4_mono(a, b);` | ✗ termination `r4_mono(a, b);` |
| off R4 `r4_mono(a / 2, b / 2);` | ✗ postcondition `bitlen(a) <= bitlen(b)` |

`bitlen(a)` and `bitlen(b)` each unfold one step by themselves (to `1 + bitlen(a / 2)`, …), but the
inequality between the halves is the hypothesis, which only the call supplies.

### Worked combination

**W1 · R2 + R3 + R4:** `bitlen(x | (x / 2)) == bitlen(x)` by induction on `x / 2`. One bit_vector
assert without `requires` (so it covers `x == 0` too) says how `x | (x / 2)` halves and when it is
0. Then the hypothesis at `x / 2` finishes, with `bitlen` unfolding once by itself.

| Experiment | Verifier |
|---|---|
| off W1 `assert((x \| (x / 2)) / 2 == (x / 2) \| ((x / 2) / 2) && ((x \| (x / 2)) == 0) == (x == 0)) by (bit_vector);` | ✗ postcondition `bitlen(x \| (x / 2)) == bitlen(x)` |
| off W1 `w1_or_half(x / 2);` | ✗ postcondition `bitlen(x \| (x / 2)) == bitlen(x)` |

The exercise has the same two parts: a bit fact saying what the halved value of `y & sub(y, 1)` is
(the milestones), and the hypothesis at `y / 2`. In the odd case no hypothesis is needed.

## Part 2 · `popcount_loop`

Statement: return `popcount(x)` as a `u64`, by any exec code.

### Lemmas in exec code

**R5 · `proof { l(x); }` inside an exec fn** changes the **context**: exec code cannot call a
`proof fn` directly, so the call goes in a proof block. `l`'s `requires` at `x` become a goal there,
and its `ensures` at `x` are known for the rest of the function (before a loop: restate them in the
invariant, since a loop forgets them). Placeholders: `a b: u64` with `a <= b`, the lemma `r4_mono`.

| Experiment | Verifier |
|---|---|
| probe `assert(bitlen(a) <= bitlen(b));` | ✗ unknown |
| off R5 `proof { r4_mono(a, b); }` | ✗ postcondition `bitlen(c) <= bitlen(b)` |

### The clear-the-lowest-bit loop

**R6 · `while y != 0 { y = y & (y - 1); … }` with `decreases y`** changes the **goal list**: each
pass must make `y` smaller. The solver does not see `y & (y - 1) < y` by itself (it is a bit fact);
one bit_vector assert before the update supplies it. The guard `y != 0` also makes the exec `y - 1`
safe (R1). Placeholders: `x: u64`, a counter `n: u64` with the invariant `n + y <= x`.

| Experiment | Verifier |
|---|---|
| probe `assert(y & sub(y, 1) < y);` | ✗ unknown |
| off R6 `assert(y & sub(y, 1) < y) by (bit_vector) requires y != 0;` | ✗ invariant maintained `n + y <= x` · ✗ termination `while y != 0` |

### Worked combination

**W2 · R6's loop shape, on halving:** count the halvings of `x` with a counter `r: u64`. Invariant:
what is counted plus what is left is the total, `r + bitlen(y) == bitlen(x)`, and a bound
`r + y <= x` so that `r + 1` cannot overflow. `bitlen(y)` unfolds one step by itself, so the body
needs no proof. After the loop `y == 0` and `bitlen(0) == 0`.

| Experiment | Verifier |
|---|---|
| off W2 `r + bitlen(y) == bitlen(x),` | ✗ postcondition `r == bitlen(x)` |
| off W2 `r + y <= x,` | ✗ overflow `r = r + 1;` · ✘ `r + 1 < 18446744073709551616` |

The exercise's loop clears the lowest bit instead of halving (R6), keeps `c + popcount(y) ==
popcount(x)`, and takes its bound from the milestone `popcount(x) <= x` (called before the loop by
R5, restated in the invariant). In the body `lemma_kernighan(y)` (R5) says one 1 bit went away, which
keeps the invariant and shows `c + 1 <= popcount(x)`.

## Part 3 · `is_pow2`

Statement: return whether `popcount(x) == 1` (`x` is a power of two), in O(1).

No new entries: the test is `x & (x - 1) == 0` for `x != 0` (R1), justified by lemma calls in a
proof block (R5). `lemma_kernighan(x)` relates `popcount(x)` to `popcount(x & sub(x, 1))`, and the
milestone `popcount(z) == 0 <==> z == 0`, proved by induction on `z / 2` (R4), turns "that popcount
is 0" into "that value is 0".

### Worked combination

**W3 · R1 + R5:** an O(1) test for `bitlen(x) == 1`. For `x != 0`, `bitlen(x)` unfolds to
`1 + bitlen(x / 2)` by itself, but "`bitlen(x / 2) == 0` exactly when `x / 2 == 0`" needs a call of
the guide's `lemma_bitlen_zero` at that argument. The `x == 0` case is answered first.

| Experiment | Verifier |
|---|---|
| off W3 `proof { lemma_bitlen_zero(x / 2); }` | ✗ postcondition `b == (bitlen(x) == 1)` · ✘ `bitlen(old(x)) == 1` · ✘ `b` |

`lemma_bitlen_zero` has an empty body: the verifier unfolds `bitlen(z)` once for the `z` it is
asked about. The call is what makes it ask about `x / 2`. The exercise's `lemma_popcount_zero` is
not that easy, since `popcount` of an even nonzero `z` is the popcount of `z / 2`: it needs R4.

## Traps

- **`y - 1` in exec code is checked for underflow; in a proof write `sub(y, 1)` to stay in `u64`**
  (R1). In spec code `y - 1` is an `int`, and `y & (y - 1)` does not even type-check there.
- **bit_vector sees only its own `requires`** (R2): not the function's `requires`, not earlier
  asserts. Repeat each fact it needs, such as `y % 2 == 1` or `y != 0`.
- **No spec fns inside `by (bit_vector)`.** Prove the bit fact about plain `u64` expressions in a
  milestone lemma, and connect it to `popcount` outside.
- **`popcount` peels the lowest bit,** so its facts are about `x % 2` and `x / 2`; state the bit facts
  with `% 2` and `/ 2` (R3) to match it.
- **The even case needs the induction hypothesis at `y / 2`, the odd case does not.** lemma_even
  makes the halved value of `y & sub(y, 1)` look exactly like the hypothesis's argument.
- **`c + 1` can overflow** in the loop unless the invariant carries a bound: `popcount(x) <= x`
  (milestone), called before the loop and restated in the invariant.
- **`y & (y - 1) < y` is not automatic,** so the loop's `decreases y` needs it by bit_vector (R6).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `y - 1` as a `u64` in spec code | `sub(y, 1)` | R1 |
| make exec `y - 1` safe | a guard `y != 0` (an `if`, or the loop condition) | R1 |
| a fact about `& \| ^ >> <<` | `assert(F) by (bit_vector) requires A;` (repeat every fact it needs) | R2 |
| a bit fact about halving or the lowest bit | `/ 2` and `% 2` inside the bit_vector assert | R3 |
| induction on the halved value | `if x != 0 { lemma(x / 2); }` with `decreases x` | R4 |
| a lemma's fact inside exec code | `proof { lemma(x); }` | R5 |
| clear the lowest set bit until 0 | `while y != 0 invariant … decreases y, { assert(y & sub(y, 1) < y) by (bit_vector) requires y != 0; y = y & (y - 1); … }` | R6 |
| a counter that adds up a spec fn | `invariant c + f(y) == f(x)` plus a bound for `c + 1` | W2 |
| an O(1) test justified by lemmas | `proof { l1(x); l2(…); }` before the exec test | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
