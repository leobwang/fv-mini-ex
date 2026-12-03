# M123 · Bits to number: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` and `while` loops with invariants,
`u8`/`u64`, `Vec` and its view `v@`, `spec fn`, `proof fn`. **New here:** loop isolation,
sequence extensionality (`=~=`) to unfold a spec fn on a prefix and to finish a loop, calling a
lemma from exec code in a `proof { }` block, `by (compute)` and spec literals beyond `u64`, and a
bound by a power in the invariant.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M123` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant, a lemma call (R3) or an `assert` that supplies the missing fact (R2, R6) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body (R2), or a stronger invariant |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values or the invariant at `i = 0` |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound restated in the invariant (R1), or a bound by a power (R5) with a lemma and a computed constant (R3, R4) |
| precondition not satisfied (`failed precondition` under the lemma's `requires`) | at the call, the verifier does not know the lemma's `requires` for these arguments | supply the fact first: a guard, or a bound restated in the invariant (R1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| expression simplifies to `… == …`, which evaluates to false | a `by (compute)` assert computed its term, and the value is not the one you wrote | correct the constant |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(n)` is `n` at the start of the function.

---

## Part 1 · `from_bits`

Statement: `b` is a `Vec<bool>` of at most 64 bits, most significant first (`b[0]` is the top
bit). Return its value `bits_val(b@)` as a `u64`. `bits_val` peels off the **last** bit:
`bits_val(s) = 2 * bits_val(s.drop_last()) + (1 if s.last(), else 0)`. `pow2(n)` is `2^n`, and the
lemma `lemma_pow2_mono` (`a <= b ==> pow2(a) <= pow2(b)`) is given. Verus checks that no step
overflows `u64`.

### The loop

**R1 · loop isolation** changes the **context** inside a loop: the function's `requires` are
**not** known there. The body and the invariant see only the invariant and the loop's own facts. A
bound the body needs is restated in the invariant, where it holds trivially at the start, and
nothing in the loop changes it. Placeholders: `n: u32` with `requires n <= 1000`, the counter
`c: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `n <= 1000,` | ✗ overflow `c = c + 1000` · ✘ `c + 1000 < 4294967296` |

In the exercise the restated `b.len() <= 64` gives `i + 1 <= 64`, which the call of
`lemma_pow2_mono` (R3) needs.

### Unfolding the spec function

**R2 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the **context**.
A recursive spec fn on sequences (`ones` in the guide, `bits_val` in the exercise) peels off the
last element. So unfolding `ones(s.subrange(0, k + 1))` needs "the longer prefix without its last
element is the shorter prefix". The verifier does not see that by itself. `=~=` makes it compare
the two sequences element by element (extensionality), and afterwards the unfolding works.
Placeholders: `s: Seq<bool>`, `k: int` with `0 <= k < s.len()`; `ones(s)` counts the `true`
entries.

| Experiment | Verifier |
|---|---|
| probe `assert(ones(s.subrange(0, k + 1)) == ones(s.subrange(0, k)) + if s[k] { 1nat } else { 0nat });` | ✗ unknown |
| off R2 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `ones(s.subrange(0, k + 1)) == ones(s.subrange(0, k))` |

The probe sits before the step: the unfolding is not known yet.

### Showing that the Horner step fits

**R3 · a lemma call `proof { l(x); }`** changes the **context**. A `proof fn` cannot be called
directly from exec code, but inside a `proof { … }` block it can. Its `requires` at `x` become a
goal at the call, and its `ensures` at `x` are known for the rest of the function. A lemma proved
by induction (as `lemma_pow3_le` in the guide, `lemma_pow2_mono` in the exercise) gives facts the
verifier cannot find by itself. Placeholders: `k: u64` with `k <= 20`, the guide's
`lemma_pow3_le(a, b)`: `a <= b ==> pow3(a) <= pow3(b)`, where `pow3(n)` is `3^n`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow3(k as nat) <= pow3(20));` | ✗ unknown |
| off R3 `lemma_pow3_le(k as nat, 20);` | ✗ postcondition `pow3(k as nat) <= pow3(20)` |
| probe `proof { lemma_pow3_le(20, k as nat); }` | ✗ precondition `lemma_pow3_le(20, k as nat)` |

The first probe sits before the call, where the fact is not known yet. The last probe calls the
lemma the wrong way round: its `requires a <= b` becomes `20 <= k`, which is not known.

**R4 · `assert(e == v) by (compute);`** changes the **goal**: Verus evaluates the closed term `e`
(no variables), unfolding the recursive spec fn as often as needed, and checks that the result is
`v`. Without it the verifier unfolds `pow3(40)` only one level and cannot see its value. In spec
code a literal is an `int`, so it may be larger than any machine type, and it may be written in hex
with `_` separators: `0x1_0000_0000_0000_0000` is `2^64`. Placeholders: the guide's `pow3`;
`3^40 = 12157665459056928801 = 0xA8B8_B452_291F_E821`, just below `2^64`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow3(40) == 0xA8B8_B452_291F_E821);` | ✗ unknown |
| off R4 `assert(pow3(40) == 0xA8B8_B452_291F_E821) by (compute);` | ✗ postcondition `pow3(40) == 0xA8B8_B452_291F_E821` |
| probe `assert(0x1_0000_0000_0000_0000 == 18446744073709551616);` | ✓ known |

**R5 · a bound by a power in the invariant, `x < pow3(i)`,** changes the **goal list**: the loop
must keep it, and in exchange the next step's overflow goal has something to stand on. From
`x < pow3(i)`, so `x <= pow3(i) - 1`, the verifier gets `3 * x + 2 < 3 * pow3(i) == pow3(i + 1)`
by unfolding `pow3` one level. The lemma call (R3) bounds `pow3(i + 1)` by `pow3(40)`, and
`by (compute)` (R4) gives that number, below `2^64`. Placeholders: `n: u64` with `n <= 40`; `x: u64`
is `22…2` in base 3 with `i` digits, which is `pow3(i) - 1`, the largest value `i` digits hold.

| Experiment | Verifier |
|---|---|
| off R5 `x < pow3(i as nat),` | ✗ overflow `x = 3 * x + 2;` · ✗ postcondition `x < pow3(n as nat)` · ✘ `3 * x < 18446744073709551616` |

Without the bound nothing is known about `x` inside the loop: Verus reports the overflow twice,
once for `3 * x` and once for `+ 2`. The postcondition `x < pow3(n)` is this invariant at `i = n`,
so it is lost too.

### Finishing the loop

**R6 · `assert(s.subrange(0, s.len() as int) =~= s);`** changes the **context**. After a loop over
all of `s`, the invariant speaks about the prefix `s.subrange(0, s.len())`, and the postcondition
about `s`. They are the same sequence, but the verifier sees that only by extensionality. Inside an
`assert`, `==` on two sequences also asks for the element-by-element comparison, so the second
probe verifies too. Placeholders: `s: Seq<bool>`, `c: nat` with
`c == ones(s.subrange(0, s.len()))`.

| Experiment | Verifier |
|---|---|
| probe `assert(c == ones(s));` | ✗ unknown |
| probe `assert(s.subrange(0, s.len() as int) == s);` | ✓ known |
| off R6 `assert(s.subrange(0, s.len() as int) =~= s);` | ✗ postcondition `c == ones(s)` |

### Worked combinations

**W1 · R1 + R2 + R6:** count the `true` entries of `v: &Vec<bool>` (`v.len() <= 200`) in a running
count `c: u8`. Invariant: the length bound restated (R1), `c` counts the scanned part, and `c <= i`
bounds it for the `+ 1`. Body: unfold `ones` one element (R2). After the loop the scanned part is
`v@.subrange(0, v.len())`, and one more `=~=` makes that `v@` (R6).

| Experiment | Verifier |
|---|---|
| off W1 `v.len() <= 200,` | ✗ overflow `c = c + 1;` · ✘ `c + 1 < 256` |
| off W1 `c == ones(v@.subrange(0, i as int)),` | ✗ postcondition `c == ones(v@)` |
| off W1 `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | ✗ invariant maintained `c == ones(v@.subrange(0, i as int))` |
| off W1 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `c == ones(v@)` |

The exercise has W1's shape, with a value instead of a count: the invariant says `r` is the value
of the bits read so far, the body unfolds `bits_val` (R2) before the Horner step
`r = 2 * r + bit`, and the count's bound `c <= i` becomes a bound by a power, `r < pow2(i)`, made
usable by a lemma call and a computed constant, as in R5.

## Traps

- **The bound is what makes `2 * r + 1` fit.** From `r < pow2(i)` the verifier gets
  `2 * r + 1 < pow2(i + 1)`, and `pow2(i + 1) <= pow2(64) = 2^64` (R3, R4), so the result is at most
  `u64::MAX`. Without the bound invariant (R5) nothing is known about `r` in the loop.
- **`requires` are forgotten inside loops** (R1). Restate `b.len() <= 64` in the invariant, or the
  lemma call's `requires` (`i + 1 <= 64`) cannot be shown.
- **A lemma's `ensures` alone do not give a number.** `lemma_pow2_mono` relates two powers, but the
  overflow check needs a numeric bound (a literal): add the value of `pow2(64)` with `by (compute)` (R4).
- **`by (compute)` works on closed terms only.** `pow2(64)` has no variables; `pow2(i)` cannot be
  computed.
- **`2^64` does not fit in a `u64`,** but in spec code a literal is an `int`:
  `0x1_0000_0000_0000_0000` is fine in an `assert`.
- **Bit order.** `b[0]` is the most significant bit and `bits_val` peels off the last bit, so the
  loop reads left to right and multiplies by 2 before adding the new bit.
- **`bits_val` does not unfold by itself** on `b@.subrange(0, i + 1)` (R2), and after the loop
  `b@.subrange(0, b.len())` is not yet `b@` (R6).
- **`subrange` takes `int`.** In spec code `i + 1` on a `usize` is already an `int`, but a bare `i`
  is a `usize`: write `b@.subrange(0, i as int)`, and `i as nat` for `pow2`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a `requires` fact inside the loop | restate it in the invariant | R1 |
| unfold a last-element spec fn one step | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | R2 |
| use a lemma in exec code | `proof { lemma_pow3_le(k as nat, 20); }` | R3 |
| the value of a closed spec term | `assert(pow3(40) == 0xA8B8_B452_291F_E821) by (compute);` | R4 |
| a spec constant beyond `u64` | `0x1_0000_0000_0000_0000` (an `int` in spec code) | R4 |
| an accumulator whose next step cannot overflow | `invariant x < pow3(i as nat)`, plus lemma bound + computed constant | R5 |
| turn a whole-length prefix into the sequence | `assert(s.subrange(0, s.len() as int) =~= s);` | R6 |
| a value read left to right (Horner) | `r = 2 * r + if b[i] { 1 } else { 0 };` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
