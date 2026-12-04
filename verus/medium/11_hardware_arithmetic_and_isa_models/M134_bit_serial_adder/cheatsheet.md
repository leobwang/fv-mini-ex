# M134 · Bit-serial adder as a clocked circuit: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, structs, `u16`/`u32`/`u64`
and the bit operators `& | ^ << >>`; induction by a recursive `proof fn` (M132); and
`assert(F) by (bit_vector) requires A;` with every wire restated (E111). **New here:** the
clocked-circuit model `run(st, k)` and induction over cycles (with a state that holds once done),
bit-vector facts with a variable shift amount, struct fields copied into plain names for the
bit-vector solver, sums widened to keep their carry, and the bridge that puts the parts of a word
back together.

**The model (this topic's convention for datapath units).** A circuit is a frozen state struct and a
frozen spec fn `cycle(st)`, one clock edge. `run(st, k)` is the state after `k` cycles:
`run(st, 0) == st`, and `k` cycles are one cycle after `k - 1` cycles,
`run(st, k) == cycle(run(st, k - 1))`. Time is the integer cycle count `k`. Theorems are about
`run(init(..), N)`. Bit `i` of a word `x` is `(x >> i) & 1`; `x << i` moves every bit of `x` up `i`
places, zeros come in from below and bits past the top are lost. In the exercise the circuit is a
bit-serial adder: one full adder and a carry flip-flop `c`, used once per cycle on bit `i` while
`i < w`, after which the state holds. The cycle count `n` and the width `w <= 32` are variables:
after `n` cycles, `i` is `n` or `w`, whichever is smaller, and `s + c * 2^i` must be the sum of the
low `i` bits of `a` and `b`. For `w = 32` and `n >= 32` that is `a + b` itself.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M134` checks that.
To try a step of the exercise itself, work on a copy of `problem.rs` and run
`tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing fact: the induction call (R1), the one-cycle bit fact (R4), the base case's or the final bit fact (W1, R3) |
| precondition not satisfied, at a call of a one-cycle lemma (W1) | its `requires` (the fact about the old state) is not known there | call the induction hypothesis for `k - 1` first (R1) |
| bitvector assertion not satisfied | the bit-vector solver cannot prove the fact from the assert's own `requires`: a range such as `i < 32` is missing (R2), a wire is missing, or the fact is false at that width | restate the missing equation or bound in the assert's `requires` |
| requires not satisfied (on a `by (bit_vector) requires A`) | `A` itself is not known at that point: the old fact before the induction call, a bound such as `i < 32` outside the test that gives it, or a typo in a restated wire | call the hypothesis first (R1), put the assert under the test, or compare `A` with the definition it copies |
| unsupported for bit-vector: expression conversion UnaryOpr(Field(…)) | a field of a struct value the bit-vector solver cannot take apart inside a `bit_vector` assert or its `requires`: a struct variable (`st.s`), or a state whose `if` it cannot decide. The run stops: no `verification results` line | copy the fields into plain names first (R4) |
| assert_by_compute exceeded maximum recursion depth (pointing at the recursive call in a spec fn) | a `bit_vector` assert or its `requires` contains a recursive spec fn at a variable argument, such as `run(init(a, b, w), n)`: the bit-vector solver expands spec fns before solving and cannot stop. The run stops: no `verification results` line | prove the fact by induction (R1) and copy the fields of the state into plain names first (R4) |
| no method named `spec_bitand` (or `spec_shr`) found for struct `int` | a bit operator met the result of spec `+` or `-`, which is an `int` | cast back first: `((1u64 << k) - 1u64) as u64`, `(x + y) as u64` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `x as u32` as `clip(u32, x)`, `old(x)` for a parameter `x` (a proof fn's
parameters never change), `tmp%` for an argument it computed first, and literals in decimal
(`0x1_0000` as `65536`).

---

## Part 1 · `serial_add_correct`

Statement: from `init(a, b, w)` with `w <= 32`, after any number `n` of cycles of the bit-serial
adder, the bit counter `i` is `n` or `w`, whichever is smaller, and the sum register plus the carry
flip-flop at weight `2^i` is `low(a, i) + low(b, i)`, the sum of the low `i` bits of `a` and of `b`.

### Induction over cycles

**R1 · `run(st, k)` and a proof fn that calls itself on `k - 1`** change the **context**. For a
variable `k > 0` the ordinary solver unfolds `fills(st, k)` (the guide's `run`) one level by itself,
to `fill(fills(st, k - 1))`, and no further: the state after `k - 1` cycles is still unknown. The
bit-vector solver cannot help either: it tries to expand the whole recursion first, and with a
variable `k` it stops with "assert_by_compute exceeded maximum recursion depth". The call
`r1_count(st, (k - 1) as nat);` makes the fn's own `ensures` for `k - 1` cycles known (the induction
hypothesis), and one unfolding finishes the step. `decreases k` adds the goal that `k - 1` is
smaller, which `if k > 0` gives. Placeholders: the guide's `Fill { r, i }`, its cycle `fill`, which
sets bit `i` of `r` and counts up, and `fills(st, k)`, its `k` cycles.

| Experiment | Verifier |
|---|---|
| probe `assert(fills(st, k) == fill(fills(st, (k - 1) as nat)));` | ✓ known |
| probe `assert(fills(st, (k - 1) as nat).i == k - 1);` | ✗ unknown |
| off R1 `r1_count(st, (k - 1) as nat);` | ✗ postcondition `fills(st, k).i == k` |

The second probe sits before the call: there the hypothesis for `k - 1` cycles is not known yet.

### A bit fact with a variable shift

**R2 · `assert(F) by (bit_vector) requires i < 16, …;`** changes the **goal** only when the shift
amount's range is among the assert's own `requires`. `1u16 << i` and `lowbits(i)` shift by a
variable. For `i >= 16` the shifted bit falls off the word and the fact is false, and the
bit-vector solver does not see the fn's own `i < 16`. Spec fns such as `lowbits` are unfolded inside
`bit_vector`. A mask of `k` low bits must live in a type wider than the word, `lowbits(k)` in `u32`
for `u16` words, so that `k` = the full width still fits. Spec `-` gives an `int`, so it is cast back
(`as u32`) before a bit operator meets it. Placeholders: `r i: u16`, `lowbits(k: u32) -> u32`.

| Experiment | Verifier |
|---|---|
| probe `assert((r \| (1u16 << i)) as u32 == lowbits((i + 1) as u32));` | ✗ unknown |
| off R2 `i < 16,` | ✗ assertion `assert((r \| (1u16 << i)) as u32 == lowbits((i + 1) as u32)) by (bit_vector)` |

The probe is the same fact without `bit_vector`: the ordinary solver knows nothing about `|` and
`<<`. The failure without the bound is "bitvector assertion not satisfied".

### Putting the parts back together

**R3 · a recombining bridge** changes the **goal**: one `bit_vector` assert turns two facts that cut
a word into parts into the arithmetic equation that puts them back. A `u32` word `w` cut at bit 16
has low half `lo` (`w & 0xFFFFu32`) and high half `hi` (`w >> 16u32`). Shifted back up, `hi` lands on
the bits it came from, so `lo + (hi << 16)` is `w` again. The ordinary solver knows nothing about
`&`, `>>` and `<<`; the bit-vector solver proves it from the two cuts as `requires`. Spec `+` is an
`int` even inside `bit_vector`, so the equation is stated with `+` as it stands; `hi` is widened to
`u32` before the shift so it does not fall off a `u16`. Placeholders: `w: u32`, `lo hi: u16`.

| Experiment | Verifier |
|---|---|
| probe `assert(lo + ((hi as u32) << 16u32) == w);` | ✗ unknown |
| off R3 `assert(lo + ((hi as u32) << 16u32) == w) by (bit_vector) requires lo as u32 == w & 0xFFFFu32, hi as u32 == w >> 16u32;` | ✗ postcondition `lo + ((hi as u32) << 16u32) == w` |

### Struct fields and the bit-vector solver

**R4 · `let (r, i) = (st.r, st.i);` before a bit fact about fields** changes the **context**: from
there on the ordinary solver knows `r == st.r` and `i == st.i`. The bit-vector solver rejects a field
of a struct variable: `st.r` inside a `bit_vector` assert stops the whole run with "unsupported for
bit-vector" (so it cannot be a probe here). To that solver the copies `r` and `i` are just words: it
does not see where they came from, so the assert's `requires` restate what it needs in those names.
After the assert the ordinary solver, which also reads fields and unfolds `fill`
(`fill(st).r == st.r | (1u16 << st.i)`), turns the fact about `r` and `i` into the `ensures` about
the fields. Placeholders: the guide's `Fill`, its cycle `fill`, R2's bit fact.

| Experiment | Verifier |
|---|---|
| probe `assert(fill(st).r == st.r \| (1u16 << st.i));` | ✓ known |
| probe `assert(r == st.r);` | ✓ known |
| off R4 `assert((r \| (1u16 << i)) as u32 == lowbits((i + 1) as u32)) by (bit_vector) requires i < 16, r as u32 == lowbits(i as u32);` | ✗ postcondition `fill(st).r as u32 == lowbits(fill(st).i as u32)` |

### Worked combination

**W1 · R1 + R2 + R4:** after `k` cycles from the empty register, `r` has exactly its `k` low bits set,
for `k <= 16`. Step: the fact after `k - 1` cycles (R1), then R4's one-cycle lemma on that state (its
bit fact over plain names, with R2's bound). Base: `lowbits(0) == 0` is a bit fact too, so it needs its own
`bit_vector` assert.

| Experiment | Verifier |
|---|---|
| off W1 `assert(0u32 == lowbits(0u32)) by (bit_vector);` | ✗ postcondition `fills(Fill { r: 0, i: 0 }, k).r as u32 == lowbits(k as u32)` · ✘ `clip(u32, fills(Fill { r: 0, i: 0 }, old(k)).r) == lowbits(clip(u32, old(k)))` |
| off W1 `w1_fills((k - 1) as nat);` | ✗ precondition `r4_cycle(fills(Fill { r: 0, i: 0 }, (k - 1) as nat));` · ✗ postcondition `fills(Fill { r: 0, i: 0 }, k).i == k` · ✘ `tmp%.i < 16` |
| off W1 `r4_cycle(fills(Fill { r: 0, i: 0 }, (k - 1) as nat));` | ✗ postcondition `fills(Fill { r: 0, i: 0 }, k).r as u32 == lowbits(k as u32)` |

Without the hypothesis the one-cycle lemma's `requires` is unknown too: a precondition failure at
its call. The exercise has W1's shape, with a fact about two registers (sum and carry) in place of
one, a cycle that may hold the state, and R3's bridge after it at the cycle count the theorem names.

## Traps

- **The bit-vector solver cannot run the circuit for you.** The ordinary solver unfolds `run` one
  level. The bit-vector solver expands every spec fn it meets before solving: with the theorem's
  variable `n` it stops with "assert_by_compute exceeded maximum recursion depth", and even at a
  literal count such as `run(init(a, b, w), 4)` the test `i < w` in each cycle stays undecided
  (`w` is a variable), so it stops with "unsupported for bit-vector". So prove a fact for every `k`
  by induction (R1) and use it at `n`.
- **The fact is about the state's own counter, not about `k`.** Once `i == w` the cycle returns the
  state unchanged, so the counter is `k` only while `k < w`. Say what `i` is
  (`if k < w { k } else { w as nat }`) and state the register fact at `i`; then a held cycle needs
  no step at all, and only an active cycle (`i < w`, which also gives `i < 32`) needs the bit fact.
- **The fact must pin the registers down.** The `ensures`' own equation, `s + (c << k)` equals the
  sum so far, is not kept by a cycle: it does not say that `s` is empty above bit `k` or that `c` is
  one bit, and the next sum bit is ORed into bit `k`. With `t` the sum of the low `k` bits of `a`
  and of `b`, say what `s` is (the low `k` bits of `t`) and what `c` is (`t >> k`). Take `t` in
  `u64`: at `k = 32` its bit 32 is the final carry, which a `u32` cannot hold.
- **Spec `+` and `-` are `int`.** A bit operator on their result is a type error ("no method named
  `spec_bitand` found for struct `int`"). Cast back first: `((1u64 << k) - 1u64) as u64`,
  `(lo1 + lo2) as u64`.
- **The shift amount's bound goes into the `bit_vector` requires** (R2). The fn's `i < 32` is not
  visible to the bit-vector solver; without it: "bitvector assertion not satisfied".
- **Fields of a struct variable cannot go into `bit_vector`.** `st.s` with `let st = run(…);` stops
  the run ("unsupported for bit-vector"). A field of a call with the variable count,
  `run(init(a, b, w), n).s`, stops it too, with the recursion-depth error above. Copy the fields into
  plain names first (R4) and restate in the assert's `requires` everything the bit-vector solver needs
  about them, the bit reads included.
- **The base case is a bit fact too.** At `k = 0` the masks are 0 and the registers are 0, but the
  ordinary solver cannot evaluate `&` or `>>`: one small `bit_vector` assert.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction over cycles | `decreases k` and, where `k > 0`, `lemma(st, (k - 1) as nat);` | R1 |
| a bit fact with a variable shift | `assert(F) by (bit_vector) requires i < 16, …;` | R2 |
| a mask of `k` low bits, `k` up to the full width | `((1u32 << k) - 1u32) as u32` for `u16` words | R2 |
| put the parts of a word back together | one `bit_vector` assert of `lo + ((hi as u32) << 16u32) == w`, the cuts as its `requires` | R3 |
| a bit fact about struct fields | `let (r, i) = (st.r, st.i);`, then the `bit_vector` assert in `r`, `i` | R4 |
| a fact after every cycle | base: a small `bit_vector` assert; step: the hypothesis for `k - 1`, then the one-cycle bit fact | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
