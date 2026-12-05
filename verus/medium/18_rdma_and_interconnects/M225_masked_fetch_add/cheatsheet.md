# M225 · Masked fetch-and-add on 16-bit fields: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `assert`, `u32`/`u64`,
`spec fn`, `&mut` parameters with `old`/`final`. **Seen before, repeated here** so the sheet stands
alone: `assert(F) by (bit_vector);` for a fact about `&` (E029), and the prelude's spec `add`
(E134). **New here:** a `spec fn` built from `>>` and `&` inside a bit-vector proof, the
`requires` of a `by (bit_vector)` assert carrying a local's definition, exec `wrapping_add`, `!`
and `^` on whole words, a `forall` over four field indices closed one value at a time, and an
`exists` goal proved at a witness.

**The model.** InfiniBand (IB) Architecture Vol 1, RC (reliable connected) transport only. RDMA
(remote direct memory access) lets one machine read or write another machine's memory through
the network adapters, with no code running on the remote CPU. The IB operations (RDMA WRITE, RDMA
READ, SEND, the atomics) are called *verbs*, after the name of the IB software interface. An
ATOMIC FETCH_ADD is a one-sided operation on an 8-byte word in the responder's memory (the
responder is the side whose memory is targeted). The responder's NIC (network adapter) reads the
word, adds the value the request carries, writes the sum back, and returns the *original* word to
the requester, all as one step that no other atomic can interleave with. Before that it checks
the request's R_Key (remote key) and address against a memory region (MR), as in M217; this
problem starts after those checks passed. NVIDIA/Mellanox ConnectX adapters (Linux driver
`mlx5`) add *extended atomics*. Their masked fetch-and-add takes, besides the add value, a
*field-boundary mask*: each set bit is the top bit of a field, and no carry crosses it. The model
fixes the mask to `H = 0x8000_8000_8000_8000` (bits 15, 31, 47, 63), so the word is four
independent 16-bit fields, and each field adds modulo `2^16`. Typical use: four clients share one
word, each owns one 16-bit counter in it, and each adds only into its own field. With the plain
64-bit FETCH_ADD this sharing breaks: a counter that wraps carries into its neighbour. The two
lemmas state both halves.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M225` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, under the `forall\|k: u64\| k < 4 ==> …` clause | some field `k` has no fact that proves it | the bit_vector assert for that `k` (R4) |
| bitvector assertion not satisfied | the bit-vector solver could not prove `F` from the assert's own `requires`: a local's definition or a literal's value is missing there, or `F` is false at that width (a carry crosses a field) | put the definition in `requires` (R2), or fix the formula (R3) |
| requires not satisfied (on a `requires` of a `by (bit_vector)` assert) | the ordinary solver cannot prove that `requires` at that point | write the definition the way the code computes it: `x.wrapping_add(y)`, not `add(x, y)` (R3) |
| assertion failed (on an assert about `&`, `>>`, `^` without `by (bit_vector)`) | for the ordinary solver these operators mean nothing | add `by (bit_vector)` (R1) |
| possible arithmetic underflow/overflow | an exec `+` may pass the type's maximum | `wrapping_add`, when wrapping is what the hardware does (R3) |
| postcondition not satisfied, under an `exists\|…\| …` clause | no witness: the body of the `exists` is not known at any value | assert every conjunct of the body at one chosen value (R5) |
| note: automatically chose triggers for this expression … | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees a parameter `c` appears as `old(c)`, and `256`, `65536` are `0x100`, `0x1_0000`.

---

## Part 1 · `masked_fetch_add`

Statement: `word` is the target word and `add_v` the add value. Return the old word,
`old_v == *old(word)`, and leave in every field `k < 4` of the new word the old field plus field `k`
of `add_v`, modulo `0x1_0000`: `lane(*final(word), k) == (lane(old_v, k) + lane(add_v, k)) %
0x1_0000`. `lane(x, k)` is the frozen spec fn `(x >> 16k) & 0xFFFF`, field `k` of `x`. The `forall`
pins down all 64 bits of the new word, so "add nothing" and the plain 64-bit add both fail.
Part 3 proves that the plain add breaks isolation.

### Fields and the bit-vector solver

**R1 · `assert(F) by (bit_vector);` with a spec fn built from `>>` and `&` inside `F`** changes the
**goal**: the bit-vector solver unfolds the spec fn and proves `F` at the operands' width. The
ordinary solver unfolds it too, but `>>` and `&` mean nothing to it, so it cannot even see that a
channel is below `2^8`. Placeholders: the guide's pixel `c: u32` with four 8-bit channels,
`chan(c, i)` = bits `8i` to `8i + 7`, any `i: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(chan(c, i) < 0x100);` | ✗ unknown |
| off R1 `assert(chan(c, i) < 0x100) by (bit_vector);` | ✗ postcondition `chan(c, i) < 0x100,` |
| probe `assert(chan(c, 0) == c % 0x100);` | ✗ unknown |
| probe `assert(chan(c, 0) == c % 0x100) by (bit_vector);` | ✓ known |

A variable shift (`i` unknown) is fine for the bit-vector solver. The exercise's lemma needs this
bound for `lane` (Part 2).

**R2 · `assert(F) by (bit_vector) requires A;`** changes the **goal list**: each `A` is first a goal
for the ordinary solver at that point, then `F` is proved from the `A`s **alone**. The function's
`requires` and every earlier fact are invisible inside, and so is the definition of an exec local:
`let d = c ^ 0xFF;` is known to the ordinary solver, but to the bit-vector solver `d` is just a free
32-bit variable. Put `d == c ^ 0xFF` in `A`. The same holds for a local that names a literal,
such as `h` in the exercise: its value goes in `A` too. Placeholders: `c d: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(chan(d, 0) == 0xFF - chan(c, 0)) by (bit_vector);` | ✗ unknown |
| off R2 `assert(chan(d, 0) == 0xFF - chan(c, 0)) by (bit_vector) requires d == c ^ 0xFF;` | ✗ postcondition `chan(d, 0) == 0xFF - chan(c, 0),` |

The probe fails with "bitvector assertion not satisfied".

### Whole-word arithmetic

**R3 · exec `x.wrapping_add(y)`** changes the **context**: it adds no overflow goal, and its result
is the sum modulo `2^32` (`2^64` for `u64`), which is what a hardware adder gives. In the `requires`
of a bit_vector assert write the same call, `d == c.wrapping_add(1)`: after
`let d = c.wrapping_add(1);` the ordinary solver does not match `d` with the prelude's `add(c, 1)`.
A whole-word add is one adder, so a carry out of channel 0 runs into channel 1. Placeholders:
`c: u32`.

| Experiment | Verifier |
|---|---|
| probe `let bad = c + 1;` | ✗ overflow `let bad = c + 1;` · ✘ `c + 1 < 4294967296` |
| probe `assert(d == add(c, 1));` | ✗ unknown |
| probe `assert(chan(d, 1) == chan(c, 1)) by (bit_vector) requires d == c.wrapping_add(1);` | ✗ unknown |
| off R3 `assert(chan(d, 0) == (chan(c, 0) + 1) % 0x100) by (bit_vector) requires d == c.wrapping_add(1);` | ✗ postcondition `chan(d, 0) == (chan(c, 0) + 1) % 0x100,` |

The third probe is the carry: for `chan(c, 0) == 0xFF` the `+ 1` changes channel 1. In the
exercise this is why `a.wrapping_add(add_v)` is wrong for fields 1, 2 and 3.

### Four fields, four facts

**R4 · `forall|i: u32| i < 4 ==> P(i)` in an `ensures`** changes the **goal list** into four goals
`P(0)`, …, `P(3)`: with `i < 4` on an unsigned type the solver splits the cases by itself. One fact
per value is enough, with no `assert forall`. Leave out one value's fact and the clause fails.
Here `!c` flips every bit of `c`. Placeholders: `c d: u32`, `d = !c`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(chan(d, 2) == 0xFF - chan(c, 2)) by (bit_vector) requires d == !c;` | ✗ postcondition `forall\|i: u32\| i < 4 ==> chan(d, i) == 0xFF - chan(c, i),` |
| probe `assert forall\|i: u32\| i < 4 implies chan(d, i) == 0xFF - chan(c, i) by { assert(chan(d, i) == 0xFF - chan(c, i)) by (bit_vector) requires d == !c, i < 4; }` | ✓ known |

The probe is the other way: one bit_vector assert with a variable index, under `assert forall`.
It also verifies, in the exercise as well.

### Worked combination

**W1 · R3 + R2 + R4:** brighten channel 0 of a pixel by one, wrapping at `2^8`, and keep channels
1 to 3. The carry is cut off by hand: clear channel 0 of `c` (`c & !0xFF`), then put back the low 8
bits of the wrapping sum. One bit_vector assert per channel, each with `d`'s definition in its
`requires`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(chan(d, 0) == (chan(c, 0) + 1) % 0x100) by (bit_vector) requires d == (c & !0xFFu32) \| (c.wrapping_add(1) & 0xFF);` | ✗ postcondition `chan(d, 0) == (chan(c, 0) + 1) % 0x100,` · ✘ `chan(d, 0) == (chan(old(c), 0) + 1) % 256` |
| off W1 `assert(chan(d, 2) == chan(c, 2)) by (bit_vector) requires d == (c & !0xFFu32) \| (c.wrapping_add(1) & 0xFF);` | ✗ postcondition `forall\|i: u32\| 1 <= i < 4 ==> chan(d, i) == chan(c, i),` · ✘ `chan(d, i) == chan(old(c), i)` |

The exercise needs every field at once, so it cannot cut one carry by hand per field with a single
add. With `H` it clears the top bit of every field in both operands first: then each field's sum is
below `2^16`, and no carry leaves the field. The top bit of each field is then repaired with `^`.
The asserts are W1's, one per field, at 16 bits in a `u64`.

## Part 2 · `lemma_lane_isolated`

Statement: if `after` is the result of a masked fetch-and-add of `add_v` on `before` (the `forall`
in the `requires` is `masked_fetch_add`'s `ensures`) and field `j` of `add_v` is 0, then field `j`
is unchanged: `lane(after, j) == lane(before, j)`. So a client that adds only into its own field
cannot change another client's field.

**W2 · R1 + R4:** if every channel of `d` is the channel of `c` plus a full turn `0x100`, modulo
`0x100`, then channel `j` of `d` is channel `j` of `c`. The solver instantiates the `forall` at `j`
by itself (the probe). What it lacks is "a channel is below `2^8`" for the variable `j`, which is
R1's bound.

| Experiment | Verifier |
|---|---|
| probe `assert(chan(d, j) == (chan(c, j) + 0x100) % 0x100);` | ✓ known |
| off W2 `assert(chan(c, j) < 0x100) by (bit_vector);` | ✗ postcondition `chan(d, j) == chan(c, j),` |

The lemma is W2 with `+ lane(add_v, j)`, which is `+ 0`, in place of `+ 0x100`.

## Part 3 · `lemma_plain_add_leaks`

Statement: `exists|before: u64, add_v: u64| lane(add_v, 1) == 0 && lane(add(before, add_v), 1) !=
lane(before, 1)`. `add(x, y)` is the prelude's spec add on `u64`: the sum modulo `2^64`, the plain
64-bit FETCH_ADD (`x.wrapping_add(y)` in exec code). So some add whose field 1 is 0 still changes
field 1: Part 2's isolation fails without the mask. The `#[trigger]` on `lane(add(before, add_v),
1)` is frozen: an `exists` needs a trigger term, and Verus finds none by itself here ("Could not
automatically infer triggers").

**R5 · a goal `exists|c: u32| P(c)`** changes the **goal**: the verifier does not search for a
witness. It proves the `exists` once `P(w)` is known for one value `w`, every conjunct of `P`,
together with a term matching the trigger. Placeholders: the guide's pixel, a pixel whose channel
2 is full and channel 0 empty, witness `0xFF_0000`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|c: u32\| chan(c, 2) == 0xFF && chan(c, 0) == 0);` | ✗ unknown |
| probe `assert(chan(0xFF_0000, 0) == 0);` | ✗ unknown |
| off R5 `assert(chan(0xFF_0000, 0) == 0) by (bit_vector);` | ✗ postcondition `exists\|c: u32\| chan(c, 2) == 0xFF && chan(c, 0) == 0,` |

The second probe: even at a literal, a channel means nothing to the ordinary solver (R1), so each
conjunct needs `by (bit_vector)`. Off R5, the witness has channel 2 but not channel 0, and the
`exists` fails.

In the exercise the witness is R3's carry: a word whose field 0 is all ones plus 1. One assert,
`by (bit_vector)`, states the whole body at the witness: `lane(add_v, 1) == 0` and the changed
field 1. That assert contains `lane(add(before, add_v), 1)` at the witness, the trigger term. With
only the inequality the `exists` still fails; with a witness that does not carry (`before = 0`) the
assert itself fails, "bitvector assertion not satisfied".

## Traps

- **A plain `a.wrapping_add(add_v)` carries across fields** (R3). Field 0 comes out right, and
  the asserts for fields 1, 2, 3 each give "bitvector assertion not satisfied".
- **The bit-vector solver sees only its own `requires`** (R2). Leave out `r`'s definition, or the
  value of a local `h`, and it reports "bitvector assertion not satisfied" although the formula is
  right. Writing the literal `0x8000_8000_8000_8000u64` inline instead of `h` also works.
- **Write the wrapping sum in a `requires` as the exec call**, `(a & !h).wrapping_add(add_v &
  !h)`. With `add(a & !h, add_v & !h)` the ordinary solver cannot prove the `requires`: "requires
  not satisfied" (R3).
- **`&`, `>>`, `^`, `!` mean nothing to the ordinary solver.** An assert about them without
  `by (bit_vector)` is "assertion failed", and even `lane(x, j) < 0x1_0000` is unknown (R1).
- **No `assert forall` is needed** for `forall|k: u64| k < 4 ==> …`: four asserts, `k = 0` to `3`,
  close it (R4). The variable-`k` form under `assert forall` also verifies.
- **`word` is written once.** Read `a = *word` first, compute, then `*word = r;` and return `a`.
  The `ensures` says `old_v == *old(word)`: return the old value, not the new one.
- **An `exists` needs every conjunct at the witness** (R5). In `lemma_plain_add_leaks`,
  `lane(add_v, 1) == 0` at the chosen `add_v` is part of the assert, by (bit_vector) like the rest.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about a spec fn of `>>` and `&` | `assert(chan(c, i) < 0x100) by (bit_vector);` | R1 |
| a bit fact about an exec local `d` | `assert(F) by (bit_vector) requires d == <d's definition>;` | R2 |
| a sum that wraps like hardware | exec `x.wrapping_add(y)`; in `requires` the same call, not `add(x, y)` | R3 |
| `forall\|k: u64\| k < 4 ==> P(k)` | one assert per `k = 0, 1, 2, 3`, no `assert forall` | R4 |
| … or with a variable index | `assert forall\|k: u64\| k < 4 implies P(k) by { assert(P(k)) by (bit_vector) requires …, k < 4; }` | R4 |
| change one byte of a word, keep the rest | `(c & !0xFF) \| (new & 0xFF)` and one assert per byte | W1 |
| per-field add, no carry between fields | clear each field's top bit (`& !h`), `wrapping_add`, repair the top bits with `^` | Part 1 |
| prove `exists\|x\| P(x)` | `assert(P(w)) by (bit_vector);` at one chosen `w`, all conjuncts | R5 |
| a carry out of field 0 into field 1 | `add(0xFFFF, 1)`: field 1 goes from 0 to 1 | R3, Part 3 |
| field `j` is below `2^16` | `assert(lane(x, j) < 0x1_0000) by (bit_vector);` | R1, W2 |
| a 16-bit field of `x` | `lane(x, k) = (x >> 16k) & 0xFFFF`, `k < 4` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
