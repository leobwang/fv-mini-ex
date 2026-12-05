# E139 · A misaligned warp request touches a fifth sector: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `assert`, `int`
arithmetic, and what `exists|x: int| P(x)` means. **New here:** proving an `exists` goal by naming
a witness, proof by cases with `if`/`else`, and reusing a lemma by calling it. This topic's model of
global memory (32-byte sectors, `sector(x) = x / 32`) and of a warp's request (32 lanes reading one
byte interval) are introduced here.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E139` checks that.
To try a step of your own, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on an `exists` clause (or on `touches(…)`, whose body is one) | no term the verifier has seen is a witness it can use: it never invents one | `assert` the fact about a witness (R1); if no single witness fits every case, split (R2) |
| postcondition not satisfied in one branch of an `if` | that branch ends without proving the goal | a witness for that branch (R2) |
| precondition not satisfied, pointing at a lemma call and a `requires` line of the lemma | that `requires` is not known at the call, for these arguments | other arguments, or an `assert` before the call that supplies it (R3) |
| assertion failed | the asserted fact is not known there (or is false: a wrong witness) | check the witness by hand |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; for `touches(…)` it shows the `exists` body | an `exists` has no ✘ part to point at: the missing thing is a witness |

In the tree a parameter `base` appears as `old(base)`.

---

## Part 1 · `lemma_sector_touched`

Statement: the model is the CUDA C++ Best Practices Guide, "Coalesced Access to Global Memory",
reduced to one rule. Global memory serves a warp's request in **32-byte sectors**: byte address `x`
lies in sector `sector(x) = x / 32` (floor division, so sector `s` holds bytes `32 s` to
`32 s + 31`). There is no L1/L2 caching and no 128-byte segment rule. A **warp** is 32 threads
(**lanes**); lane `l` reads `e` bytes at `base + l * e`, so the 32 lanes together read the byte
interval `[base, base + 32 e)`. `touches(base, e, s)` says some byte of that interval lies in
sector `s`; the request costs one transaction per sector it touches. The lemma says the request
touches **every** sector between the one holding its first byte, `base / 32`, and the one holding
its last byte, `(base + 32 e - 1) / 32`, for `base >= 0` and `1 <= e <= 16` (a lane reads at most
16 bytes, as an `int4` load does).

### A witness for an `exists`

**R1 · `assert(P(w));`** changes the **context**, and that proves an `exists` **goal**. The
verifier never searches for a witness. It proves `exists|t| P(t)` only when a term that matches the
quantifier's trigger (the `#[trigger]` term, here `block_of(t)`) already appears at some `w` with
`P(w)` known. Asserting the fact about `w` does both. Division by a literal needs no help: the
verifier knows `t == 128 * (t / 128) + t % 128` and `0 <= t % 128 < 128`, so `block_of(128 * b + 127)
== b` is known at once. Placeholders: thread blocks of 128 threads, `block_of(t) = t / 128` for a
global thread index `t`, and a block `b >= 0`, whose first thread is `128 * b`.

| Experiment | Verifier |
|---|---|
| probe `assert(block_of(128 * b + 127) == b);` | ✓ known |
| probe `assert(block_of(128 * b + 128) == b);` | ✗ unknown |
| off R1 `assert(block_of(128 * b) == b);` | ✗ postcondition `exists\|t: int\| 0 <= t && #[trigger] block_of(t) == b,` |

The second probe is a wrong witness: thread `128 * b + 128` is the first of block `b + 1`.

### A witness that depends on the case

**R2 · `if c { … } else { … }`** in a proof changes the **context** of each branch: `c` is known in
the first and `!c` in the second, and the goal must be proved at the end of each. When no single
witness works for every input, split, and give each branch its own witness. Placeholders: of the
two neighbouring blocks `b` and `b + 1`, one has an even index, but which one depends on `b`.

| Experiment | Verifier |
|---|---|
| probe `assert(block_of(128 * b) % 2 == 0);` | ✗ unknown |
| off R2 `assert(block_of(128 * b) % 2 == 0);` | ✗ postcondition `exists\|t: int\| 128 * b <= t < 128 * b + 256 && #[trigger] block_of(t) % 2 == 0,` |
| off R2 `assert(block_of(128 * b + 128) % 2 == 0);` | ✗ postcondition `exists\|t: int\| 128 * b <= t < 128 * b + 256 && #[trigger] block_of(t) % 2 == 0,` |

The probe, before the split, fails: for odd `b` the first block's index is odd.

In the exercise the natural witness is the first byte of sector `s`, `32 * s`, but it lies before
`base` when `s` is the first sector and `base` is not a multiple of 32. Then `base` itself is in
sector `s`. So the witness is `max(base, 32 * s)`, one case each.

## Part 2 · `lemma_misaligned_fifth`

Statement: the Best Practices Guide's misalignment example. Each lane reads one 4-byte word
(`e = 4`), so the warp reads 128 bytes. Aligned (`base % 128 == 0`) they fill sectors
`base / 32` to `base / 32 + 3`, four sectors. One word past a 128-byte boundary
(`base % 128 == 4`), the last 4 bytes spill into the next sector: the request touches
`sector(base) + 4`, a fifth sector, and costs one more transaction.

### Reusing a lemma

**R3 · a lemma call `l(args);`** changes the **goal list** and the **context**: `l`'s `requires` at
`args` become goals at the call, and `l`'s `ensures` at `args` are known after it. Choose the
arguments so that the `ensures` is exactly the fact you need. Placeholders: `r1_witness(b)` from R1
(block `b >= 0` has a thread), called at `b = block_of(t) + 1` to show the block after thread `t`'s
has a thread.

| Experiment | Verifier |
|---|---|
| probe `r1_witness(block_of(t) - 1);` | ✗ precondition `0 <= b,` |
| off R3 `r1_witness(block_of(t) + 1);` | ✗ postcondition `exists\|u: int\| 0 <= u && #[trigger] block_of(u) == block_of(t) + 1,` |

The probe shows the `requires` as a goal: for `t < 128`, `block_of(t) - 1` is `-1`, and the error
points at the call and at `r1_witness`'s `requires` line.

In the exercise the call's last `requires` is `base / 32 + 4 <= (base + 127) / 32`. With
`base % 128 == 4`, `base` is 4 bytes into its sector and `base + 127` is 3 bytes into the sector
four further on, and the verifier sees that by itself (division by a literal).

## Traps

- **The verifier does not invent witnesses.** An `exists` goal fails, however obvious, until a
  term at the witness appears (R1). A wrong witness fails as an `assert`, not as the postcondition.
- **One witness is not enough here.** `32 * s` lies before `base` when `s` is the first sector of a
  misaligned request; `base` is outside sector `s` for every later `s`. Split on `32 * s <= base`
  (R2).
- **Any term the verifier has seen counts as a candidate**, not only the asserted ones. Had the
  `requires` been written with `sector(base)` instead of `base / 32`, the term `sector(base)` would
  already be there and the first branch's assert would be unnecessary. That is why the frozen
  `requires` spells out the division.
- **`sector` and `touches` are open spec fns over `int`:** no overflow and no casts. `/` is floor
  division, so `(base + 32 * e - 1) / 32` is the sector of the last byte.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `exists\|x\| P(x)` | `assert(P(w));` for a witness `w` (it must mention the trigger term) | R1 |
| a witness that depends on the input | `if c { assert(P(a)); } else { assert(P(b)); }` | R2 |
| use a proved lemma | `lemma(args);` its `requires` are checked, its `ensures` known | R3 |
| the sector of byte `x` | `x / 32`; known: `x == 32 * (x / 32) + x % 32`, `0 <= x % 32 < 32` | |
| the first byte of sector `s` | `32 * s` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
