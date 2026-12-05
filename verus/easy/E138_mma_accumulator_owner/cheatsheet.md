# E138 · Who owns accumulator element (r, c): cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `u32`, `spec fn`,
`as int`; a tuple result `-> (r: (u32, u32))` (E030); what the verifier knows about `/` and `%` by
a literal, and does not know by a variable (E126). **New here:** reading the digits of
`4 * q + t` back with `/` and `%`, and why that needs `0 <= t < 4`; inverting an index map digit by
digit. This topic's model of a GPU fragment layout is introduced here: a warp is 32 lanes, a
layout is a pair of `int` spec fns of (lane, register), and a `MODELS:` comment names the PTX ISA
table each one re-expresses.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E138` checks that.
To try a step on the exercise itself, edit a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | the returned pair does not meet that clause, or the verifier cannot see that it does | check the formula for that part of the pair; if it is right, look for a missing range fact on a digit (R1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | every `ensures` clause, `✘` on each one not proved | look at the `✘` clauses: they say which part of the pair is wrong |
| note: function body check: not all errors may have been reported | Verus stopped after the first failed clauses; others may fail too | fix the reported ones and run again |

In the tree a parameter `r` appears as `old(r)`, and `crow(o.0 as int, o.1 as int)` as
`crow(o.0, o.1)`.

---

## Part 1 · `owner`

Statement: the model is the PTX ISA's warp-level `mma.sync` (matrix multiply-accumulate) with shape
m16n8k16, and this problem is the layout of its accumulator `C`/`D` alone: a 16 x 8 tile of 32-bit
integers spread over the 32 lanes of a warp, 4 registers per lane. Register `i` (`0 <= i < 4`) of
lane `l` (`0 <= l < 32`) holds tile element `(crow(l, i), ccol(l, i))` with
`crow(l, i) = l / 4 + 8 * (i / 2)` and `ccol(l, i) = 2 * (l % 4) + i % 2`. In PTX's words,
`groupID = laneid >> 2` (which group of 4 lanes) gives the row, plus 8 for registers c2 and c3,
and `threadID_in_group = laneid % 4` gives the column pair. Implement `owner(r, c)`: for `r < 16`
and `c < 8`, return the `(lane, register)` pair that holds element `(r, c)`. The layout is a
bijection (32 x 4 = 16 x 8 = 128), so the answer is unique. Later problems in this topic (storing
the accumulator fragment) reuse this layout.

### Reading a digit back

**R1 · `/` and `%` by a literal read a digit back** and change the **context**: for
`x = 4 * q + t` the verifier knows `x / 4 == q` and `x % 4 == t` by itself, but only when it knows
the digit is in range, `0 <= t < 4`. Without that, `x` has another split, `(q + 1, t - 4)`, which
the probe shows is just as true, and nothing says which one is meant. In the exercise each digit is
in range because of the `requires`: `c < 8` gives `c / 2 < 4`, and the lane's group `r % 8` is
below 8 by itself. Placeholders: `q t: int`.

| Experiment | Verifier |
|---|---|
| off R1 `t < 4,` | ✗ postcondition `(4 * q + t) / 4 == q,` · ✗ postcondition `(4 * q + t) % 4 == t,` · ✘ `(4 * old(q) + old(t)) / 4 == old(q)` |
| probe `assert(4 * q + t == 4 * (q + 1) + (t - 4));` | ✓ known |

### A pair with bounds on its parts

**R2 · a tuple result with bounds on its parts** changes the **goal list**: each `ensures` clause
about `p.0` or `p.1` is its own goal at the return `(a, b)`, read with `p.0 == a` and `p.1 == b`, so
the order of the pair matters. A bound on a part comes from the `requires` on the input: `x < 64`
gives `x / 8 < 8`. Without it the bound on that part is a goal the verifier cannot prove.
Placeholders: `x: u32`, split into its two base-8 digits.

| Experiment | Verifier |
|---|---|
| off R2 `x < 64,` | ✗ postcondition `p.0 < 8,` · ✘ `p.0 < 8` |
| probe `return (x % 8, x / 8);` | ✗ postcondition `8 * p.0 + p.1 == x,` · ✘ `8 * p.0 + p.1 == old(x)` |

In the exercise `o.1 < 4` holds only because `r < 16` makes the upper half `r / 8` at most 1.

### Worked combination

**W1 · R1 + R2:** who holds element `(k, n)` of the B operand of `mma.m16n8k8` (8 x 8, 2 registers
per lane)? The guide's layout is `brow(l, j) = 2 * (l % 4) + j % 2` and `bcol(l, j) = l / 4`. Read
it backwards: `bcol` is the lane's group, so the group is `n`; `k / 2` is `l % 4` and `k % 2` is the
register `j`. The lane is rebuilt from its two digits, `4 * n + k / 2`. The `requires` keep each
digit in range (R1) and bound each part of the pair (R2). The probe forgets the digit `k / 2`.

| Experiment | Verifier |
|---|---|
| off W1 `k < 8,` | ✗ postcondition `p.0 < 32,` · ✗ postcondition `brow(p.0 as int, p.1 as int) == k,` · ✘ `p.0 < 32` · ✘ `brow(p.0, p.1) == old(k)` |
| probe `return (4 * n, k % 2);` | ✗ postcondition `brow(p.0 as int, p.1 as int) == k,` · ✘ `brow(p.0, p.1) == old(k)` |

Without `k < 8` the `bcol` clause is false too (for `k = 8` the lane lands in group `n + 1`), but
Verus does not report it: it stops early ("not all errors may have been reported"), and its tree
even marks `bcol` ✔. Comment out the two reported clauses as well, and the `bcol` clause fails.

The exercise is W1 with one digit more on each side: the row splits into the lane's group and the
register's upper half, so the register, like the lane, is rebuilt from two digits.

## Traps

- **The pair is (lane, register), lane first** (R2). Swapped, the bound `o.1 < 4` fails, and so do
  the `crow` and `ccol` clauses.
- **Every digit of the input must land somewhere.** Dropping the row's upper half `r / 8` gives a
  pair that is right for rows 0 to 7 only: "postcondition not satisfied" on the `crow` clause.
- **Use the digit, not the whole number.** The lane's group is `r % 8`, not `r`: with `r` the lane
  can reach 63 and `o.0 < 32` fails.
- **No proof lines are needed.** With literal divisors the verifier reads every digit back by
  itself (R1); an `assert` adds nothing. With a variable divisor it would not (E126).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read the digits of `x = 4 * q + t` back | `x / 4` is `q`, `x % 4` is `t`: automatic, given `0 <= t < 4` | R1 |
| split `x < 64` into two base-8 digits | `(x / 8, x % 8)`, each `< 8` | R2 |
| return two values | `-> (p: (u32, u32))`, body `(a, b)`, `ensures` on `p.0`, `p.1` | R2 |
| invert a layout `(l, j) ↦ (row, col)` | match each digit of row and col with one term of the layout; rebuild `l` and `j` from their digits | W1 |
| PTX mma lane split | group `= l / 4` (PTX `laneid >> 2`), position in group `= l % 4` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
