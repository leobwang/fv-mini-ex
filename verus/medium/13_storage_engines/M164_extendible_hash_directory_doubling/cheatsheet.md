# M164 · Directory doubling in extendible hashing: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `for` loops with
invariants, `u16`/`u32`, `Vec` and its view `v@`, `Vec::push`, `spec fn`, `forall`, and
`assert(F) by (bit_vector);` for facts about bits (E029).
**New here:** a bit-vector fact with a variable shift amount and a bound passed as its `requires`,
what the bit-vector solver can and cannot see (spec fn calls yes, `let` names no), proving a bit
fact for every hash with `assert forall`, and building a `Vec` as a clone followed by an append
loop whose invariant is a sequence concatenation.

**The directory (frozen in the exercise).** Extendible hashing stores keys in buckets and keeps a
directory `dir` of `2^d` slots, each holding a bucket id; `d` is the *global depth* (`d < 8` in
this topic). A key whose `u32` hash is `h` goes to slot `h & mask(d)`, the low `d` bits of `h`:
`&` is bitwise AND, `1u32 << d` is `2^d`, and `mask(d) = 2^d - 1`, written
`((1u32 << d) - 1) as u32`. `bucket(dir, d, h) = dir[h & mask(d)]` is the bucket id the key
reaches. When a full bucket must split but its keys all agree on their low `d` bits (only one
slot points to it, so redirecting slots cannot split it), the directory **doubles**: `d` becomes
`d + 1`, and slot `i` and slot `i + 2^d` of the new directory both point to the bucket old slot
`i` pointed to, so no bucket moves yet.

```
 d = 2:   slot  00  01  10  11              d = 3:   slot 000 001 010 011 100 101 110 111
          dir    A   B   C   C      ──▶              r     A   B   C   C   A   B   C   C
 h = …1101: old slot 01 (B); new slot 101 = 01 + 4, still B
```

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M164` checks that.
To try a checkpoint on the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| bitvector assertion not satisfied | the bit-vector solver could not prove `F` from the assert's own `requires`: `F` is false at that width, or it needs a fact the solver does not see | pass the bound as `requires` (R1); write the spec fn call instead of a `let` name (R2) |
| assertion failed (at an `assert forall … by {` line) | the block does not prove the statement for an arbitrary value | the bit fact inside the block (R3) |
| assertion failed (at a plain `assert(F);` about `<<`, `>>`, `&`) | the ordinary solver knows nothing about bit operations | `by (bit_vector)` (R1) |
| postcondition not satisfied | what is known at the end does not imply that `ensures` clause | the fact or invariant that supplies it |
| `1 << clip(u32, old(d) + 1)` in the tree | `(d + 1) as u32` printed: `clip(u32, e)` is the cast of `e` to `u32` | read it as `1 << (d + 1)` |
| error[E0308]: mismatched types, expected `u32`, found `int` | stops before verification: spec `-` or `+` on a `u32` gives an `int`, which `&` or a `u32` parameter does not take | cast back: `((1u32 << d) - 1) as u32`, `mask((d + 1) as u32)` |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v@` as `v.view()`, and `old(d)` for
the parameter `d`.

---

## Part 1 · `double`

Statement: given `dir` with `dir.len() == 1u32 << d` and `d < 7`, return `r` with
`r.len() == 1u32 << ((d + 1) as u32)` and, for every `h: u32`,
`bucket(r@, (d + 1) as u32, h) == bucket(dir@, d, h)`. The second clause, taken at `h = i` for each
slot `i`, fixes every entry of `r`, so only the doubled layout passes. The spec requires `d < 7`,
not `d < 8`, so that the new depth `d + 1` still satisfies the topic's `d < 8`.

### Bit facts with a variable shift

**R1 · `assert(F) by (bit_vector) requires A;`** changes the **goal**: `F` goes to the bit-vector
solver, which knows what `>>`, `<<` and `&` do for every shift amount, but sees only `F` and `A`,
not the function's `requires`. A fact that holds only for small shift amounts (here `1u16 << k` is
0 for `k = 16`) needs the bound in `A`. A spec fn call in `F` (`top` here, `mask` in the
exercise) is unfolded for it. The ordinary solver, without `by (bit_vector)`, knows nothing about
`>>`. In the exercise the same shape gives the length: `r.len() == 2 * dir.len()` is known, but
`1 << (d + 1) == 2 * (1 << d)` is a bit fact with `requires d < 7`. Placeholders: the guide's
`top(x, k) = x >> (16 - k)`, the top `k` bits of a 16-bit key `x`, with `k <= 8`.

| Experiment | Verifier |
|---|---|
| probe `assert(top(x, k) < (1u16 << k));` | ✗ unknown |
| probe `assert(top(x, k) < (1u16 << k)) by (bit_vector);` | ✗ unknown |
| off R1 `assert(top(x, k) < (1u16 << k)) by (bit_vector) requires k <= 8;` | ✗ postcondition `top(x, k) < (1u16 << k),` |

The second probe fails because `k <= 8` is a `requires` of the function, which the bit-vector
solver does not see.

**R2 · a `let` name inside `by (bit_vector)`** changes nothing for the solver: there `a` is just
some `u16`, not `top(x, k + 1)`. Its definition reaches the solver only as a line of `A`
(`a == top(…)`), or by writing the call in `F` itself, as the exercise's `mask(d)` and
`mask((d + 1) as u32)` should be. Placeholders: `x`, `k < 8`, `a = top(x, k + 1)`, `b = top(x, k)`.

| Experiment | Verifier |
|---|---|
| off R2 `a == top(x, (k + 1) as u16),` | ✗ assertion `assert(a / 2 == b) by (bit_vector)` |
| off R2 `b == top(x, k),` | ✗ assertion `assert(a / 2 == b) by (bit_vector)` |

### A fact for every hash

**R3 · `assert forall|x: u16| P(x) by { … }`** changes the **context**: a fact about every key,
proved for one arbitrary `x` inside the block; afterwards `forall|x| P(x)` is known. Inside, the
`bit_vector` assert is about that `x`. The ordinary solver then combines it with what the
bit-vector solver cannot see: here `c.len()`, in the exercise the sequence `r@ == dir@ + dir@`.
Placeholders: `c: &Vec<u32>` with `c.len() == 256`, the key `x: u16`.

| Experiment | Verifier |
|---|---|
| probe `assert(top(x, 8) < 256);` | ✗ unknown |
| off R3 `assert(top(x, 8) < 256) by (bit_vector);` | ✗ assertion `assert forall\|x: u16\| top(x, 8) < c.len() by {` |

### Building the doubled directory

**R4 · `let mut w = a.clone();`, then pushes with the invariant `w@ == a@ + b@.subrange(0, j as int)`**
change the **goal list**: "w is `a`, then the first `j` entries of `b`". After `clone`, `w@ == a@`
is known with no step (for a `Vec` of integers). `+` on sequences is concatenation, and an `==`
between sequences in an invariant is proved element by element, so each push keeps it; at
`j = b.len()` it is `w@ == a@ + b@`. In the exercise `a` and `b` are both `dir`. Placeholders:
`a b: &Vec<u64>`.

| Experiment | Verifier |
|---|---|
| probe `assert(w@ == a@);` | ✓ known |
| off R4 `w@ == a@ + b@.subrange(0, j as int),` | ✗ postcondition `w@ == a@ + b@,` |

### Worked combination

**W1 · R1 + R2 + R3:** a radix node grows its fan-out from `2^k` to `2^(k+1)`: the new child table
`c2` gives child `j` the old entry `c[j / 2]`, and every key reaches the same entry as before.
Inside an `assert forall` over every key `x` (R3), two `bit_vector` facts about `x`, each with
`requires k < 8` (R1) and the `top(…)` calls written out (R2): the new index is in range of `c2`,
and halved it is the old index. The ordinary solver then fires the `requires`' `forall` at
`j = top(x, k + 1)`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(top(x, (k + 1) as u16) < (1u16 << ((k + 1) as u16))) by (bit_vector) requires k < 8;` | ✗ assertion `assert forall\|x: u16\| c2[top(x, (k + 1) as u16) as int] == c[top(x, k) as int] by {` |
| off W1 `assert(top(x, (k + 1) as u16) / 2 == top(x, k)) by (bit_vector) requires k < 8;` | ✗ assertion `assert forall\|x: u16\| c2[top(x, (k + 1) as u16) as int] == c[top(x, k) as int] by {` |

Without the range fact, the `requires`' `forall` (which holds only for `j < c2.len()`) cannot be
used at the new index. The exercise has the same proof shape with low bits instead of top bits,
and with `r` built first (R4); its link part (how the new slot relates to the old one) differs
from W1's "halved, it is the old index".

## Traps

- **`<<`, `>>` and `&` mean nothing outside `by (bit_vector)`.** Even `r.len() == 2 * dir.len()`
  does not give the length clause: `1 << (d + 1) == 2 * (1 << d)` is a bit fact (R1).
- **The bit-vector solver sees only its own `requires`.** `d < 7` from the function's `requires`
  must be repeated after `by (bit_vector) requires`, or the assert is "bitvector assertion not
  satisfied" (R1).
- **Write `mask(…)` calls, not `let` names, inside a bit fact** (R2). `let lo = h & mask(d);` and
  then `lo` in the assert gives "bitvector assertion not satisfied".
- **Spec `-` and `+` on a `u32` give an `int`.** `h & ((1u32 << d) - 1)` and `mask(d + 1)` are
  error E0308 (mismatched types) before verification: write `((1u32 << d) - 1) as u32` and
  `mask((d + 1) as u32)`. The shift `1u32 << d` itself needs no cast.
- **State that the old slot is below `2^d`.** A fact that says only "the new slot is the old
  slot or the old slot + `2^d`" is not enough: the solver also needs "the old slot is below `2^d`"
  to read `dir@ + dir@` at that index ("assertion failed" at the `assert forall`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a bit fact that depends on the function's `requires` | `assert(F) by (bit_vector) requires d < 7;` | R1 |
| `2^d` and `2^d - 1` as `u32` in spec code | `1u32 << d` (no cast) and `((1u32 << d) - 1) as u32` (the `as u32` is needed: spec `-` gives `int`) | R1 |
| depth `d + 1` passed to a `u32` parameter | `mask((d + 1) as u32)` (the cast is needed: spec `d + 1` is `int`) | R1 |
| a value named by `let`, inside a bit fact | write the call (`h & mask(d)`) in the assert, or add `requires lo == h & mask(d)` | R2 |
| a bit fact for every hash | `assert forall\|h: u32\| P(h) by { assert(F(h)) by (bit_vector) requires d < 7; }` | R3 |
| a copy of a `Vec` | `let mut r = dir.clone();` (then `r@ == dir@` is known) | R4 |
| "r is `a`, then `b[0 .. j)`" | `invariant r@ == a@ + b@.subrange(0, j as int)` (only `j` needs `as int`; `0` is already an `int`) | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
