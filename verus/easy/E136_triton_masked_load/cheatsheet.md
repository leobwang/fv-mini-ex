# E136 · Masked load with a fill value: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else`, `u8`/`u32`/`usize`, `Vec`
and its view `v@`, `as int`. **New here:** the bounds goal of a `Vec` read, a branch condition as
the fact that proves it, and an `ensures` whose right-hand side is an `if`. This topic's Triton
load model (a lane's offset, the mask `offs < n`, the fill value `other`) is introduced here.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E136` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied at `v[i]`, `note: failed precondition` pointing into `std_specs/vec.rs`, then `i < v.view().len()` under `diagnostics via expansion` | the read may be out of bounds: `i < v.len()` is not known there | read inside a branch whose test gives the bound (R2), or bound `i` from the `requires` (R1) |
| postcondition not satisfied on an `r == if c { A } else { B }` clause, `at the end of the function body` | some return gives a value its arm does not name: the code's test differs from `c`, or a branch returns the wrong value | make the exec test exactly `c` (R3) |
| note: recommendation not met, at a spec index `v[i as int]` | not an error by itself: a spec index outside the bounds Verus recommends. It is printed only next to a real error | fix the real error; the note goes with it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause, with parameters written `old(x)` and `v[k]` written `v.view().index(k)` | for these errors the tree is the clause itself; read it as a restatement |

---

## Part 1 · `masked_load`

Statement: the model is **one lane** of the Triton load
`tl.load(x_ptr + offs, mask=offs < n, other=other)`, with `i32` values instead of floats. In
Triton a program loads a whole block of offsets at once, and the **mask** says which lanes may
touch memory: the vector-add tutorial writes `mask = offsets < n_elements` so that the last block,
which runs past the end, reads nothing out of range. A masked-off lane gets the **fill value**
`other`. Here `x` is the buffer the pointer points into, `n` the number of valid elements
(`n <= x.len()`: the buffer may be longer, with padding after them), `offs` this lane's offset (any
`usize`, also past `x.len()`), and `other` the fill value. The result is `x[offs]` when
`offs < n`, and `other` otherwise.

### Reading inside the bounds

**R1 · reading `v[i]`** changes the **goal list**: the `Vec` index has the precondition
`i < v.len()`, so the read adds that goal. Any known facts that imply it are enough: from `i < k`
and `k <= v.len()` the verifier gets `i < v.len()` by itself, since it is linear arithmetic.
Afterwards the value read is `v@[i]`, which the `ensures` writes `v[i as int]`. Placeholders: a
table `v: &Vec<u8>` whose first `k` entries are filled, an index `i: usize`.

| Experiment | Verifier |
|---|---|
| off R1 `k <= v.len(),` | ✗ precondition `v[i]` |
| probe `assert(i < v.len());` | ✓ known |

The error also carries a `recommendation not met` note at the `ensures` clause `r == v[i as int]`:
the spec index there is out of its recommended range too. It is a note, not a second error.

### The mask as the bounds proof

**R2 · `if c { … } else { … }`** changes the **context**: `c` is known in the then branch and `!c`
in the else branch, with everything that follows from them. So a test written in the code can be
the fact a goal in its branch needs: `i < v.len()` for the read. In the else branch the fact is
missing and the same read fails. Placeholders: `v: &Vec<u8>`, `i: usize`, no `requires`.

| Experiment | Verifier |
|---|---|
| probe `assert(v.len() > 0);` | ✓ known |
| probe `assert(i >= v.len());` | ✓ known |
| probe `let bad: u8 = v[i];` | ✗ precondition `let bad: u8 = v[i];` |

In the exercise the test is the mask `offs < n`, which says nothing about `x.len()` by itself: the
`requires n <= x.len()` supplies the rest, as in R1.

### An `ensures` that is an `if`

**R3 · `ensures r == if c { A } else { B }`** puts one goal in the **goal list** at every return:
the returned value equals `A` when `c` holds and `B` when it does not. A return inside a branch is
checked with that branch's condition known (R2), so the code's test must match `c` exactly. A
looser test (the hard cap where the `ensures` says the soft cap) returns `A` in cases where the
`ensures` asks for `B`. Placeholders: `x soft hard: u32` with `soft <= hard`.

| Experiment | Verifier |
|---|---|
| off R3 `return x;` | ✗ postcondition `r == if x <= soft { x } else { soft },` |
| probe `return if x <= hard { x } else { soft };` | ✗ postcondition `r == if x <= soft { x } else { soft },` |

Without the step, the then branch falls through to `soft`, which is wrong for every `x < soft`. The
probe fails for `soft < x <= hard`.

The exercise combines the three: an `if` on the mask (R2, R3) whose then branch reads the buffer,
with the bound from the mask and the `requires` (R1).

## Traps

- **The mask is `offs < n`, not `offs < x.len()`** (R3). The buffer may be longer than `n`: a lane
  with `n <= offs < x.len()` can be read safely, but it is masked off and must get `other`. Testing
  `x.len()` passes the bounds check and fails the postcondition.
- **Reading without the test fails twice:** "precondition not satisfied" on the read (R1) and
  "postcondition not satisfied" for the masked-off lanes.
- **`x[offs]` in exec code, `x[offs as int]` in spec code.** An exec index is a `usize`; a spec
  index into `x@` is an `int`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read `v[i]` in exec code | know `i < v.len()` first, from `requires` or a test | R1 |
| a bound from two facts | `i < k` and `k <= v.len()` give `i < v.len()` with no extra step | R1 |
| use a test as a fact | `if c { … }`: `c` is known inside, `!c` in the `else` | R2 |
| return what `ensures r == if c { A } else { B }` asks | `if c { A } else { B }`, with the same `c` | R3 |
| one lane of `tl.load(p + offs, mask=offs < n, other=o)` | `offs < n` reads `x[offs]`, otherwise `o` (spec) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
