# E116 · Little-endian page header field: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u8`/`u16`/`usize`, `Vec` and its view
`v@`, `spec fn`. E025 (*Clamp all in place*): `v.set` and `old(v)`/`final(v)` on a `&mut Vec`.
E044 (*Narrowing casts*): `e as u8` is exact only when `e` is known to fit. **New here:** a
16-bit field stored as two bytes, least significant first (little-endian); reading it with
widening casts and writing it with `%` and `/` by 256; and a **frame clause**, the `forall` that
says every other byte of the page is unchanged. This topic's field encoding `le16` is introduced
here.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E116` checks that.
To try a variant of the exercise, edit a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied, pointing at `v[i]` (into `std_specs/vec.rs`) | a read `v[i]` where `i < v.len()` is not known | a `requires` that bounds the index (R1) |
| possible arithmetic underflow/overflow | an exec `+` or `*` may leave its type's range: `i + 1` on a `usize`, or `4 * n` in `u8` | a bound from `requires` (R1), or widen first (R2) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at the return the verifier does not know that clause: a wrong byte, a byte in the wrong place, or a cast whose value is unknown | compare each written byte with the clause (R3, R4) |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast `e as u8` whose `e` may not fit, shown next to a real failure; its value is then unknown | reduce first: `(e % 256) as u8`, or divide (R3) |
| integer literal out of range U(8) | a literal such as `256` meets a `u8` operand. Verus stops before verifying | widen the byte first: `b as u16` (R2) |
| error[E0308]: mismatched types | a `u8` expression returned where a `u16` is due | widen each byte, not the result |
| assertion failed | the asserted fact is not known at that point | the step that would supply it |

In the ✔/✘ tree `final(v)` is `mut_ref_future(old(v))`, `old(v)` is `mut_ref_current(old(v))`, a
by-value parameter `i` is `old(i)`, and `v[k]` is `v.view().index(k)`.

---

## Part 1 · `read_u16`

Statement: a storage page is a `Vec<u8>` `p`, and `p@` is its bytes as a `Seq<u8>`. A 16-bit header
field at byte offset `off` (the number of slots, the start of the free space, a slot's offset or
length) is stored **little-endian**, least significant byte first, so its value is
`le16(p@, off) = p@[off] + 256 * p@[off + 1]`, defined over the integers. `le16` is a
non-recursive `spec fn`, so its body is known wherever it is used: no step unfolds it. Return that
value as a `u16`, given `off + 1 < p.len()`.

### Reading a byte

**R1 · `v[i]` on a `Vec`** changes the **goal**: it adds `i < v.len()`, reported as "precondition
not satisfied" when it is not known. Afterwards the byte read is `v@[i]`. The index `i + 1` is
itself an exec sum on a `usize`, with its own overflow goal. A `requires` such as
`i + 1 < v.len()` settles both: `v.len()` is a `usize`, so `i + 1` is below its maximum.
Placeholders: `v: &Vec<u8>`, `i: usize`, the byte after `i`.

| Experiment | Verifier |
|---|---|
| off R1 `i + 1 < v.len(),` | ✗ precondition `v[i + 1]` · ✗ overflow `v[i + 1]` |
| probe `let y = v[i + 2];` | ✗ precondition `let y = v[i + 2];` |

In the exercise the `requires` is `off + 1 < p.len()`: both bytes of the field are in bounds.

### Arithmetic in a wider type

**R2 · a widening cast `b as u16`** changes the **context** exactly: `b as u16 == b`, so the byte's
range (at most 255) is still known, and arithmetic done in `u16` has room. In `u8` itself a product
overflows, and the literal `256` does not even fit. Placeholders: a slotted page whose directory of
`n: u8` slots, 4 bytes each, follows a 4-byte header, so it ends at byte `4 + 4 * n`.

| Experiment | Verifier |
|---|---|
| probe `assert((n as u16) <= 255);` | ✓ known |
| probe `let bad: u8 = 4 * n;` | ✗ overflow `let bad: u8 = 4 * n;` · ✘ `4 * n < 256` |

In the exercise both bytes are widened, and the largest value is `255 + 256 * 255 == 0xFFFF`,
exactly `u16::MAX`. Widen each byte, not the finished sum: `(p[off] + 256 * p[off + 1]) as u16`
is computed in `u8` and is rejected.

## Part 2 · `write_u16`

Statement: store `x: u16` at offset `off` of the page `p: &mut Vec<u8>`, given `off + 1 < p.len()`.
Afterwards the page has the same length, `le16(final(p)@, off) == x`, and every byte other than
`off` and `off + 1` is the byte it was (the frame clause). `old(p)` is `p` at entry and `final(p)`
is `p` at return.

### Splitting a value into bytes

**R3 · `/` and `%` by a literal, then `as u8`** change the **context**: for a literal `k`,
`x == k * (x / k) + x % k` and `0 <= x % k < k` are known, and a bound on `x` gives a bound on
`x / k`. A narrowing cast `e as u8` is exact only where `e` is known to fit, so the remainder can
always be cast and the quotient once it is known to be below 256. A bare `x as u8` is **not**
known to be `x % 256`. Placeholders: `x: u16` split into hundreds `x / 100` and the rest
`x % 100`, with `x < 25600` so that the hundreds fit in a byte.

| Experiment | Verifier |
|---|---|
| off R3 `x < 25600,` | ✗ postcondition `100 * r.0 + r.1 == x,` |
| probe `assert(x / 100 < 256);` | ✓ known |
| probe `assert((x as u8) == x % 256);` | ✗ unknown |

In the exercise `k = 256`. For a `u16` the quotient `x / 256` is below 256 with no `requires`.

### Writing a byte

**R4 · `v.set(i, b)`** changes the **goal**, then the **context**: it adds `i < v.len()`, and
afterwards `v@` is the previous `v@` with entry `i` replaced by `b`: the same length, every other
entry unchanged. In `ensures`, `old(v)` is `v` at the start and `final(v)` is `v` at the return.
Placeholders: `v: &mut Vec<u8>`, a flag byte at `i` set to 1.

| Experiment | Verifier |
|---|---|
| off R4 `v.set(i, 1);` | ✗ postcondition `final(v)[i as int] == 1,` · ✘ `(mut_ref_future(old(v))).view().index(old(i)) == 1` |
| probe `assert(v@ =~= old(v)@.update(i as int, 1));` | ✓ known |

### The frame clause

**R5 · `ensures forall|k: int| 0 <= k < old(v).len() && k != i ==> final(v)[k] == old(v)[k]`**
changes the **goal list** of the function that states it, and the **context** of its callers.
Inside the function it is one more goal, which `v.set` proves with no step (R4). For a caller it
is everything: after a call `f(&mut v)`, the caller knows about `v` only what `f`'s `ensures` say.
Without the frame clause, a second call forgets the byte the first call wrote. Placeholders:
`r5_put` writes one byte, and `r5_caller` writes byte 0 and then byte 5 of an 8-byte page.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|k: int\| 0 <= k < old(v).len() && k != i ==> final(v)[k] == old(v)[k],` | ✗ postcondition `final(v)[0] == 7,` · ✘ `(mut_ref_future(old(v))).view().index(0) == 7` |
| probe `assert(v[3] == old(v)[3]);` | ✓ known |

Byte 5 survives either way: it was written by the last call. In the exercise the frame clause is
part of the frozen spec. Your two `set`s prove it; the slotted-page problems, which write
`nslots`, `free_end` and slot entries one after another, rely on it.

### Worked combination

**W1 · R3 + R4 + R5:** store `x: u16`, `x < 100`, as two decimal digits, the tens at byte `i` and
the ones at byte `i + 1` (as a real-time clock chip stores minutes), leaving every other byte
alone. Both digits fit in a `u8` (R3), each is one `set` (R4), and the frame clause holds because
each `set` changes only its own byte (R5).

| Experiment | Verifier |
|---|---|
| off W1 `v.set(i, (x / 10) as u8);` | ✗ postcondition `10 * final(v)[i as int] + final(v)[i + 1] == x,` |
| off W1 `v.set(i + 1, (x % 10) as u8);` | ✗ postcondition `10 * final(v)[i as int] + final(v)[i + 1] == x,` |

The exercise is the same shape in base 256, with the low byte first.

## Traps

- **Little-endian puts the low byte first.** `p[off]` is added and `p[off + 1]` is multiplied by
  256. Swapping them reads or writes the field big-endian and fails the `le16` clause.
- **Widen each byte before multiplying** (R2). `(p[off] + 256 * p[off + 1]) as u16` is rejected
  before verification ("integer literal out of range U(8)"), and `p[off] + 256 * p[off + 1]`
  without a cast is a type error (E0308).
- **`x as u8` is not `x % 256`** (R3, E044). The cast compiles, but its value is unknown, so the
  `le16` clause fails, with the note "value may be out of range of the target type". Reduce first:
  `(x % 256) as u8`.
- **`<< 8`, `>> 8`, `|` and `&` have no arithmetic meaning** outside `by (bit_vector)`.
  `(x >> 8) as u8` fails like `x as u8`; `* 256 +` and `/ 256` need no step.
- **Both bytes must be written.** With one `set`, the other byte keeps its old value and the `le16`
  clause fails.
- **The frame clause costs nothing here, and matters later** (R5). Write only bytes `off` and
  `off + 1`; a caller of `write_u16` knows the rest of the page only through this clause.
- **`off + 1` in exec code is safe** because the `requires` bounds it by `p.len()` (R1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a byte of a `Vec`, in bounds | `v[i]` with `i < v.len()` known; its value is `v@[i as int]` | R1 |
| arithmetic on bytes without overflow | widen first: `b as u16` (exact, keeps `<= 255`) | R2 |
| the low and high byte of a `u16` | `(x % 256) as u8`, `(x / 256) as u8` | R3 |
| write one byte of a page | `p.set(i, b)` with `i < p.len()` known | R4 |
| "every other byte is unchanged" | `ensures forall\|k: int\| 0 <= k < old(p).len() && k != i ==> final(p)[k] == old(p)[k]` | R5 |
| a little-endian 16-bit field (spec) | `le16(p, off) = p[off] + 256 * p[off + 1]` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
