# M157 · Read a record through the slot directory: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u8`/`usize`,
`Vec` and its view `v@`, `Vec::new`/`push`, `spec fn`, `forall`.
**New here:** a byte layout read through spec fns (the slotted page), decoding a two-byte field in
exec code, instantiating a `forall` by mentioning its trigger, and a copy loop whose invariant is a
`subrange` that does not start at 0. R4 (loop isolation, first met in M037 R3) is a refresher.

**The page (frozen in the exercise).** A page `p` is `PAGE = 128` bytes. `le16(p, k)` is
`p[k] + 256 * p[k + 1]`, a little-endian `u16` (low byte first). The header holds
`nslots = le16(p, 0)` and `free_end = le16(p, 2)`. Slot `i` is 4 bytes at `HDR + 4 * i`, with
`HDR = 4`: `slot_off(p, i) = le16(p, HDR + 4 * i)` and `slot_len(p, i) = le16(p, HDR + 4 * i + 2)`.
Record `i` is the bytes `p[off .. off + len)`. The slot directory grows up from `HDR`, the records
grow down from `PAGE`, and the free space is the gap between. `wf(p)` says: the page has `PAGE`
bytes, the directory ends at or below `free_end`, `free_end <= PAGE`, and every slot's record lies
in `[free_end, PAGE)`.

```
 0        2          4                     HDR + 4*nslots   free_end              PAGE
 | nslots | free_end | slot 0 | slot 1 | … |      free      | record 1 | record 0 |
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

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M157` checks that.
To try a checkpoint on the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied (at `v[k]`, pointing into `std_specs/vec.rs`) | the index `k < v.len()` is not known there | a fact that bounds `k`: from the `requires` (R2), a fired `forall` (R3), or an invariant (R4) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | widen first (R1), or supply the bound (R4) |
| invariant not satisfied before loop | the invariant is not known to hold at the start | a fact before the loop that implies it (R3) |
| invariant not satisfied at end of loop body | one pass of the body does not keep the invariant | a stronger invariant (R4) |
| postcondition not satisfied | what is known at the end does not imply that `ensures` clause | the invariant that carries it out of the loop (R5) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| `s =~= t` followed by `datatype is opaque here` in the tree | a failed `==` between sequences, compared element by element | an invariant that states the sequence (R5) |
| note: recommendation not met (at a `subrange`) | not an error by itself: a `subrange` whose bounds are not known to be in range | it goes away with the real error's fix |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, and an exec
temporary (such as the byte `p[k]` just read) as `tmp%`.

---

## Part 1 · `get`

Statement: given a well-formed page `p` and a slot number `i < nslots(p)`, return a new `Vec<u8>`
whose bytes are record `i`:
`r@ == p@.subrange(slot_off(p@, i as int), slot_off(p@, i as int) + slot_len(p@, i as int))`.

### Reading the slot entry

**R1 · widening before arithmetic** changes the **goal**: exec `+` and `*` on `u8` must stay below
256, which the sum of two bytes need not. `p[k] as usize` is exact (the byte's value, still below
256), and in `usize` the decode `256 * hi + lo` cannot overflow. The result then equals the spec
formula over `int`, so the `ensures` needs no step. In the exercise the field is little-endian, so
the high byte is the second one. Placeholders: `p: &Vec<u8>`, `k: usize` with `k + 1 < p.len()`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u8 = p[k] + p[k + 1];` | ✗ overflow `let bad: u8 = p[k] + p[k + 1];` · ✘ `tmp% + tmp% < 256` |

**R2 · a bound from the header** changes the **context**, with no step of yours: the verifier does
linear arithmetic by itself. From `k < t[0]` and `1 + t[0] <= 64` (inside `good`) it gets
`1 + k < 64 == t.len()`, so the read `t[1 + k]` is in bounds. In the exercise, `i < nslots` and
`HDR + 4 * nslots <= free_end <= PAGE` give `HDR + 4 * i + 3 < PAGE` the same way. Placeholders: the
guide's table `t` (`t[0]` entries of one byte each, from byte 1), `k: u8`.

| Experiment | Verifier |
|---|---|
| off R2 `k < t[0],` | ✗ precondition `t[1 + k as usize]` |
| probe `assert(1 + k < t.len());` | ✓ known |

### Firing the well-formedness forall

**R3 · `assert(… ent(t@, k as int) …);`** changes the **context**. A `forall` in the context (here
inside `good`) is used only at terms that match its trigger, `#[trigger] ent(t, k)`. Reading the byte
`t[1 + k]` in exec code never writes the term `ent(t@, k)`, so the `forall` stays unused and
`e < 64` is unknown. One assert that mentions `ent(t@, k as int)` instantiates the `forall` at `k`:
the asserted conjunct is proved, and the whole instance (here also `ent(t@, k) < 64`) is known
afterwards. In the exercise the trigger is `slot_off(p, i)`, and the instance at `i` gives
`slot_off + slot_len <= PAGE`. Placeholders: `t`, `k` as in R2.

| Experiment | Verifier |
|---|---|
| probe `assert(e < 64);` | ✗ unknown |
| off R3 `assert(1 + t[0] <= ent(t@, k as int));` | ✗ precondition `t[e]` |

The probe sits above the step, so it shows the gap the step closes.

### The copy loop

**R4 · loop isolation** changes the **context** inside a loop: what was known before the loop is
**not** known in the body. That covers the `requires` and also facts about locals computed before
the loop (`n == t[0]` here; in the exercise `off + len <= PAGE`, which R3 supplied). Restate in the
invariant the fact the body needs; it holds trivially on entry. Placeholders: `t` with
`t.len() == 64` and `t[0] < 64`, `n: usize`.

| Experiment | Verifier |
|---|---|
| off R4 `n < t.len(),` | ✗ precondition `w.push(t[j + 1]);` |

**R5 · `w@ == v@.subrange(0, j as int)`** as an invariant changes the **goal list**: "w holds the
first `j` bytes of `v`". After `w.push(v[j])`, `w@` is the old `w@` with `v[j]` appended, which is
`v@.subrange(0, j + 1)`. An `==` between sequences written in an invariant (or an `assert`) is
proved element by element, so no `=~=` step is needed for that. At `j = n` the invariant is the
postcondition. Placeholders: `v: &Vec<u8>`, `n <= v.len()`.

| Experiment | Verifier |
|---|---|
| off R5 `w@ == v@.subrange(0, j as int),` | ✗ postcondition `w@ == v@.subrange(0, n as int),` |
| probe `assert(w@ == v@.subrange(0, j + 1));` | ✓ known |

### Worked combination

**W1 · R3 + R4 + R5:** copy the bytes of `t` from entry `k`'s position `e` to the end of `t`.
Before the loop, one assert names `ent(t@, k)` so that `good`'s `forall` gives `e < 64` (R3). The
loop `for j in e..64` restates `t.len() == 64` (R4) and keeps "w holds `t[e .. j)`" (R5, starting at
`e`, not 0).

| Experiment | Verifier |
|---|---|
| off W1 `assert(1 + t[0] <= ent(t@, k as int));` | ✗ invariant on entry `w@ == t@.subrange(e as int, j as int),` |
| off W1 `t.len() == 64,` | ✗ precondition `w.push(t[j]);` · ✗ invariant maintained `w@ == t@.subrange(e as int, j as int),` |
| off W1 `w@ == t@.subrange(e as int, j as int),` | ✗ postcondition `w@ == t@.subrange(ent(t@, k as int), 64),` |

Without the R3 step the loop's start fails: `t@.subrange(e, e)` is the empty sequence only when
`e <= t.len()` is known. The exercise is W1 with a two-byte decode (R1) for both ends of the range.

## Traps

- **The wf `forall` does not fire by itself.** Decoding `off` from bytes gives a formula in
  `p@[s]` and `p@[s + 1]`, never the term `slot_off(p@, i)`. Without an assert that mentions
  `slot_off(p@, i as int)`, `off + len <= PAGE` is unknown and the loop's start fails (R3).
- **Facts from before the loop are forgotten inside it** (R4). Restate `off + len <= p.len()` in the
  invariant, or `p[off + j]` is "precondition not satisfied" and `off + j` may overflow.
- **Widen each byte before arithmetic** (R1): `p[s] as usize + 256 * (p[s + 1] as usize)`. Two bytes
  added as `u8` overflow.
- **Little-endian:** the low byte comes first, so `off = p[s] + 256 * p[s + 1]`, not the other way
  round. The guide's `be16` is big-endian on purpose.
- **Spec indexes are `int`.** Write `slot_off(p@, i as int)` and `p@.subrange(off as int, …)`; `off + j`
  in spec code is already an `int`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| decode a little-endian `u16` field into `usize` | `p[s] as usize + 256 * (p[s + 1] as usize)` | R1 |
| an index bound from the header | nothing: linear arithmetic from `requires` and `wf` | R2 |
| use a `forall` at one value | `assert(F);` where `F` mentions the trigger term at that value | R3 |
| a fact from before the loop, inside it | restate it in the invariant | R4 |
| "w holds `v[a .. j)`" | `invariant w@ == v@.subrange(a as int, j as int)` (or `a + j` when `j` counts from 0) | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
