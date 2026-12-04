# H099 · DNS name decompression: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R1's step
sits in the guide's spec fn `chain`). Toggle its step, save, and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, loop isolation, `u8`/`usize`, slices and their view `m@`, `Vec`, `push` and `v@`,
`Seq`, `seq![..]` and `subrange`, `spec fn`, `proof fn`, `Option` and `match`, `&mut` parameters
with `old`/`final`. From H094: the loop invariant "decoded so far, then the decoding of the rest"
with a `match` on an `Option`, and a push loop that appends to `out` with a ghost snapshot. From
M170: the overflow-safe "fits" test `len >= n - pos` in place of `pos + 1 + len > n`.
**New here:** a lexicographic `decreases a, b` on a spec fn, on a `while` loop and on a proof fn,
a cursor loop that jumps **backward**, the cap on the output with an early exit justified by a
lemma, and (optional, R5) a mask-and-shift field read bridged by `by (bit_vector)` with a
`requires`.

**Terms.** *DNS* (the Domain Name System, RFC 1035) maps names such as `www.example.com` to
addresses. In a DNS message a name is a run of *labels*: a *length byte* `L` in `1..=63`, then `L`
bytes (`3www`), and a byte `0` ends the name. *Message compression* (RFC 1035 §4.1.4) replaces the
tail of a name by a two-byte *pointer*: a first byte `c >= 0xC0` (its top two bits are `11`) and a
second byte `d`, pointing to the offset `t = (c - 0xC0) * 256 + d` (the low 14 bits) where the rest
of the name is written. Length bytes `64..=191` are invalid. A *segment* is the part of a name read
from one offset (the start, or a pointer's target) up to its `0` or its pointer. *Decompression*
expands a name to its uncompressed *wire form*: every length byte and label, then the `0`. RFC 1035
§2.3.4 limits that form to 255 bytes.

| Value | Meaning |
|---|---|
| `m: &[u8]`, `m@` | the message, at most 512 bytes (DNS over UDP); `m@` is it as a `Seq<u8>` |
| `name_at(m, pos, bound)` | the expanded name read from `pos`, where `bound` is the start of the current segment; `None` when malformed or past the end of `m` |
| the backward rule | a pointer is followed only when its target `t < bound`; the target then becomes the new `bound`. Stricter than RFC 1035 (which allows any earlier offset) |
| `decompress(m, start)` | `name_at(m@, start, start)` when it is `Some` with at most 255 bytes, else `None` |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H099` checks that.
To try a step of the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| could not prove termination | at a recursive call (spec fn or proof fn), the `decreases` measure is not shown smaller: here, a back-link moves the position backward, so the second component alone grows | put the component that a jump makes smaller first: `decreases bound, s.len() - i` (R1, R4) |
| decreases not satisfied at end of loop | a pass of the loop does not make the measure smaller: a jump back with `n - pos` alone, or a jump to `t == bound` that leaves `bound` unchanged | `decreases bound, n - pos` (R2), and follow a pointer only when `t < bound` |
| invariant not satisfied at end of loop body | one pass does not give an invariant again: here, the cap on `out` without the early exit, or a jump that `name_at` does not take | the early exit (W1), or the exact test of the spec |
| postcondition not satisfied … at this exit | at that return the context does not give the `ensures`: the "so far, then the rest" invariant is missing (R3), the cap on `out` is missing (W1), or the early `None` lacks the fact that the rest is not empty | the invariant, or the lemma call before the return |
| precondition not met: index in bounds for this access | `m[pos]` or `m[pos + 1]` is not known to be in range | restate `n == m.len()`; test that two bytes remain before reading the second |
| possible arithmetic underflow/overflow | an exec `+` may leave `usize`: `pos + 1 + l` (the bound `m.len() <= 512` is not known in the loop), or `out.len() + 1 + l` without the cap on `out` | test `l >= n - pos`; keep `out.len() < 255` in the invariant |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires` | add the missing range to `requires` (R5) |
| note: while loop: not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus stopped listing failures after a loop failure | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes a parameter `s` as `old(s)`, `s + extra` on sequences as
`s.add(extra)`, `v@` as `v.view()`, the payload `e->0` of an `Option` as `e.0`, and `r matches
Some(v) && …` as its parts (`r is None` is the ✘ of a `None` arm).

---

## Part 1 · `decompress`

Statement: return `name_at(m@, start, start)` when it is `Some` and at most 255 bytes long, and
`None` otherwise, without panicking. The loop keeps a cursor `pos`, the start `bound` of the
current segment, and the bytes `out` written so far.

### Two measures, in order

**R1 · `decreases a, b` (lexicographic) on a recursive spec fn** changes the **goal list**: each
recursive call must make the pair smaller in order: `a` smaller, or `a` the same and `b` smaller.
`b` may grow when `a` shrinks. In the guide's `chain` a back-link moves `i` backward
(`s.len() - i` grows) but makes `bound` smaller, and a data byte keeps `bound` and moves `i`
forward. In the exercise this is the frozen `decreases bound, m.len() - pos` of `name_at`, and the
same measure on `lemma_name_nonempty` (R4). Placeholders: the guide's `chain(s, i, bound)`, a
chain of data bytes `1..=127` ended by `0`, with one-byte back-links `b >= 128` to offset `b - 128`.

| Experiment | Verifier |
|---|---|
| off R1 `bound,` | ✗ termination `chain(s, s[i] - 128, s[i] - 128)` |

**R2 · `decreases a, b` on a `while` loop** changes the **goal list** the same way: at the end of
every pass that goes round again the pair must be smaller in order, and only `break` and `return`
paths are exempt. A loop that follows `chain` steps `pos` forward on a data byte (`bound`
unchanged) and on a back-link sets `pos = bound = target`, smaller than the old `bound`. In the
exercise a label is the forward step and a pointer the jump. Placeholders: `r2_walk(s, first)`,
which only follows the chain.

| Experiment | Verifier |
|---|---|
| off R2 `bound,` | ✗ termination `while pos < n` |

The second component needs no range invariant: in a pass that jumps, `bound` shrinks and
`n - pos` may be anything; in a pass that steps, `pos` stays at most `n` by the fits test. In the
exercise, too, `n == m.len()` is the only restated fact the loop needs.

### Written so far, then the rest, across a jump

**R3 · the invariant `g(whole) == match g(rest) { Some(t) => Some(out@ + t), None => None }`**
changes the **goal list**: it is H094's "decoded so far, then the rest", where the rest is now
`chain` at `(pos, bound)` and both move at a back-link. At a back-link `chain` at `(pos, bound)`
unfolds by itself to `chain` at the target with the target as the new bound, so the jump keeps the
invariant with nothing to add (the probe). Each `return` reads its answer off one unfolding at
`(pos, bound)`: at `0` the rest is empty, and after the loop the context has only `pos >= n` (no
invariant gives `pos <= n`, so `assert(pos == n)` fails there), which is enough: the rest is
`None`. In the exercise `g` is `name_at` and a label adds `m@.subrange(pos, pos + 1 + l)` to
`out@`; `(a + b) + c == a + (b + c)` is known with no step. Placeholders: `r3_collect(s, first)`,
`out: Vec<u8>`.

| Experiment | Verifier |
|---|---|
| off R3 `chain(s@, first as int, first as int) == match chain(s@, pos as int, bound as int) { Some(t) => Some(out@ + t), None => None },` | ✗ postcondition `return Some(out);` · ✗ postcondition `return None;` · ✗ postcondition `None => r is None,` · ✘ `v.view() =~= t` · ✘ `r is None` |
| probe `assert(chain(s@, pos as int, bound as int) == chain(s@, b - 128, b - 128));` | ✓ known |

Without it, every return fails: `return Some(out)` (✘ on `v.view() =~= t`), the `return None` of a
bad back-link and the final `None` (✘ on `r is None`). The exercise shows the same three.

### Worked combination: a cap and an early exit

**W1 · R2 + R3 and a cap:** collect the chain, but answer `None` when it has more than 100 data
bytes. The invariant `out.len() <= 100` lets the final `return Some(out)` meet the cap, and the
early exit `if out.len() == 100 { return None; }` before a push keeps that invariant: a 101st data
byte means the whole result is longer than 100, whatever the rest is.

| Experiment | Verifier |
|---|---|
| off W1 `out.len() <= 100,` | ✗ postcondition `return Some(out);` · ✘ `r is None` |
| off W1 `if out.len() == 100 { return None; }` | ✗ invariant maintained `out.len() <= 100,` |

The exercise caps at 255 with the final `0` still to come, so its invariant is `out.len() < 255`
and its early exit tests `out.len() + 1 + l >= 255` before appending a label. Returning `None`
there is right only because the rest of the name is at least one byte: call
`lemma_name_nonempty` at the label's end (`pos + 1 + l`, same `bound`) before that `return None`.
Without the cap the exercise shows one more error than W1's row: "possible arithmetic
underflow/overflow" on `out.len() + 1 + l` (printed twice, for 32-bit and 64-bit `usize`), since
`out.len()` is then unbounded.

## Part 2 · `append_label` (milestone)

Statement: append the `1 + l` bytes of `m` from `pos` (a length byte and its label) to `out`:
`final(out)@ == old(out)@ + m@.subrange(pos, pos + 1 + l)`. It is H094's push loop: a ghost
snapshot `let ghost base = out@;`, a cursor `j` from `pos`, and the invariants `pos <= j <= pos +
1 + l`, the `requires` restated, and `out@ == base + m@.subrange(pos, j)`. The push needs no `=~=`
step. Without the snapshot invariant: "postcondition not satisfied". Without the restated
`requires`: "possible arithmetic underflow/overflow" on the guard `j < pos + 1 + l` and "precondition
not met: index in bounds for this access" on `m[j]`. Without `pos <= j <= pos + 1 + l`:
"postcondition not satisfied" and "invariant not satisfied at end of loop body" on the snapshot
invariant.

## Part 3 · `pointer_target` (milestone)

Statement: for `hi >= 0xC0`, return `(hi - 0xC0) * 256 + lo` as a `usize`, which is below
`0x4000`. The arithmetic form `((hi - 0xC0) as usize) * 256 + lo as usize` verifies with no step,
so R5 is **optional**: no solution needs it. Real resolvers write the mask-and-shift form, and
that form needs R5.

### A bit-level field read (optional)

**R5 · `assert(F) by (bit_vector) requires A;`** changes the **context**: `&`, `<<` and `|` have no
arithmetic meaning, and this assert gives `F`, proved by the bit-vector solver from `A` alone (the
function's `requires` are not visible inside). Without the `requires` the solver does not know the
top bits, and `F` is false for some byte (the probe). In the exercise `F` is
`((hi & 0x3F) as u16) << 8 | lo as u16 == ((hi - 0xC0) as u16) * 256 + lo as u16` under
`hi >= 0xC0`. Placeholders: an IPv4 flags-and-fragment-offset pair `b0 b1` with flags `010` (Don't
Fragment), so `0x40 <= b0 < 0x60`, and the 13-bit offset `(b0 - 0x40) * 256 + b1`.

| Experiment | Verifier |
|---|---|
| probe `assert(((b0 & 0x1F) as u16) << 8 \| b1 as u16 == ((b0 - 0x40) as u16) * 256 + b1 as u16) by (bit_vector);` | ✗ assertion `by (bit_vector);` |
| off R5 `assert(((b0 & 0x1F) as u16) << 8 \| b1 as u16 == ((b0 - 0x40) as u16) * 256 + b1 as u16) by (bit_vector) requires 0x40 <= b0 < 0x60;` | ✗ postcondition `o == (b0 - 0x40) * 256 + b1,` |

The probe's error reads "bitvector assertion not satisfied". In the exercise, without the assert
both postconditions fail (`t == …` and `t < 0x4000`).

## Part 4 · `lemma_name_nonempty` (milestone)

Statement: `name_at(m, pos, bound) matches Some(s) ==> s.len() >= 1`. `name_at` unfolds one level
by itself: the `0` case gives one byte, and a label adds its own `1 + L` bytes whatever the rest
is. Only a pointer passes the whole answer on to `name_at(m, t, t)`, where the hypothesis is needed.

### Induction along the chain

**R4 · a recursive proof fn with `decreases a, b`** changes the **context**: a call where the pair
is smaller gives the lemma's `ensures` there, the induction hypothesis. Each case that needs it calls
the lemma at the same arguments the spec fn recurses on: for the guide's `chain`, `(pos + 1,
bound)` at a data byte and `(target, target)` at a back-link. The guide's lemma: bytes appended
after `s` do not change a chain that `s` already reads to its end. In the exercise only the pointer
case calls, at `(t, t)` with `t = (m[pos] - 0xC0) * 256 + m[pos + 1]`. The rest of `name_at`'s
case test (`0 <= pos < m.len()`, `m[pos] >= 0xC0`, `pos + 1 < m.len()`) may be spelled out or
left out; `if 0 <= t < bound { lemma_name_nonempty(m, t, t); }` alone is enough. Without
`0 <= t`, outside the pointer case `t` may be negative, and Verus reports "could not prove
termination" at the call. Placeholders: `r4_extend(s, extra, pos, bound)`.

| Experiment | Verifier |
|---|---|
| off R4 `r4_extend(s, extra, pos + 1, bound);` | ✗ postcondition `chain(s + extra, pos, bound) == chain(s, pos, bound),` · ✘ `chain(old(s), old(pos), old(bound)) is None` |
| off R4 `r4_extend(s, extra, s[pos] - 128, s[pos] - 128);` | ✗ postcondition `chain(s + extra, pos, bound) == chain(s, pos, bound),` · ✘ `chain(old(s), old(pos), old(bound)) is None` |

`(s + extra)[pos] == s[pos]` for `pos < s.len()` is known with no step, so each case needs only its
call.

## Traps

- **`n - pos` alone is not a measure.** A pointer moves `pos` backward. `decreases bound, n - pos`
  works because a pointer makes `bound` smaller; the order of the pair matters.
- **The backward rule is `t < bound`, not `t <= bound`.** A pointer to its own segment's start
  loops forever; accepting it gives "decreases not satisfied at end of loop", and the invariant
  fails too, because `name_at` answers `None` there.
- **`bound` is the start of the segment, not the pointer's position.** It changes only at a
  pointer (to the target), never at a label.
- **`pos + 1 + l > n` is the CVE overflow pattern.** Test `l >= n - pos`: inside the loop the
  bound `m.len() <= 512` is not known (loop isolation), so the sum may overflow `usize`.
- **The second pointer byte may not exist.** Test `n - pos < 2` before reading `m[pos + 1]`.
- **Length bytes `64..=191` are invalid**, not labels and not pointers: answer `None`.
- **The final `0` belongs to the name**, so it counts toward the 255 bytes. With `out.len() < 255`
  in the invariant, the `0` case needs no test.
- **The early `None` needs a reason.** `out.len() + 1 + l >= 255` means the whole is too long only
  because the rest is at least one byte: that is `lemma_name_nonempty`.
- **`&`, `<<`, `|` mean nothing arithmetic** without `by (bit_vector)`, and the bit-vector solver sees
  only the assert's own `requires`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a recursion that jumps back | `decreases bound, s.len() - i` (the component a jump shrinks first) | R1 |
| a loop that jumps back | `decreases bound, n - pos`, and `pos = t; bound = t;` only when `t < bound` | R2 |
| "written so far, then the rest" across jumps | `invariant g(whole) == match g(m@, pos as int, bound as int) { Some(t) => Some(out@ + t), None => None }` | R3 |
| induction along the chain | `proof fn l(…) decreases bound, s.len() - pos`, then `l(…, t, t)` in the jump case | R4 |
| a mask-and-shift field (optional) | `assert(((b & 0x3F) as u16) << 8 \| lo as u16 == ((b - 0xC0) as u16) * 256 + lo as u16) by (bit_vector) requires b >= 0xC0;` | R5 |
| a cap on the output | `invariant out.len() < CAP`, and `return None` before a write that would reach it | W1 |
| a label that fits | `if l >= n - pos { return None; }` | M170 |
| append a range with a snapshot | `let ghost base = out@;` then `invariant out@ == base + m@.subrange(pos as int, j as int)` | H094 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
