# M184 · Heartbeat echo that trusts no length field: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u8` and
`usize`, slices `&[u8]` with their view `s@`, `Vec` with `push`, `Option`, `spec fn`.
**New here:** an `Option` result whose `Some`/`None` boundary is exact (`r is Some <==> P`), a length
test before any read or subtraction, decoding a big-endian length field, a copy loop whose
invariant is a sequence concatenation `p + s@.subrange(a, a + i)`, a run of zeros as `Seq::new`.
In specs, `r is Some` says `r` is a `Some(..)`, and `r->Some_0` is the value inside it (field 0 of
the `Some` variant; meaningful only when `r is Some`), so `r->Some_0@` is the returned vector's
view.

**Words.** *TLS Heartbeat* (RFC 6520) is a keep-alive: one side sends a *request* record and the
other echoes its payload back in a *response* record. A record is `type` (1 byte: 1 = request,
2 = response) | `payload_length` (2 bytes, big-endian: high byte first, so the value is
`rec[1] * 256 + rec[2]`) | `payload` | `padding` (at least 16 bytes). The length field is written by
the sender, so an attacker can claim any value from 0 to 0xFFFF. *Heartbleed* (CVE-2014-0160,
OpenSSL 1.0.1) copied `payload_length` bytes starting at the payload without checking them against
the record's real length: a 3-byte record claiming 0xFFFF bytes leaked 64 KiB of server memory per
request. The RFC says a request whose claimed payload and padding do not fit is discarded
silently, and a response (type 2) is never answered: here both give `None`. Real padding is
random; the spec freezes it to 16 zero bytes. The RFC also caps a heartbeat message at 16384
bytes; this subset leaves the cap out.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M184` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `r is Some <==> well_formed(rec@)` | some return gives the wrong variant: a `Some` for a record that is not well formed (a missing or too loose length check), or a `None` for one that is (a check that is too strict) | make the check exactly the negation of `well_formed` (R1) |
| postcondition not satisfied, on `r is Some ==> r->Some_0@ == response(rec@)` | the bytes returned are not known to be the response: an invariant is missing or describes too little | the copy invariant (R4) and the padding invariant with the earlier part restated (R6) |
| precondition not met: index in bounds for this access | a slice read `rec[k]` with `k < rec.len()` not known there. On `rec[3 + i]` this is Heartbleed: the claimed length was never checked, or the bound is not restated in the loop | the length check (R1), the length test first (R2), the restated bound (R5) |
| possible arithmetic underflow/overflow | an exec `+` or `-` on `usize` may leave its range: `rec.len() - 19` before the length is known, or `3 + i` in a loop that does not know the bound | test the length first (R2); restate the bound (R5) |
| invariant not satisfied before loop | the invariant is false at the start: the restated bound when the length check is missing, or the padding invariant when the copy loop's invariant does not say what `v` holds | add the check (R1) or the invariant before it (R4) |
| assertion failed (on a `<<`/`\|` decode) | the default solver does not know what `<<` and `\|` compute | decode with `* 256 +` (R3) |
| note: recommendation not met (pointing into `seq.rs`) | beside a real error: an index `rec@[1]` or a `subrange` whose bounds are not known there. Information only | fix the real error next to it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `r.0.view() =~= response(old(rec).view()) ✘` | a failed `==` between sequences, compared entry by entry. `r.0` is the payload of `Some`, `old(rec)` is `rec` as passed | find the part of `v` (header, payload or padding) that no invariant describes |

In the trees `s@` is `s.view()`, `s@[k]` is `s.view().index(k)`, `rec.len()` is `length(rec)`
and `tmp%` is an operand computed earlier (`tmp% < (length(f))` is an index check).

---

## Part 1 · `heartbeat_response`

Statement: given a record `rec: &[u8]`, return `Some(v)` exactly when `rec` is a well-formed
request, and then `v@` is the response: `[2, rec[1], rec[2]]`, the `plen(rec)` payload bytes
`rec[3 .. 3 + plen(rec))`, then 16 zero bytes. Otherwise return `None`.

### Accept exactly the well-formed records

**R1 · `ensures r is Some <==> P`** changes the **goal list**. Every `return None` must prove `!P`,
a concrete reason the input is bad, and every `Some(..)` must prove `P`. So the check is not a
safety margin: a bound that is too loose returns `Some` for a bad input, and one that is too strict
returns `None` for a good one, and both fail. In the guide, `frame_ok(f)` says a frame `f` has tag
7 and its one-byte claimed length `f[1]` fits after the 2 header bytes. Placeholders: `f: &[u8]`,
`frame_ok`.

| Experiment | Verifier |
|---|---|
| probe `if f[1] as usize + 3 > f.len() { return None; }` | ✗ postcondition `r is Some <==> frame_ok(f@),` · ✘ `r is Some` |
| off R1 `if f[1] as usize > f.len() - 2 { return None; }` | ✗ postcondition `r is Some <==> frame_ok(f@),` · ✘ `2 + old(f).view().index(1) <= old(f).view().len()` |

The probe is too strict (it wants one spare byte), so it rejects a frame that `frame_ok` accepts:
the tree's `✘ r is Some` is the direction `frame_ok(f@) ==> r is Some`. Without the step the code
accepts a frame whose claimed body does not fit: that is Heartbleed's missing check.

**R2 · testing the length first** changes the **context** for the code after it. After
`if f.len() < 4 { return None; }` the verifier knows `f.len() >= 4`, so `f[0]` is in bounds and
`f.len() - 4` cannot underflow. In `A || B`, `B` is checked knowing `!A`, so
`f.len() < 4 || f[0] != 7` verifies and the other order does not. Placeholders: `f: &[u8]`, the
minimum length 4.

| Experiment | Verifier |
|---|---|
| probe `if f[0] != 7 \|\| f.len() < 4 { return None; }` | ✗ precondition `if f[0] != 7 \|\| f.len() < 4 { return None; }` · ✘ `tmp% < (length(f))` |
| probe `let early = f.len() - 4;` | ✗ overflow `let early = f.len() - 4;` · ✘ `0 <= tmp% - 4` |
| off R2 `if f.len() < 4 { return None; }` | ✗ overflow `Some(f.len() - 4)` · ✗ precondition `if f[0] != 7 { return None; }` |

The failure "precondition not met: index in bounds for this access" is a slice read (`f[k]`) whose
index is not known to be below `f.len()`.

### Decode the claimed length

**R3 · `(hi as usize) * 256 + (lo as usize)`** keeps the **context** exact: widened before the
arithmetic, the value equals `hi * 256 + lo`, and it is at most `0xFFFF`, so adding a small constant
to it on `usize` (32 or 64 bits) cannot overflow. The C idiom `(hi << 8) | lo` computes the same
number, but the default solver knows nothing about `<<` and `|`, so nothing follows from it without a
`by (bit_vector)` bridge. Placeholders: `hi lo: u8`.

| Experiment | Verifier |
|---|---|
| probe `assert(hi * 256 + lo <= 0xFFFF);` | ✓ known |
| probe `assert((((hi as u16) << 8u16) \| (lo as u16)) == hi * 256 + lo);` | ✗ unknown |

### The copy loop

**R4 · `invariant v@ == p + s@.subrange(a, a + i)`** changes the **goal list**: it says what `v`
holds after `i` passes, the part pushed before the loop (`p`) followed by the copied part. After
`v.push(s[a + i])` the verifier proves it at `i + 1` without help, because `==` between sequences
written in an invariant or `ensures` is checked entry by entry. At the end, `i = n` is the
postcondition. Placeholders: `s: &[u8]`, start `a`, count `n`, prefix `p = seq![9u8]`.

| Experiment | Verifier |
|---|---|
| off R4 `v@ == seq![9u8] + s@.subrange(a as int, a + i),` | ✗ postcondition `v@ == seq![9u8] + s@.subrange(a as int, a + n),` |
| probe `assert(v.len() == 1 + i + 1);` | ✓ known |

**R5 · loop isolation** changes the **context** inside a loop: the `requires` and the facts known
before the loop are not known there. The bound that keeps `s[a + i]` in range (`a + n <= s.len()`,
in the exercise the result of the length check) is restated in the invariant. Placeholders: the
same `s`, `a`, `n`.

| Experiment | Verifier |
|---|---|
| off R5 `a + n <= s.len(),` | ✗ overflow `if s[a + i] == 0 {` · ✗ precondition `if s[a + i] == 0 {` · ✘ `a + i < 18446744073709551616` |

A value the loop does not change, such as the decoded length, is known again after the loop, so its
relation to `plen(rec@)` needs no invariant.

### The padding

**R6 · `Seq::new(j as nat, |i: int| 0u8)`** is the sequence of `j` zeros (`Seq::new` takes a `nat`
length and a closure from the index to the entry). A loop that pushes zeros after earlier content
keeps `w@ == earlier + Seq::new(j as nat, …)`. Inside the loop only the invariant describes `w`, so
the earlier content is restated in full, not only the zeros. Placeholders: `w: Vec<u8>`, the
earlier content `seq![5u8]`, the count `k`.

| Experiment | Verifier |
|---|---|
| off R6 `w@ == seq![5u8] + Seq::new(j as nat, \|i: int\| 0u8),` | ✗ postcondition `w@ == seq![5u8] + Seq::new(k as nat, \|i: int\| 0u8),` |
| probe `assert(w.len() == k + 1);` | ✓ known |

### Worked combinations

**W1 · R2 + R1 + R5 + R4:** return the body of a guide frame exactly when `frame_ok` holds. Test the
length first, decode the one-byte claimed length `n`, check `n` against `f.len() - 2`, then copy
`n` bytes from offset 2 with the bound restated.

| Experiment | Verifier |
|---|---|
| off W1 `if n > f.len() - 2 { return None; }` | ✗ invariant on entry `n + 2 <= f.len(),` |
| off W1 `n + 2 <= f.len(),` | ✗ overflow `v.push(f[2 + i]);` · ✗ precondition `v.push(f[2 + i]);` |
| off W1 `v@ == f@.subrange(2, 2 + i),` | ✗ postcondition `body is Some ==> body->Some_0@ == f@.subrange(2, 2 + f@[1]),` · ✘ `body.0.view() =~= old(f).view().subrange(2, 2 + old(f).view().index(1))` |

Without the check, the bound the loop needs is false on entry: the verifier stops Heartbleed there.

**W2 · R4 + R6:** `s` followed by `k` zeros. The first loop copies `s`; the second loop's invariant
restates the whole of `s`. At the hand-over the first loop's `s@.subrange(0, s.len())` and the
second's `s@ + Seq::new(0, …)` are matched entry by entry, with no extra step.

| Experiment | Verifier |
|---|---|
| off W2 `w@ == s@.subrange(0, i as int),` | ✗ invariant on entry `w@ == s@ + Seq::new(j as nat, \|i: int\| 0u8),` |
| off W2 `w@ == s@ + Seq::new(j as nat, \|i: int\| 0u8),` | ✗ postcondition `w@ == s@ + Seq::new(k as nat, \|i: int\| 0u8),` |

The exercise is W1 with a two-byte length (R3), three header bytes pushed before the copy, and
W2's zero loop after it.

## Traps

- **Trust no length field.** `plen(rec)` is the attacker's number. Compare it to `rec.len()` before
  the copy; Verus rejects the unchecked copy at `rec[3 + i]` ("index in bounds").
- **Count all of it.** The record needs 3 header bytes, `plen` payload bytes and 16 padding bytes:
  `3 + plen + 16 <= rec.len()`. A check without the 16 accepts records with too little padding, and
  `r is Some <==> well_formed(rec@)` fails.
- **Subtract only after the length test.** `rec.len() - 19` underflows when `rec.len() < 19`, so it
  comes after `if rec.len() < 19 || … { return None; }`. Since `plen <= 0xFFFF`, `n + 19 > rec.len()`
  is also safe on `usize`.
- **Order inside `||`.** `rec.len() < 19 || rec[0] != 1` verifies, the other order reads `rec[0]`
  before the length is known.
- **Loop isolation.** The copy loop restates the bound; the padding loop restates the header and
  the whole payload, not just the zeros.
- **`Seq::new` takes a `nat`:** write `Seq::new(j as nat, |k: int| 0u8)` with a typed closure
  parameter.
- **Banned:** `extend_from_slice`, `append` and `vstd::slice::slice_to_vec` would copy without a
  loop, and `resize` would add the 16 zeros without one (each has a vstd spec). The point here is
  the loop invariant.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `Some` exactly when the input is good | one `if … { return None; }` per failed condition; the last check is the exact bound | R1 |
| read or subtract only after the length test | `if rec.len() < K \|\| rec[0] != T { return None; }`, then `rec.len() - K` | R2 |
| a big-endian `u16` field as a number | `(rec[1] as usize) * 256 + (rec[2] as usize)` | R3 |
| a copy loop | `for i in 0..n invariant …, v@ == p + s@.subrange(a as int, a + i) { v.push(s[a + i]); }` | R4 |
| keep a read in bounds inside the loop | restate `a + n <= s.len()` in the invariant | R5 |
| `j` zeros after earlier content | `invariant w@ == earlier + Seq::new(j as nat, \|i: int\| 0u8)` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
