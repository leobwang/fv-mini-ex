# H134 · MoldUDP64 packet: parse, sequence numbers, round trip: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` and `while` loops with invariants
and loop isolation, `u8`/`u16`/`u64`/`usize`, slices and their view `s@`, `Vec` and `push`, `Seq`
and `seq![..]`, `spec fn`, `proof fn`, `Option`, structs and enums. From M240: the usize-safe bounds
check, early `return None`, bytes widened before they are multiplied, `reveal_with_fuel` (a fold
over `n` bytes needs fuel `n + 1`), and that `s.subrange(a, b)[k] == s[a + k]` is known. From M241:
`>>` and `as u8` bridged by `by (bit_vector)`, and `=~=` on the subrange a spec fn reads.
**New here:** sub-slices `&s[a..b]`, `=~=` on a subrange of a subrange and of a concatenation, a
ghost sequence built in a loop, the loop invariant "parsed so far, then the parse of the rest",
induction on a `Seq`, and lemmas about a recursive parser.

**The wire format (frozen):** a reduced MoldUDP64 packet (Nasdaq's UDP framing for market data)
carrying reduced ITCH 5.0 messages. Every number is big-endian (most significant byte first), and
`[a..b)` means bytes `a` to `b - 1`. `be(s)` is the number the bytes `s` spell in base 256; a `u16`
`x` written as 2 bytes is `x / 256`, then `x % 256`.

| Part | Bytes | Field |
|---|---|---|
| packet header | `[0..8)` | `seq`, u64: the sequence number of the packet's first message |
| | `[8..10)` | `count`, u16: how many message blocks follow (no special values) |
| message block | `[0..2)` | `n`, u16: the payload length |
| | `[2..2+n)` | the payload: exactly one message |
| Add Order | `[0]` `b'A'` · `[1..5)` `order_ref` · `[5]` side `b'B'`/`b'S'` · `[6..10)` `shares` · `[10..14)` `price` | 14 bytes, price in ticks (in real ITCH one tick is $0.0001) |
| Order Cancel | `[0]` `b'X'` · `[1..5)` `order_ref` · `[5..9)` `shares` cancelled | 9 bytes |

`parse_blocks(s)` reads blocks from the front until `s` is used up: `Some(seq![])` for no bytes,
`None` for a block that runs past the end or a payload that is not exactly one message, and
otherwise the first block's message followed by `parse_blocks` of the bytes after it.
`parse_packet(s)` reads the header and returns `Some((seq, ms))` when the blocks after it parse
to exactly `count` messages and `seq + count` fits in a u64. MoldUDP64 numbers messages
implicitly: message `i` of the packet has sequence number `seq + i`, so the next packet should
start at `seq + count`. The encoders `u16_bytes`, `u64_bytes`, `spec_encode_msg`, `block`,
`blocks` and `encode_packet` cut every number into bytes with `>>` and `as u8`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H134` checks that.
To try a step of the exercise on its own, copy the file and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| invariant not satisfied at end of loop body, on the "acc, then the parse of the rest" invariant | one pass did not carry the invariant from `off` to the new `off`: the parse of the old rest was not connected to the new rest or to the decoded payload | the two `=~=` that line up the rest's payload and tail with subranges of the buffer (R2), and the push onto `acc` (R3) |
| invariant not satisfied before loop, on that invariant | at the start the rest is not syntactically the whole body | an `=~=` before the loop between the two subranges (W1) |
| postcondition not satisfied, `at this exit` under a `return None` inside the loop | the verifier cannot see that the spec says `None` there: it is missing a fact the loop forgot | restate the header facts in the invariant (loop isolation) |
| postcondition not satisfied, `✘ r is None` at the final `Some(..)` | the spec says `None` but the code returned `Some` | a missing check, such as "no bytes left over" |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave its type's range | a bound in the invariant, or a test written the other way round (`seq > MAX - count`) |
| postcondition not satisfied on a lemma about `parse_blocks`, tree `… is None ✘`, `… is Some ✘`, `… .0 =~= ….0 ✘` | the two `Option`s were not shown to have the same variant, or the same payload | the `=~=` of each subrange the parser reads (R4), the number facts (R6), the lemma calls (R5) |
| a `✘` line ending in `[rlimit exceeded]` | the solver gave up on that part; it is not proved | the same fixes; the part is usually missing a fact, not hard |
| precondition not satisfied, pointing at `&s[a..b]` | the sub-slice bounds `a <= b <= s.len()` are not known | a bounds check before the slice (R1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `old(x)` is the parameter `x` as passed, `.view()` is `@`, `.add(t)` is `+ t`, and
`empty().push(m)` is `seq![m]`. `tmp%%` names a temporary, such as the value of `parse_blocks(rest)`
that a `match` looks at, and `let tmp%% = e in …` means "with `tmp%%` being `e`". The equality of
two `Option`s prints as `=~=`: first the variant (`is None`, `is Some`), then the payload `.0`, field
by field (`.0.1` is the second field of a pair). Where a tree prints `X.len%returns_clause_autospec()`,
read `X.len()`.

---

## Part 1 · `parse`

Statement: `parse(buf)` returns `None` exactly when `parse_packet(buf@)` is `None`. Otherwise it
returns a `Vec` with one entry per message, entry `i` being the pair `(seq + i, ms[i])`. The
milestone `decode_msg(p)` decodes one payload, the whole slice `p`, exactly as `spec_decode_msg(p@)`.

### Passing part of a slice

**R1 · `&s[a..b]`** adds a **goal** to the goal list, then changes the **context**. The goal is
`a <= b <= s.len()`. Afterwards the sub-slice's view is `s@.subrange(a, b)`, so whatever a callee's
`ensures` says about its `p@` is about that subrange of `s`. In the exercise, `decode_msg` receives
the payload `&buf[off + 2..off + 2 + n]` and its `ensures` then speaks of
`spec_decode_msg(buf@.subrange(off + 2, off + 2 + n))`. Placeholders: `s: &[u8]`, `a: usize`, a
1-byte sub-slice, the callee `first_of`.

| Experiment | Verifier |
|---|---|
| off R1 `a < s.len(),` | ✗ precondition `let t = &s[a..a + 1];` · ✗ precondition `first_of(t)` · ✗ overflow `let t = &s[a..a + 1];` |
| probe `assert(t@ == s@.subrange(a as int, a + 1));` | ✓ known |

Without the `requires` the slice may run past the end, `a + 1` may overflow, and the slice may be
empty, so `first_of`'s `requires` fails too.

### A subrange of a subrange

**R2 · `assert(t.subrange(c, d) =~= s.subrange(a + c, a + d));`**, for `t == s.subrange(a, ..)`,
changes the **context**. The verifier knows every element of a subrange of a subrange (the probe).
But when the subrange is the argument of a spec fn, `frames(..)` here and `parse_blocks(..)` or
`spec_decode_msg(..)` in the exercise, it does not compare it with the other subrange by itself.
`=~=` asks for the comparison element by element; afterwards the two calls are equal.
Placeholders: `s: Seq<u8>`, an offset `a`, the guide's `frames`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.subrange(a, s.len() as int).subrange(1, 3)[0] == s[a + 1]);` | ✓ known |
| off R2 `assert(s.subrange(a, s.len() as int).subrange(1, 3) =~= s.subrange(a + 1, a + 3));` | ✗ postcondition `frames(s.subrange(a, s.len() as int).subrange(1, 3)) == frames(s.subrange(a + 1, a + 3)),` · ✘ `frames(old(s).subrange(old(a), old(s).len()).subrange(1, 3)).0 =~= frames(old(s).subrange(old(a) + 1, old(a) + 3)).0` |

### A sequence that exists only for the proof

**R3 · `let ghost mut acc: Seq<T> = seq![];` with `proof { acc = acc.push(x); }`** changes the
**context**: `acc` is a sequence for the proof only, extended once per pass. Loop invariants may
mention it, and they say what it holds. Only a `proof` block can assign it. Without the push, an
invariant about `acc` is not kept. In the exercise `acc: Seq<Msg>` holds the messages decoded so
far, which the spec compares with `parse_blocks`. Placeholders: `s: &[u8]`, `acc: Seq<u8>`.

| Experiment | Verifier |
|---|---|
| off R3 `proof { acc = acc.push(s@[i as int]); }` | ✗ invariant maintained `acc == s@.subrange(0, i as int),` |
| probe `assert(acc == s@);` | ✓ known |

### Worked combination

**W1 · R2 + R3:** count the frames of `s`, or return `None` when one runs past the end. The
invariant, on one line, says "`frames(s@)` is `acc` followed by `frames` of the rest":

```
frames(s@) == match frames(s@.subrange(off as int, s.len() as int)) { Some(t) => Some(acc + t), None => None }
```

At `off == 0` the rest is the whole of `s@` once an `=~=` before the loop says so. Each pass reads
the frame at the rest. `frames` unfolds once at the rest by itself, and R2 lines up the rest's tail
with `s@.subrange(off + 1 + k, ..)`, where the next pass starts. Pushing the frame's payload onto
`acc` (R3) keeps the invariant. When the loop ends the rest is empty, `frames` of it is
`Some(seq![])`, and the invariant gives the answer. A `return None` inside the loop is proved the
same way: the frame runs past the end, so `frames` of the rest is `None`, and so is `frames(s@)`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(s@.subrange(0, s.len() as int) =~= s@);` | ✗ invariant on entry `frames(s@) == match frames(s@.subrange(off as int, s.len() as int))` |
| off W1 `c <= off,` | ✗ overflow `c = c + 1;` · ✘ `c + 1 < 4294967296` · ✘ `c + 1 < 18446744073709551616` |
| off W1 `frames(s@) == match frames(s@.subrange(off as int, s.len() as int)) { Some(t) => Some(acc + t), None => None },` | ✗ postcondition `return None;` · ✗ postcondition `Some(c)` · ✘ `!(r is None)` |
| off W1 `assert(rest.subrange(1 + k, rest.len() as int) =~= s@.subrange(off + 1 + k, s.len() as int));` | ✗ invariant maintained `frames(s@) == match frames(s@.subrange(off as int, s.len() as int))` |
| off W1 `acc = acc.push(rest.subrange(1, 1 + k));` | ✗ invariant maintained `c == acc.len(),` · ✗ invariant maintained `frames(s@) == match frames(s@.subrange(off as int, s.len() as int))` |

The two `✘` lines for `c <= off` are Verus checking both possible sizes of `usize` (32 and 64 bits).

The exercise is W1 with a 10-byte header, 2-byte lengths and a decoded payload. The loop is
`for i in 0..count`, and after it a check that no bytes are left over: bytes left over parse to
`None` or to more than `count` messages. The payload is decoded by `decode_msg` on a sub-slice
(R1), so a second `=~=` lines up the payload `rest.subrange(2, 2 + n)` with the slice's view. The
push of `(seq + i, m)` needs `seq + count` to fit in a u64, which the header check gave before the
loop and the invariant restates. And `v` carries the numbering: one forall for `v@[k].0 == seq + k`
and one for `v@[k].1 == acc[k]`.

## Part 2 · `round_trip`

Statement: for at most `0xFFFF` messages `ms`, with `seq + ms.len()` in a u64,
`parse_packet(encode_packet(seq, ms)) == Some((seq, ms))`. The milestones split it:
`msg_round_trip` (one message), `frame_lemma` (one block in front of any bytes) and
`blocks_round_trip` (all the blocks).

### A part of a concatenation

**R4 · `assert((x + y).subrange(x.len() as int, (x + y).len() as int) =~= y);`** changes the
**context**, as R2 does, for a concatenation. The verifier knows every element of `x + y` (the
probe), but a part of it passed to a spec fn equals `y` only after `=~=`. The exercise needs it for
each field `parse_packet` and `parse_blocks` read from an encoded packet: the header bytes
`[0..8)`, the blocks after byte 10, and a block's payload and tail. Placeholders: `x y: Seq<u8>`,
the guide's `frames`.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|k: int\| 0 <= k < y.len() ==> (x + y)[x.len() + k] == y[k]);` | ✓ known |
| off R4 `assert((x + y).subrange(x.len() as int, (x + y).len() as int) =~= y);` | ✗ postcondition `frames((x + y).subrange(x.len() as int, (x + y).len() as int)) == frames(y),` · ✘ `frames(old(y)) is Some` |

### Induction on a sequence

**R5 · a recursive call on `ps.drop_first()`** in a `proof fn` with `decreases ps.len()` changes the
**context**: the lemma's `ensures` for the shorter sequence becomes known, which is the induction
hypothesis. `decreases` adds the goal that the call's `ps.drop_first()` is shorter, which the
verifier proves by itself. The base case `ps.len() == 0` needs nothing here. Placeholders:
`ps: Seq<Seq<u8>>`, the guide's `enc`, which peels off the first payload as `blocks` does.

| Experiment | Verifier |
|---|---|
| off R5 `r5_induction(ps.drop_first());` | ✗ postcondition `enc(ps).len() >= ps.len(),` |

### Two bytes back to a u16

**R6 · `assert(((x >> 8u16) as u8) * 256 + (x as u8) == x) by (bit_vector);`** proves a **goal**
that only the bit-vector solver can: `>>` and `as u8` have no arithmetic meaning otherwise (the
probe). Afterwards the fact is in the **context**. The exercise writes each length and the count as
2 bytes with `u16_bytes`, and reads them back as `s[0] * 256 + s[1]`; with `x` a `u16` variable
named by `let`, this fact connects the two. Placeholders: `x: u16`.

| Experiment | Verifier |
|---|---|
| probe `assert(x >> 8u16 == x / 256);` | ✗ unknown |
| off R6 `assert(((x >> 8u16) as u8) * 256 + (x as u8) == x) by (bit_vector);` | ✗ postcondition `((x >> 8u16) as u8) * 256 + (x as u8) == x,` |

The same fact for more bytes has the same shape: each cut byte is widened back to the number's
type and multiplied by its weight. For a `u32` (the guide's `r6_u32`):

| Experiment | Verifier |
|---|---|
| off R6 `assert(x == ((x >> 24u32) as u8) as u32 * 0x100_0000 + ((x >> 16u32) as u8) as u32 * 0x1_0000 + ((x >> 8u32) as u8) as u32 * 0x100 + (x as u8) as u32) by (bit_vector);` | ✗ postcondition `x == ((x >> 24u32) as u8) as u32 * 0x100_0000 + ((x >> 16u32) as u8) as u32 * 0x1_0000` |

For a `u64` it is one statement with 8 terms, written directly on `x: u64`:
`x == ((x >> 56u64) as u8) as u64 * 0x100_0000_0000_0000 + ((x >> 48u64) as u8) as u64 * 0x1_0000_0000_0000 + … + ((x >> 8u64) as u8) as u64 * 0x100 + (x as u8) as u64`,
proved `by (bit_vector)` the same way. A lemma `be(bytes) == x` about the bytes of `x` is then
this fact plus `reveal_with_fuel(be, n + 1)` for `n` bytes: with the fuel, `be` of the bytes
unfolds to the same weighted sum.

### Worked combination

**W2 · R4:** one frame in front of any bytes. `frames` unfolds once at `frame(p) + rest` by itself.
It then reads the payload and the tail as subranges, and each must be lined up with `p` and `rest`
by `=~=` (R4). The length byte `p.len() as u8` is `p.len()` itself, because `p.len() < 256` is
known, so no bit_vector fact is needed for a 1-byte length.

| Experiment | Verifier |
|---|---|
| off W2 `assert(s.subrange(1, 1 + p.len() as int) =~= p);` | ✗ postcondition `frames(frame(p) + rest) == match frames(rest) {` · ✘ `frames(frame(old(p)).add(old(rest))).0 =~=` |
| off W2 `assert(s.subrange(1 + p.len() as int, s.len() as int) =~= rest);` | ✗ postcondition `frames(frame(p) + rest) == match frames(rest) {` · ✘ `frames(old(rest)) in if tmp%% is Some && true` |

The exercise is W2 with a 2-byte length (the milestone `frame_lemma`), which needs R6 on
`n = p.len() as u16`, and a payload that must decode, which needs `msg_round_trip(m)`.
`blocks_round_trip` is R5 on `ms` plus one `frame_lemma` call at `ms[0]` and
`blocks(ms.drop_first())`. `round_trip` lines up the header and the blocks with R4, reads `seq`
back with a lemma `be(u64_bytes(x)) == x` (fuel 9 and R6's 8-byte fact), the count with R6, and
the blocks with `blocks_round_trip`. `msg_round_trip` needs the 4-byte version for each u32 field:
there is no frozen 4-byte encoder, so write your own `spec fn u32_bytes(x: u32) -> Seq<u8>` (the 4
cut bytes, like `u64_bytes`) and a lemma `be(u32_bytes(x)) == x` (fuel 5 and R6's `u32` fact).
Spec fns, lemmas and exec helpers of your own go below the function, outside BEGIN/END SPEC.

## Traps

- **A subrange inside a spec fn call needs `=~=`** (R2, R4), even though each of its elements is
  known. In `parse` there are two per pass: the payload and the tail of the rest.
- **The header facts are forgotten inside the loop** (loop isolation). The `return None` for
  "fewer than 2 bytes left" needs `count == buf[8] * 256 + buf[9]`: with the rest empty, the spec
  is `None` only because `i < count` messages were read. The push of `seq + i` needs
  `seq + count <= 0xFFFF_FFFF_FFFF_FFFF`.
- **Exec overflow:** `seq + count > 0xFFFF_FFFF_FFFF_FFFF` overflows in exec code; test
  `seq > 0xFFFF_FFFF_FFFF_FFFF - count`. For the block length, test `buf.len() - off < 2` first,
  then `buf.len() - off - 2 < n`: exec `-` can underflow.
- **Two foralls for the numbering.** One forall
  `0 <= k < i ==> v@[k].0 == seq + k && v@[k].1 == acc[k]` gets the trigger `acc[k]`, and the
  numbering half is lost. Three errors: "postcondition not satisfied" at `Some(v)`, "loop
  invariant not satisfied ... at this loop exit" and "invariant not satisfied at end of loop
  body", both on that forall. The tree printed below them, `✘ v.view().index(i).0 == seq + i`,
  belongs to the postcondition (it points into `parse`'s ensures), not to the invariant. Split
  the forall into one per field, or put `#![trigger v@[k]]` on it.
- **Bytes left over are an error.** Returning `Some(v)` after `count` blocks without checking
  `off == buf.len()` fails the postcondition with `✘ r is None`: the spec requires the blocks to
  fill the packet.
- **A boundary is part of the spec.** A payload must be exactly 14 or 9 bytes; an `'X'` message in
  a 14-byte block, or an Add Order whose side byte is neither `b'B'` nor `b'S'`, gives `None`.
- **"Always None" fails.** The ensures pins every result, so `None` everywhere fails on every
  well-formed packet.
- **Fuel holds only on the paths that ran it.** Revealed in one branch, it is missing on the path
  through the other. In `decode_msg`, put `reveal_with_fuel(be, 5)` at the top of the body; the
  8-byte `seq` needs `reveal_with_fuel(be, 9)` (fuel 8 is one short).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| pass part of a slice to a fn | `decode(&buf[a..b])`, after a check that `a <= b <= buf.len()` | R1 |
| a spec fn of a subrange of a subrange | `assert(rest.subrange(2, 2 + n) =~= buf@.subrange(off + 2, off + 2 + n));` | R2 |
| a sequence for the proof, built in a loop | `let ghost mut acc: Seq<T> = seq![];` and `proof { acc = acc.push(x); }` | R3 |
| "parsed so far, then the parse of the rest" | `invariant f(whole) == match f(rest) { Some(t) => Some(acc + t), None => None }` | W1 |
| a spec fn of a part of a concatenation | `assert((x + y).subrange(x.len() as int, (x + y).len() as int) =~= y);` | R4 |
| induction on a sequence | `decreases ps.len()` and `if ps.len() > 0 { lemma(ps.drop_first()); }` | R5 |
| two cut bytes read back as a u16 | `assert(((x >> 8u16) as u8) * 256 + (x as u8) == x) by (bit_vector);` | R6 |
| four cut bytes read back as a u32 (eight as a u64: same shape) | `assert(x == ((x >> 24u32) as u8) as u32 * 0x100_0000 + ((x >> 16u32) as u8) as u32 * 0x1_0000 + ((x >> 8u32) as u8) as u32 * 0x100 + (x as u8) as u32) by (bit_vector);` | R6 |
| `be` of `n` bytes in exec code (assumed, M240) | `reveal_with_fuel(be, n + 1)` at the top of the body, then `(b[0] as u64) * 0x100_0000_0000_0000 + … + (b[6] as u64) * 0x100 + b[7] as u64` for 8 bytes | |
| a spec fn or lemma of your own | write it below the function, outside BEGIN/END SPEC | |
| one frame in front of any bytes | an `=~=` for the payload and one for the tail | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
