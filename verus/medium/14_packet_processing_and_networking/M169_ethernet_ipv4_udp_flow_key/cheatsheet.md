# M169 · Ethernet/IPv4/UDP flow key: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else` and early `return`,
`u8`/`u16`/`usize`, slices and their view `b@`, `spec fn`, `Option`, structs, widening casts
(`b[i] as u16`), and E122's overflow-safe bounds test. **New here:** an exec helper's contract
seen from its caller, an exact `ensures r == spec(b@)` over an `Option` of a struct and how its
✔/✘ tree splits, tests a spec does not state but the reads need, a bound reached through a chain
of tests, and bit fields with `/` and `%` (or masks with a `bit_vector` bridge).

**Terms.** A *frame* is the bytes a NIC receives. *Ethernet II* (RFC 894) starts with a 6-byte
destination address, a 6-byte source address and a 2-byte *ethertype* naming what follows
(`0x0800` IPv4, `0x8100` an IEEE 802.1Q VLAN tag). The *802.1Q tag* is 4 bytes: the ethertype
`0x8100`, then the 2-byte *TCI* (tag control information), whose low 12 bits (`TCI % 4096`) are
the *VLAN ID*, and then the real (inner) ethertype; so the link-layer header is `l2` = 14 bytes
untagged and 18 tagged. *QinQ* (two tags) is out of scope. *IPv4* (RFC 791) byte 0 holds the
*version* (top 4 bits, `/ 16`) and the *IHL* (internet header length, low 4 bits, `% 16`), counted
in 32-bit words, so the header is `4 * IHL` bytes (`IHL >= 5`; words past 5 are options, skipped).
Bytes 2–3 are the *total length* of the IPv4 packet (header plus data); bytes past it are Ethernet
padding. Bytes 6–7 hold three flag bits and a 13-bit fragment offset: the *MF* (more fragments)
flag is bit 13, `(word / 8192) % 2`, and the offset is `word % 8192`; a packet is not a fragment
when both are 0. Byte 9 is the *protocol* (17 = UDP), bytes 12–15 and 16–19 the source and
destination addresses. *UDP* (RFC 768) has an 8-byte header: source port, destination port,
*UDP length* (header plus payload, so at least 8) and a checksum. `be16(b, i)` is the 16-bit
big-endian field at `i`, `b[i] * 256 + b[i + 1]` (E122), and `be32(b, i)` the 32-bit one,
`be16(b, i) * 0x1_0000 + be16(b, i + 2)`. The *flow key* is what a switch hashes on.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M169` checks that.
To try a step of the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, tree `… is None ✘` under `r is None ==>` | a `return None` where the spec accepts: a test rejects too much, or a helper's `ensures` is missing (R1) | find the test that is stricter than the spec, or add the `ensures` |
| postcondition not satisfied, tree `… is Some ✘` under `r is Some ==>` | the `Some` return is reached on an input the spec rejects: a rejecting test is missing or too weak (R2, R3) | add the missing test, against the bound the spec uses |
| postcondition not satisfied, tree `r.0.field =~= … ✘` | accepted correctly, but that field differs from the spec's value | compute that field as the spec does |
| precondition not satisfied, pointing at a helper's `requires` | a call whose arguments are not known to meet the helper's `requires` (R1) | a length test earlier on the path (R3) |
| precondition not met: index in bounds for this access | a slice read `b[i]` is not known to be inside `b` | a length test before the read (R3) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range: often a subtraction before the comparison that makes it safe | compare first, subtract after (`hl > total` before `total - hl`) |
| note: function body check: not all errors may have been reported | Verus stopped listing failures in that function | fix the listed ones and rerun |
| assertion failed | the asserted fact is not known there | the test or bridge that would supply it |

In the trees Verus writes `b[i]` on a slice as `index(b, i)`, its length as `length(b)` (or
`b.len%returns_clause_autospec()`), a parameter `b` as `old(b)`, `b@` as `b.view()`, the payload of
`Some` as `.0`, an `==` between `Option`s or structs as `=~=`, and an already computed operand as
`tmp%`. Each `usize` overflow check is printed twice, once for 32-bit and once for 64-bit `usize`.

---

## Part 1 · `parse_flow`

Statement: return exactly `parse_spec(b@)`. That is `None` when `valid(b@)` fails, and otherwise
`Some(FlowKey { .. })` with the VLAN ID (when tagged), both IPv4 addresses, both UDP ports, and the
UDP payload's offset `l2 + 4 * IHL + 8` and length `UDP length - 8`. `valid` reads fields before
it states any length condition; in a spec that is harmless, in exec code each read needs a test
first.

### Reading through a helper

**R1 · an exec helper with `requires` and `ensures`** changes the **goal list** at each call: the
helper's `requires`, at the call's arguments, is a goal there, and afterwards its `ensures` is
known, and nothing else about the result is. Inside the helper the `requires` is known, which makes
its reads safe. In the exercise: a 16-bit read helper ensuring `be16`, and a 32-bit one built from
two 16-bit calls. Placeholders: `r1_sum2(s, i)`, the sum of two adjacent bytes.

| Experiment | Verifier |
|---|---|
| off R1 `i + 2 <= s.len(),` | ✗ precondition `s[i] as u16 + s[i + 1] as u16` · ✘ `tmp% < (length(s))` |
| off R1 `r == s@[i as int] + s@[i + 1],` | ✗ postcondition `r == s@[2] + s@[3],` |
| probe `r1_sum2(s, 3);` | ✗ precondition `r1_sum2(s, 3);` |

Without the `ensures`, the caller knows only that the result is some `u16`. In the exercise that
makes the 32-bit helper fail and the `return None` exits fail too (the spec's tests are no longer
known to agree with the code's).

### Equal to the spec, on every input

**R2 · `ensures r == spec(s@)` with an `Option` of a struct** adds a **goal** at every return. A
`None` return must prove the spec is `None`, so each reason the spec rejects needs its own test. A
`Some(Rec { .. })` return must prove the spec accepts, and every field. The ✔/✘ tree splits the
failure into `r is None ==> … is None`, `r is Some ==> … is Some`, and one line per field.
Placeholders: `Rec { kind, val }`, `rec_spec` (kind below 8).

| Experiment | Verifier |
|---|---|
| probe `return None;` | ✗ postcondition `r == rec_spec(s@),` · ✘ `rec_spec(old(s).view()) is None` |
| off R2 `if s[0] >= 8 { return None; }` | ✗ postcondition `r == rec_spec(s@),` · ✘ `rec_spec(old(s).view()) is Some` |
| probe `return Some(Rec { kind: s[0], val: s[0] });` | ✗ postcondition `r == rec_spec(s@),` · ✘ `r.0.val =~= rec_spec(old(s).view()).0.val` |

`None` everywhere is not a correct parser: the spec accepts some inputs, and the tree says
`is None ✘`. A missing test accepts too much (`is Some ✘`), and a wrong field is named by its line.

### Bounds before reads

**R3 · `if c { return None; }`** changes the **context** after it: the code below knows `!c`. So a
read is safe once earlier tests imply its bound, even through a chain: `t <= s.len()` and `h < t`
give `h < s.len()`. Test before you read. And test against the bound the spec states (`h < t`,
inside the record): "inside `s`" is too weak when `s` may carry trailing bytes. Placeholders:
`at_spec`, a position byte `h` and a length byte `t`.

| Experiment | Verifier |
|---|---|
| off R3 `if s.len() < 2 { return None; }` | ✗ precondition `let h = s[0] as usize;` · ✗ precondition `let t = s[1] as usize;` · ✘ `tmp% < (length(s))` |
| probe `assert(h < s.len());` | ✗ unknown |
| probe `if h < 2 \|\| h >= s.len() { return None; } return Some(s[h]);` | ✗ postcondition `r == at_spec(s@),` · ✘ `at_spec(old(s).view()) is Some` |
| off R3 `if h < 2 \|\| h >= t { return None; }` | ✗ precondition `Some(s[h])` · ✗ postcondition `r == at_spec(s@),` · ✘ `tmp% < (length(s))` |
| probe `assert(h + 1 <= s.len());` | ✓ known |

The second probe is the exercise's padding trap in small: testing the read against `s.len()`
instead of the record length `t` accepts input the spec rejects. In the exercise that is checking
the UDP length against the bytes left in `b` instead of against `total - 4 * IHL`.

### Bit fields

**R4 · `assert(x >> 5 == x / 32) by (bit_vector);`** changes the **context**. Exec `>>` and `&` have
no arithmetic meaning for the main solver, while `/` and `%` by a literal are exact. A field written
with a shift or a mask needs this bridge; a field written with `/` and `%` needs nothing. In the
exercise the version is `/ 16`, the IHL `% 16`, the MF flag `(word / 8192) % 2`, the fragment
offset `% 8192` and the VLAN ID `% 4096`. Placeholders: a byte with a 3-bit class and a 5-bit count.

| Experiment | Verifier |
|---|---|
| probe `assert(x & 0x1F == x % 32);` | ✗ unknown |
| probe `assert(x / 32 < 8 && x % 32 < 32);` | ✓ known |
| off R4 `assert(x >> 5 == x / 32) by (bit_vector);` | ✗ postcondition `r.0 == x / 32,` · ✘ `r.0 == old(x) / 32` |
| off R4 `assert(x & 0x1F == x % 32) by (bit_vector);` | ✗ postcondition `r.1 == x % 32,` · ✘ `r.1 == old(x) % 32` |

### Worked combination

**W1 · R1–R3 with `/` and `%`:** `item_spec`, a record with two layouts: an optional marker byte
`0xEE` shifts it by `o = 1`. First a length test the spec does not state, before the first read;
then the offset `o`, computed as the spec computes it, and one length test covering `s[o]` and
`s[o + 1]`; then one rejecting test per remaining condition, the record length against the bytes
after `o` (a subtraction after a known bound, no overflow), and the value's position against the
record length before the value is read.

| Experiment | Verifier |
|---|---|
| off W1 `if s.len() < 1 { return None; }` | ✗ precondition `let o: usize = if s[0] == 0xEE { 1 } else { 0 };` · ✘ `tmp% < (length(s))` |
| off W1 `if s.len() < o + 2 { return None; }` | ✗ precondition `let c = s[o];` · ✗ precondition `let t = s[o + 1] as usize;` · ✘ `tmp% < (length(s))` |
| off W1 `if c / 32 == 0 \|\| t > s.len() - o { return None; }` | ✗ precondition `val: s[o + h]` · ✗ postcondition `r == item_spec(s@),` · ✘ `tmp% < (length(s))` |
| off W1 `if h < 2 \|\| h >= t { return None; }` | ✗ precondition `val: s[o + h]` · ✗ postcondition `r == item_spec(s@),` · ✘ `tmp% < (length(s))` |

The exercise has the same shape at a larger scale: the 802.1Q tag is the marker (it shifts by 4),
the IPv4 header length is the position, the IPv4 total length is the record length, and the UDP
length field must lie inside that length before it is read.

## Traps

- **`valid` states no "14 bytes" and no "UDP header fits" condition.** Both follow from its
  conjuncts, so the spec needs no such test, but the exec reads do: without them,
  "precondition not satisfied" on the ethertype read and on the UDP length read. The UDP length
  read needs only UDP bytes 4–5 inside the packet (`total - 4 * IHL >= 6`); testing the whole
  8-byte header (`>= 8`) is the natural choice, not the only one.
- **Ethernet padding.** Check the UDP length against `total - 4 * IHL`, not against the bytes left
  in `b`: the tree shows `parse_spec(old(b).view()) is Some ✘`. A short IPv4 packet in a 60-byte
  minimum Ethernet frame is followed by padding that is not payload.
- **Subtract after the comparison.** `total - 4 * IHL` underflows unless `4 * IHL > total` was
  rejected first ("possible arithmetic underflow/overflow"). Compare the total length with
  `n - l2` rather than computing `l2 + total` when either side could be large; `n >= l2 + 20` is
  known by then.
- **The VLAN ID is the low 12 bits.** `TCI % 4096`, and `None` when untagged. Forgetting `% 4096`
  shows `r.0.vlan.0 =~= … ✘`.
- **`>>` and `&` mean nothing to the main solver** (R4). The spec is in `/` and `%`; write the exec
  fields the same way, or bridge each mask with `by (bit_vector)`.
- **Without the 16-bit helper's `ensures`,** more fails than the caller's postcondition: the 32-bit
  helper's too, and Verus adds "not all errors may have been reported" for `parse_flow`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a read helper with a contract | `fn rd16(b: &[u8], i: usize) -> (r: u16) requires i + 2 <= b.len() ensures r == be16(b@, i as int)` | R1 |
| a big-endian 16-bit read | `(b[i] as u16) * 256 + b[i + 1] as u16` | R1 |
| a big-endian 32-bit read | `(rd16(b, i) as u32) * 0x1_0000 + rd16(b, i + 2) as u32` | R1 |
| reject where the spec rejects | `if <condition fails> { return None; }`, one per conjunct | R2 |
| a read the spec does not guard | a length test before it, e.g. `if n < 14 { return None; }` | R3 |
| the bound the spec states | `ulen > total - hl`, not `ulen > n - u` | R3 |
| subtract safely | `hl > total \|\| …` first, then `total - hl` | R3 |
| two layouts | `let l2: usize = if tag { 18 } else { 14 };` | W1 |
| a bit field | `x / 16`, `x % 16`, `(w / 8192) % 2`, `w % 8192` | R4 |
| a mask as arithmetic | `assert(x >> 5 == x / 32) by (bit_vector);` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
