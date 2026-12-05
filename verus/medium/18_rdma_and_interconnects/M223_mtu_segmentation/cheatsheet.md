# M223 · Segment a WRITE into MTU packets: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, loop isolation (restate a `requires` in the invariant), `u32`, `Vec` and its view
`v@`, `spec fn`. **Seen before, repeated here** so the sheet stands alone: `Vec::push` (M037),
`by (bit_vector)` on a masked sum, the spec wrapping `add` and the frozen `psn_add` (E134).
**New here:** a `Vec` of structs built by pushing struct literals, the negated guard of a `while`
loop as the "last piece" fact, the invariant that carries contiguity ("the last piece ends at the
cursor"), a counter tied to `v.len()` through a modular spec fn, and an `ensures` that depends on
the final length (`opcode(k, count)`), which the loop can only state in a "not the last one" form.

**The model.** InfiniBand (IB) Architecture Vol 1, RC (reliable connected) transport only. A
verb such as an RDMA WRITE is posted by software as a WQE (work queue entry); the requester (the
sending end of the connection) has its NIC (network adapter) turn it into packets for the
responder (the receiving end). Each packet's payload is at most the path **MTU**
(maximum transfer unit) of the connection, one of 256, 512, 1024, 2048 or 4096 bytes. A message
longer than one MTU is cut into packets in order: every packet except the last carries exactly
MTU bytes, and the last carries the rest (1 to MTU bytes). The packets of one WRITE carry the
opcodes RDMA WRITE **First** (0x06), **Middle** (0x07) and **Last** (0x08); a message that fits
in one packet is a single **Only** packet (0x0A). Each packet also takes the next **PSN** (packet
sequence number), a 24-bit counter that wraps from 2^24 - 1 to 0, so packet `k` of a message
whose first PSN is `start_psn` has PSN `(start_psn + k) mod 2^24`, the frozen
`psn_add(start_psn, k)`. The responder uses the PSN to detect lost packets and the opcode to know
where a message starts and ends. In the model a `Pkt` names its payload as a byte range
`[off, off + plen)` of the message (`[a, b)` means bytes `a` to `b - 1`), as the NIC does: it
reads ("gathers") those bytes from memory itself when it sends the packet, so no bytes are copied. A zero-length WRITE (one Only packet with no payload) is left
out: `requires 1 <= len`. The message length is at most 2^31 bytes, the IB limit.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails verification), `✗ rejected before verification` (a type error, quoted), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M223` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| decreases not satisfied at end of loop | a pass of the loop is not known to make the `decreases` measure smaller (here: the step `mtu` is not known to be positive inside the loop) | restate `mtu > 0` in the invariant (R2) |
| possible arithmetic underflow/overflow on `len - off` | the exec subtraction in the guard is not known to stay `>= 0` | the invariant `off < len` (R3) |
| invariant not satisfied at end of loop body | the invariant plus the guard, then one pass, do not give the invariant again: a fact about the new packet or the new `psn` is missing | the "last ends at off" invariant (R4), the mask step (R5), or the right opcode form (R6) |
| postcondition not satisfied, `failed this postcondition` under one `ensures` clause | after the loop and the last push, the invariants and the negated guard do not give that clause | the invariant that covers that clause |
| a `✘` under a failed `== opcode(k, …)` clause | the tree expands the spec fn into its four variants and marks them all; it does not say which packet is wrong | check the opcode invariant's form (R6) |
| note: function body check: not all errors may have been reported | Verus stopped listing failures for that function | harmless: fix the listed ones and rerun |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, and a
by-value parameter `n` as `old(n)`.

---

## Part 1 · `segment`

Statement: given the message length `len` (1 to 2^31 bytes), the path MTU `mtu` (256, 512, 1024,
2048 or 4096) and the first PSN `start_psn < 2^24`, return the packets in order. There is at
least one; the first starts at offset 0; every packet but the last has `plen == mtu` and the next
one starts where it ends; the last has `1 <= plen <= mtu` and ends at `len`; packet `k` has PSN
`psn_add(start_psn, k)`; and its opcode is `opcode(k, count)`: Only when `count == 1`, else
First at 0, Last at `count - 1` and Middle between. These clauses fix the output completely, so
the number of packets (`ceil(len / mtu)`) need not be stated. Only `mtu > 0` matters for the
proof; the list of MTU values is the IB model.

### Building packets

**R1 · `v.push(S { f: e, .. })` of a struct literal** changes the **context**: afterwards `v@` is
the old `v@` with that value appended, so `v[old length].f == e` for every field, `v.len()` grew
by one, and every earlier entry (each of its fields too) is unchanged. Placeholders: the guide's
`struct Strip { start, width }`, `v: Vec<Strip>`.

| Experiment | Verifier |
|---|---|
| off R1 `v.push(Strip { start: 30, width: 20 });` | ✗ postcondition `v.len() == 2,` · ✗ postcondition `v[1].start == 30,` · ✘ `spec_vec_len(v) == 2` |
| probe `assert(v[0].start + v[0].width == v[1].start);` | ✓ known |

### The loop

**R2 · `decreases e` on a `while` loop** changes the **goal list**: each pass must make `e`
smaller and keep it `>= 0`. A step of `w` shrinks the measure only if `w > 0`, and the `requires`
that says so is not known inside the loop (loop isolation), so restate it as an invariant. In the
exercise the measure is `len - off`, the step is `mtu`, and only `mtu > 0` is needed out of the
MTU list. Placeholders: `total w: u32`, `left`.

| Experiment | Verifier |
|---|---|
| off R2 `w > 0,` | ✗ termination `while left > w` |

**R3 · the negated guard after `while c`** changes the **context**: after `while total - cut > w`
the verifier knows `total - cut <= w`, which is "the rest fits in one piece". The guard is exec
code, so `total - cut` adds an underflow goal at every test. The invariant `cut < total`
discharges it, and it also keeps the rest at least 1. Placeholders: `total w cut: u32`.

| Experiment | Verifier |
|---|---|
| off R3 `cut < total,` | ✗ overflow `while total - cut > w` · ✗ postcondition `1 <= r <= w,` · ✘ `0 <= total - cut` |
| probe `assert(total - cut <= w);` | ✓ known |

So the loop runs while *more* than one piece is left, and the last piece is cut after it. A loop
`while total - cut > 0` would not know, inside the body, whether the piece it cuts is the last.

**R4 · the invariant "the last piece ends at the cursor"** changes the **context**: it carries
contiguity. It reads `v.len() > 0 ==> v[v.len() - 1].start + v[v.len() - 1].width == pos`. The
pairwise invariant
`forall|k: int| 0 <= k < v.len() - 1 ==> v[k + 1].start == v[k].start + v[k].width` talks only
about pairs already in `v`. The new piece starts at `pos`, so the new pair (last, new) is adjacent
only if the verifier knows where the last one ended. Placeholders: `v: Vec<Strip>`, `pos`.

| Experiment | Verifier |
|---|---|
| off R4 `v.len() > 0 ==> v[v.len() - 1].start + v[v.len() - 1].width == pos,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < v.len() - 1 ==> v[k + 1].start == v[k].start + v[k].width,` |

R4 says nothing when `v` is empty. When the postcondition also fixes where the first piece
starts, add what `pos` is while `v` is empty and a fact about `v[0]`: those two invariants are
yours to write in the exercise.

### The PSN

**R5 · `assert(F) by (bit_vector)`** changes the **context**: the bit-vector solver proves `F`
about fixed-width values, and afterwards `F` is known. The ordinary solver gives `&` no
arithmetic meaning, so `(x + 1) & 0xFFFF` is an unknown `u32` without it. Inside the bit_vector
assert, write the sum as `add(x, 1u32)`, the `u32` sum: there `x + 1` is an `int`, which has no
`&`. Masking with `2^b - 1` gives the sum mod `2^b` for every `u32`, because `2^b` divides
`2^32`, so this assert needs no `requires`. Placeholders: the guide's `odo(p, s)` =
`(p + s) mod 2^16`, `x: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(((x + 1) & 0xFFFF) as int == odo(x as int, 1)) by (bit_vector);` | ✗ rejected before verification: no method named `spec_bitand` found for struct `vstd::prelude::int` |
| off R5 `assert((add(x, 1u32) & 0xFFFF) as int == odo(x as int, 1)) by (bit_vector);` | ✗ postcondition `r as int == odo(x as int, 1),` |

The probe never reaches the solver: inside `by (bit_vector)` the sum `x + 1` is an `int`, and
`int` has no `&`, so the type checker stops it.

### The opcode

**R6 · an `ensures` that depends on the final length** (`v[k] == mark_at(k, n)`, with `n` the
final count) cannot be the loop invariant: inside the loop the entry just pushed is not the last
one, while `mark_at(k, v.len())` would call it the last. Keep the form for "not the last one"
(`Lead` at 0, `Inner` after), and push the last entry after the loop. The spec fn then gives every
entry its mark: for `k < n - 1` it agrees with the loop's form. Placeholders: the guide's
`enum Mark { Lead, Inner, Final }`, `mark_at(k, n)`, `n: usize`.

| Experiment | Verifier |
|---|---|
| off R6 `forall\|k: int\| 0 <= k < v.len() ==> v[k] == (if k == 0 { Mark::Lead } else { Mark::Inner }),` | ✗ postcondition `forall\|k: int\| 0 <= k < n ==> v[k] == mark_at(k, n as int),` · ✘ `v.view().index(k) == mark_at(k, old(n))` |

### Worked combinations

**W1 · R5 + a counter tied to the length:** stamp `n` labels with the odometer readings from `t0`
on. The invariant `t == odo(t0 as int, v.len() as int)` says which reading the next label gets.
The mask step (R5) keeps it after the push. The modular step
`odo(t0, k + 1) == (odo(t0, k) + 1) mod 2^16` needs no help, because the modulus is a literal.
The invariant also bounds `t` below `2^16`, so `t + 1` cannot overflow.

| Experiment | Verifier |
|---|---|
| off W1 `t == odo(t0 as int, v.len() as int),` | ✗ invariant maintained `forall\|k: int\| 0 <= k < v.len() ==> v[k] == odo(t0 as int, k),` · ✗ overflow `t = (t + 1) & 0xFFFF;` · ✘ `t + 1 < 4294967296` |
| off W1 `assert((add(t, 1u32) & 0xFFFF) as int == odo(t as int, 1)) by (bit_vector);` | ✗ invariant maintained `t == odo(t0 as int, v.len() as int),` |

**W2 · R2 + R3 + R4 + R1:** cut a ribbon of length `total` into strips of width `w` and one last
strip with the rest (1 to `w` mm). The loop cuts while more than `w` mm are left (R3), so the last
strip is cut after the loop, at `pos`, and contiguity reaches it through R4's invariant.

| Experiment | Verifier |
|---|---|
| off W2 `pos < total,` | ✗ overflow `while total - pos > w` · ✗ postcondition `1 <= v[v.len() - 1].width,` · ✘ `0 <= total - pos` |
| off W2 `v.len() > 0 ==> v[v.len() - 1].start + v[v.len() - 1].width == pos,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < v.len() - 1 ==> v[k + 1].start == v[k].start + v[k].width,` · ✗ postcondition `forall\|k: int\| 0 <= k < v.len() - 1 ==> v[k + 1].start == v[k].start + v[k].width,` |

The exercise is W2 plus four things: every packet but the last has `plen == mtu` (one more
`forall` invariant), the first starts at 0 (the empty case under R4), W1's PSN with a 24-bit mask,
and R6's opcode form with four opcodes instead of three marks.

## Traps

- **Decide "last" before you push.** The opcode of a packet depends on whether it is the last
  one. Loop while `len - off > mtu`, so every packet in the loop is First or Middle, and push the
  Last (or Only) packet after the loop (R3, R6).
- **The invariant `opcode(k, pkts.len())` is wrong.** It calls the packet just pushed the last
  one, which the next pass contradicts. Use the "not the last one" form (R6).
- **Contiguity needs a fact about the cursor.** The pairwise clause alone does not reach the next
  packet: keep "the last packet pushed ends at `off`" (R4). It says nothing while `pkts` is
  empty, so `pkts[0].off == 0` needs invariants of its own.
- **`len - off` in the guard is exec code.** Keep `off < len` in the invariant (R3); it also
  makes the last packet's `plen` at least 1.
- **`mtu > 0` is a `requires` fact the loop does not see.** Without it the measure `len - off`
  is not known to shrink (R2).
- **Bit facts go in `by (bit_vector)` about `add(psn, 1u32)`**, not about the `int` `psn + 1`
  (R5). The mask by `0xFF_FFFF` is the sum mod `2^24` for every `u32`.
- **`off + mtu` cannot overflow** inside the loop: the guard says `len - off > mtu`, so
  `off + mtu < len`. No extra bound is needed.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| append a struct and read its fields | `v.push(S { f: e, .. });` gives `v[old len].f == e`, earlier entries unchanged | R1 |
| a loop that steps by a parameter terminates | `decreases total - pos`, `invariant w > 0` (restated) | R2 |
| "the rest fits in one piece" after the loop | `while total - pos > w` with `invariant pos < total`; afterwards `total - pos <= w` | R3 |
| pieces laid end to end | `invariant v.len() > 0 ==> v[v.len() - 1].start + v[v.len() - 1].width == pos` plus the pairwise `forall` | R4, W2 |
| the first piece at 0 | two invariants of your own: `pos` while `v` is empty, and `v[0]` once it is not | R4 |
| `(x + 1) & mask` as a sum mod `2^b` | `assert((add(x, 1u32) & 0xFFFF) as int == odo(x as int, 1)) by (bit_vector);` | R5 |
| a counter that wraps, per entry | `invariant t == odo(t0 as int, v.len() as int)` plus the mask step | W1 |
| a mark that depends on the final count | loop invariant in the "not the last one" form; push the last entry after the loop | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
