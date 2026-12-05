# M224 · Cumulative ACK with 24-bit PSNs: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`, `spec fn`, structs, `&mut self`
with `old`/`final`, early return. **Seen before, repeated here** so the sheet stands alone: a
`bit_vector` assert with `requires` that turns `& 0xFF_FFFF` into `% 2^24` (E134), and `&mut self`
with an early return that changes nothing (E135), and a `Ghost<nat>` field that mirrors a
truncated register, assigned with `Ghost(…)` (M222's `ci_g`). **New here:** `wrapping_sub`, a
bit-vector bridge through a local (never a field), a witness assert that refutes a `forall` on the
left of an `==>`, the half-window distance between two mirrored registers, and a uniqueness fact
the solver proves alone.

**The model.** InfiniBand (IB) Architecture Vol 1, RC (reliable connected) transport only. On one
RC connection the *requester* sends packets, each stamped with a **PSN** (packet sequence number),
one more than the previous packet's. A PSN has 24 bits, so it wraps from `0xFF_FFFF` back to 0:
`psn_add(p, k) = (p + k) mod 2^24` is the PSN `k` packets after `p`. The *responder* answers with
an **ACK** (acknowledgement) carrying a PSN `a`. ACKs are *cumulative*: an ACK of `a` acknowledges
the packet with PSN `a` and every earlier one, so the responder need not ACK every packet. The
requester keeps two 24-bit registers: `una`, the PSN of the oldest unacknowledged packet, and
`nxt`, the PSN the next new packet will get (the names come from TCP's `snd.una`/`snd.nxt`). The
packets with PSNs from `una` up to, but not including, `nxt` are *outstanding*. When an ACK
arrives, the requester retires the outstanding packets up to `a` and moves `una` past `a`. An ACK
whose PSN is not that of an outstanding packet (*stale*: already acknowledged, typically a
duplicate after a retransmission; or *bogus*: never sent) changes nothing. Because PSNs wrap,
"is `a` outstanding?" is decided by 24-bit distances: how far `a` lies past `una`, compared with how
far `nxt` lies past `una`. That works only while fewer than half the PSN space, `2^23` packets,
is outstanding. IB's transport rules keep the outstanding PSNs inside that half-space, and the
model freezes the bound in `wf`. (Linux's soft-RoCE driver `rxe` compares PSNs the same way, by the
sign of the 32-bit difference shifted left by 8.) The proof needs the true positions, so `una_g`
and `nxt_g` count the same packets without truncation: ghost `nat` *mirrors*, with `una` equal to
`una_g mod 2^24` and `nxt` equal to `nxt_g mod 2^24`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M224` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied under `final(self).wf()`, tree `(mut_ref_future(old(self))).wf() ✘` | a register and its ghost mirror disagree at return, or the window bound is lost | bridge the mask that computed the register (R2, R3); assign the ghost field (R3) |
| postcondition not satisfied under a clause `(forall\|d: int\| …) ==> …` | on this path the right side is false, and the solver could not show the `forall` false | a witness assert that names the `d` (R4) |
| postcondition not satisfied under `forall\|d: int\| … ==> …` | a fact about one of the masked distances is missing | the bit-vector bridge of that distance (R2, W1) |
| assertion failed (on a plain `assert` about `x & m`) | the ordinary solver gives `&` no arithmetic meaning | `assert(…) by (bit_vector) requires …;` (R2) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`, which here are missing | pass the definition of the local in: `requires m == x & 0xFFF` (R2) |
| unsupported for bit-vector: expression conversion … `Field(` … `field: "una"` … | a `bit_vector` assert mentions a struct field. Verus stops before verifying, with no results line | mask into a local, bridge the local, then store it (R3) |
| mismatched types … expected `nat`, found `int` | a ghost sum `self.una_g@ + …` is an `int`, and `Ghost<nat>` wants a `nat` | `Ghost((self.una_g@ + d + 1) as nat)` (R3) |
| possible arithmetic underflow/overflow | an exec `x - y` on `u32` may go below 0 | `x.wrapping_sub(y)` when the wrap is meant (R1) |
| Resource limit (rlimit) exceeded | the solver searched too long for a fact it was not given, typically a missing bridge | add the missing bit-vector bridge, not more asserts |
| note: function body check: not all errors may have been reported | Verus stopped listing failures for this function | harmless: fix the listed ones and rerun |

In the trees Verus writes `old(self)`/`final(self)` of `&mut self` as
`mut_ref_current(old(self))`/`mut_ref_future(old(self))`, and a by-value parameter `a` as `old(a)`.

---

## Part 1 · `on_ack`

Statement: given a well-formed requester `self` (registers equal to their mirrors mod `2^24`, fewer
than `2^23` outstanding packets) and an ACK PSN `a < 2^24`, keep `wf` and `nxt_g`. If an
outstanding packet `una_g + d` (`0 <= d < nxt_g - una_g`) has PSN `a`, that is,
`psn_add(una_g, d) == a`, set `una_g` to `una_g + d + 1` and return `d + 1`. If none has, change
nothing and return 0. The clauses quantify over the unbounded `d` against the ghost `una_g`, so a
solution cannot just restate the 24-bit formula: it has to connect the registers to the mirrors.

### Distances on the 24-bit registers

**R1 · `x.wrapping_sub(y)`** changes the **context** and adds no underflow goal: afterwards the
result is `x - y` when `x >= y`, and `x - y + 2^32` otherwise, which is `x - y` mod `2^32`. A plain
exec `x - y` on `u32` instead adds the goal `0 <= x - y`. Since `2^24` divides `2^32`, the low 24
bits of the wrapped difference are the 24-bit distance from `y` to `x`. Placeholders: `x y: u32`.

| Experiment | Verifier |
|---|---|
| probe `r = x - y;` | ✗ overflow `r = x - y;` · ✘ `0 <= x - y` |
| off R1 `r = x.wrapping_sub(y);` | ✗ postcondition `r as int == if x >= y { x - y } else { x - y + 0x1_0000_0000 },` |

**R2 · `assert(m == x % 0x1000) by (bit_vector) requires m == x & 0xFFF;`** changes the
**context**. The ordinary solver gives `&` no arithmetic meaning, so `x & 0xFFF` is an unknown
number to it. The bit-vector solver proves the fact about the fixed-width values, but it sees only
the assert's own `requires`, not the `let` above it, so the definition of `m` goes in the
`requires`. Afterwards `m == x % 4096` is known, and the ordinary solver can work with it.
Placeholders: `x m: u32`, a 12-bit mask `0xFFF`.

| Experiment | Verifier |
|---|---|
| probe `assert(m == x % 0x1000);` | ✗ unknown |
| probe `assert(m == x % 0x1000) by (bit_vector);` | ✗ assertion `assert(m == x % 0x1000) by (bit_vector);` |
| off R2 `assert(m == x % 0x1000) by (bit_vector) requires m == x & 0xFFF;` | ✗ postcondition `m as int == x % 0x1000,` |

The second probe's message is "bitvector assertion not satisfied": without the `requires`, `m` is
any 32-bit value to the bit-vector solver.

### The ghost mirror

**R3 · a `Ghost<nat>` field mirroring a truncated register** (as in M222) changes the
**context** only when it is assigned: `self.reading = Ghost(e);` makes `self.reading@ == e` known. `self.reading@ + k`
is an `int`, so it is cast `as nat`; without the cast the line is rejected before verification
with "mismatched types … expected `nat`, found `int`". The register is updated the way hardware
does it (add, then mask), and the mask is bridged in a **local** before the local is stored: a
`bit_vector` assert cannot mention a struct field. Placeholders: the guide's
`struct Meter { dial: u32, reading: Ghost<nat> }`, whose 12-bit `dial` shows `reading mod 4096`
(its `wf()`), and `k: u32 < 4096`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(nd == b % 0x1000) by (bit_vector) requires nd == b & 0xFFF;` | ✗ postcondition `final(self).wf(),` · ✘ `(mut_ref_future(old(self))).wf()` |
| probe `assert(self.dial == b % 0x1000) by (bit_vector) requires self.dial == b & 0xFFF;` | ✗ unknown (Verus stops before verifying: "unsupported for bit-vector: expression conversion", naming the field dial) |
| off R3 `self.reading = Ghost((self.reading@ + k) as nat);` | ✗ postcondition `final(self).wf(),` · ✗ postcondition `final(self).reading@ == old(self).reading@ + k,` · ✘ `(mut_ref_future(old(self))).wf()` |

### The witness

**R4 · a witness assert** changes the **context**: it puts the term `ahead(t, k)` for one
particular `k` in front of the solver. A `forall` on the **left** of an `==>` in an `ensures` must
be shown false whenever the right side does not hold. The solver tries a `forall` only at terms it
has seen, so it needs one `k` that breaks it, written as a fact: `assert(ahead(t as int, k as int) == g);`.
The same assert proves an `exists` goal, which is the same question. Placeholders: the guide's
`ahead(start, steps) = (start + steps) mod 4096`, `t g: u32 < 4096`, `found: bool`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|j: int\| 0 <= j < 0x1000 && ahead(t as int, j) == g);` | ✗ unknown |
| off R4 `assert(ahead(t as int, k as int) == g);` | ✗ postcondition `(forall\|k: int\| 0 <= k < 0x1000 ==> ahead(t as int, k) != g) ==> !found,` |

### Worked combinations

**W1 · R1 + R2:** how far the meter `hi` is ahead of the meter `lo`, from their dials alone. Their
readings differ by less than 2048, half the dial, so the 12-bit difference of the dials is exactly
the difference of the readings. Once the mask is bridged, the solver does that modular arithmetic
by itself, with the `wf()` of both meters: nothing else is written.

| Experiment | Verifier |
|---|---|
| off W1 `assert(g == x % 0x1000) by (bit_vector) requires g == x & 0xFFF;` | ✗ postcondition `g == hi.reading@ - lo.reading@,` |
| probe `assert(g < 0x800);` | ✓ known |

**W2 · R1 + R2 + R4:** within the next `n <= 2048` units, after how many does the meter's dial
first show `g`? Return `j + 1` when it shows `g` after `j` units, and 0 when it never does in that
span. The 12-bit distance `d` from the dial to `g` decides: `d >= n` means never. On the found
path the witness refutes the second clause's `forall`. That no other `j < n` has
`ahead(reading, j) == g` needs nothing: the span is shorter than the dial, and the solver proves
the uniqueness alone, as the probe shows.

| Experiment | Verifier |
|---|---|
| off W2 `assert(d == x % 0x1000) by (bit_vector) requires d == x & 0xFFF;` | ✗ assertion `assert(ahead(m.reading@ as int, d as int) == g);` · ✗ postcondition `forall\|j: int\| 0 <= j < n && ahead(m.reading@ as int, j) == g ==> k == j + 1,` |
| probe `assert(forall\|j: int\| 0 <= j < n && ahead(m.reading@ as int, j) == g ==> j == d);` | ✓ known |
| off W2 `assert(ahead(m.reading@ as int, d as int) == g);` | ✗ postcondition `(forall\|j: int\| 0 <= j < n ==> ahead(m.reading@ as int, j) != g) ==> k == 0,` · ✘ `k == 0` |

The exercise is W2 with a second distance taken from a register (W1's gap, between `una` and
`nxt`, in place of the fixed `n`), followed by R3's update of a register and its mirror.

## Traps

- **`a - self.una` underflows** in exec code whenever the PSN has wrapped. Use `wrapping_sub`
  and mask with `0xFF_FFFF` (R1).
- **The ordinary solver does not know what `&` computes.** Each masked local needs its own
  `bit_vector` assert, and that assert sees only its own `requires` (R2).
- **A `bit_vector` assert cannot mention `self.una`** (or any field): Verus stops with
  "unsupported for bit-vector". Mask into a local, bridge the local, then store it (R3).
- **The window bound does the work.** `w == nxt_g - una_g` holds only because fewer than `2^23`
  packets are outstanding; it comes from `wf` once `w` is bridged (W1). Nothing more is written.
- **Check before changing anything.** On a stale or bogus ACK the spec says the whole struct is
  unchanged, ghost fields included.
- **The "nothing changes" clause is also a goal on the accept path.** Its left side is a `forall`
  that the solver must refute there, which takes the witness assert (R4). Without it the error
  points at the accept path's `d + 1`.
- **The new `una` can be `a + 1` masked or `una + d + 1` masked.** They are equal mod `2^24`,
  neither overflows a `u32` (`una < 2^24`, `d < 2^23`), and both verify; `a + 1` is just shorter.
- **`Ghost(self.una_g@ + d + 1)` is a type error:** the sum is an `int`. Cast it `as nat`.
- **Uniqueness is free.** You do not need an `assert forall` showing that only one `d` in the
  window has PSN `a`: the window is shorter than `2^24`, and the solver proves it (W2's probe).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a 24-bit distance from `y` to `x` | `let t = x.wrapping_sub(y); let d = t & 0xFF_FFFF;` | R1 |
| tell the solver what a mask is | `assert(d == t % 0x100_0000) by (bit_vector) requires d == t & 0xFF_FFFF;` | R2 |
| store a masked register | mask into a local, bridge the local (R2), then `self.r = local;` | R3 |
| advance a ghost mirror | `self.g = Ghost((self.g@ + k) as nat);` | R3 |
| refute a `forall` on the left of `==>` (or prove an `exists`) | `assert(f(c) == v);` for the one `c` that breaks it | R4 |
| a register distance equals the mirror distance | bridge the mask; the window bound in `wf` does the rest | W1 |
| "only one `d` in the window" | nothing: the solver proves it when the window is shorter than the modulus | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
