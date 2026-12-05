# M218 · R_Key decode and stale-key rejection: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u8`/`u32`/`u64`, `Vec` and its view
`v@`, `&mut self` with `old`/`final`, `spec fn`, `Ghost` values, enum results tested with `is`.
**Seen before, repeated here** so the sheet stands alone: `assert(F) by (bit_vector);` that
bridges `>>` and `&` to `/` and `%`, with `requires` that name `let` variables (E029, E113, E134);
an enum result specified with `is … <==>`, an overflow-safe range test, a narrowing cast made exact
by a known bound, and `Vec::set` (M217); `wrapping_add` (E043); a struct whose well-formedness a
`&mut self` method must keep, with a `Vec` field (M206). **New here:** a ghost `Seq` field updated
together with the `Vec` field it describes; a `u8` counter that wraps, paired with a ghost `nat`
that does not; a bridge that no exec code can avoid, because the spec reads stored state (the old
R_Key) in the arithmetic form while the well-formedness gives it only in the bit form.

**The model.** InfiniBand (IB) Architecture Vol 1, RC (reliable connected) transport only. In a
one-sided RDMA WRITE the requester's NIC writes straight into the responder's memory, so the
responder's NIC checks every request against a **memory region (MR)**: a registered byte range
`[base, base + len)` (`[a, b)` means the bytes `a` to `b - 1`) with access flags, of which only
remote write matters here, and a remote key, the **R_Key**, that the request must carry. A failed
check is answered with a *Remote Access Error* NAK (negative acknowledgement) and no data is
placed. Zero-length writes are left out (`requires n > 0`): IBA C9-88 says the responder does not
check their R_Key or address. The responder keeps its MRs in a table of slots. Following mlx5's
memory keys (mkeys), an R_Key is a `u32` whose high 24 bits are the slot index and whose low 8
bits are a **key byte**: `rkey == (index << 8) | key byte`, and the Linux driver reads the index
as `mlx5_mkey_to_idx(k) = k >> 8`. When a slot is registered again for other memory (here
`rebind`), its key byte changes, so a requester still holding the old R_Key is refused rather than
writing into memory it was never given. The model counts the bindings of slot `i` in a ghost
`nat`, `gens[i]`, and the slot's key byte is `gens[i] % 256`. An R_Key is **current** when its
index is a slot and its key byte is that slot's `gens % 256`. `rebind` must show that the R_Key
the slot stored before is no longer current: that is the stale-key property, for one rebind. A key
byte has 8 bits, so it comes back after 256 rebinds; this problem proves nothing about longer
sequences of rebinds.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M218` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, `failed this postcondition` under a clause whose proof mixes `>>`/`&` with `/`/`%` (the `<==>` of `check`, or `!final(self).current(..)` applied to the old R_Key) | the ordinary solver does not know what `>>` and `&` compute | a `by (bit_vector)` assert stating the bridge (R1) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the assert from its own `requires`: a bound or the equation for a `let` variable is missing there, or the fact is false at that width | add the missing fact to the assert's `requires` (R5) |
| assertion failed, on a fact about `>>` or `&` | a plain `assert` went to the ordinary solver | add `by (bit_vector)` (R1) |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave its type's range (`k + 1` at 255, `addr + n` past `u64::MAX`) | `wrapping_add` where wrapping is meant (R4); test in an order that makes each operation safe (R2) |
| postcondition not satisfied under `final(self).wf()` (or another well-formedness), tree `✘` on one conjunct | after the method, some entry of the struct no longer satisfies the predicate | the step that sets that entry or its ghost mirror (R6) |
| postcondition not satisfied under the `<==>` clause | some return gives the wrong variant for some input; the tree marks `✘` on a part that the return does not establish | return the error exactly when the condition fails (R2) |
| precondition not satisfied, pointing into `std_specs/vec.rs` | a `v[i]` read with `i` not known to be `< v.len()` | test the index first |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast whose value is not known to fit, printed beside a real error | make the fit known first (R3) |
| note: function body check: not all errors may have been reported | Verus stopped listing failures for that function | harmless: fix the listed ones and rerun |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, a hex mask
in decimal (`w & 4095`), `old(self)`/`final(self)` of `&mut self` as
`mut_ref_current(old(self))`/`mut_ref_future(old(self))`, and an `int` turned into a `nat` as
`clip(nat, …)`. A by-value parameter `x` appears as `old(x)`.

---

## Part 1 · `check`

Statement: given a well-formed table and a WRITE request (`rkey`, start address `addr`, length
`n > 0`), return `Ok` exactly when `rkey` is current, its slot's MR has `remote_write`, and
`[addr, addr + n)` lies inside that MR; otherwise `RemoteAccessError`. The spec reads `rkey` with
`index_of(rkey) = rkey / 256` and `key_of(rkey) = rkey % 256`, while `wf` describes each stored
R_Key with `>> 8` and `& 0xFF`. With the NIC's shift-and-mask decode, connecting the two forms is
the work.

### Decoding

**R1 · `assert(F) by (bit_vector);` with `F` relating `>>` and `&` to `/` and `%`** changes the
**context**. The ordinary solver knows nothing about what `w >> 12` or `w & 0xFFF` compute. The
bit-vector solver proves "the shift is division by `2^12`, the mask is the remainder mod `2^12`"
for every `u32` `w`, and afterwards the ordinary solver can use it. The exercise's split is 8 bits
instead of 12: shift by 8, mask `0xFF`, divide by 256. Placeholders: a timestamp word `w: u32`
with a 20-bit day above a 12-bit tick.

| Experiment | Verifier |
|---|---|
| probe `assert(w >> 12 == w / 0x1000);` | ✗ assertion `assert(w >> 12 == w / 0x1000);` |
| off R1 `assert(w >> 12 == w / 0x1000) by (bit_vector);` | ✗ postcondition `r.0 == w / 0x1000,` · ✘ `r.0 == old(w) / 4096` |
| off R1 `assert(w & 0xFFF == w % 0x1000) by (bit_vector);` | ✗ postcondition `r.1 == w % 0x1000,` · ✘ `r.1 == old(w) % 4096` |

The probe is the same fact without `by (bit_vector)`: the ordinary solver cannot prove it.

### The check itself

**R2 · an overflow-safe range test in an `is Pass <==>` result** changes the **goal list**. Exec
`s + m <= row0 + width` adds two overflow goals, which nothing guarantees for arbitrary inputs.
Test `s < row0`, then `m > width`; after them `s - row0` and `width - m` cannot underflow, and
`s - row0 > width - m` says the same as `s + m > row0 + width` over the integers. In a `||` chain
each test is checked knowing that the ones on its left were false. Each return proves both
directions of the `<==>`: `Pass` needs the condition, `Fail` needs its negation. Placeholders: the
guide's `enum Answer { Pass, Fail }`, a row of seats `[row0, row0 + width)`, a party at seats
`[s, s + m)`, all `u64`.

| Experiment | Verifier |
|---|---|
| probe `if s < row0 \|\| s + m > row0 + width { return Answer::Fail; }` | ✗ overflow `s + m > row0 + width` · ✘ `s + m < 18446744073709551616` |
| off R2 `if s < row0 \|\| m > width \|\| s - row0 > width - m { return Answer::Fail; }` | ✗ postcondition `a is Pass <==> (row0 <= s && s + m <= row0 + width),` · ✘ `old(s) + old(m) <= old(row0) + old(width)` |

The probe gives two overflow errors on its line: one for `s + m`, one for `row0 + width`.

In the exercise, decode `i = (rkey >> 8) as usize` (a `u32` always fits a `usize`), state R1's
bridge for `rkey` with 8 bits, return the error if `i` is not a slot, then read `mr = &self.mrs[i]`
and do R2's test with the key bytes as one more condition. Compare them as `mr.rkey & 0xFF` against
`rkey & 0xFF`: `wf` says the first is `gens[i] % 256`, and R1 says the second is `rkey % 256`.
Decoding the request with `rkey / 256` and comparing against `rkey % 256` also verifies, without
R1, because the request's R_Key may be decoded in either form. The stored R_Key in `rebind` has no
such choice.

## Part 2 · `rebind`

Statement: on a well-formed table and a slot `idx`, give the slot a new `base`, `len` and
`remote_write`, add 1 to `gens[idx]`, leave every other slot as it was, and keep `wf`. `wf` then
forces the stored R_Key to be `idx` above the next key byte, `(gens[idx] + 1) % 256`. The last
ensures clause is the stale-key property for one rebind: the R_Key the slot stored before is not
current after. `current` reads that key with `/ 256` and `% 256`, and the only facts about it come
from the old `wf`, written with `>> 8` and `& 0xFF`. So R1's bridge is needed here too, for the old
key `k0 = self.mrs[idx].rkey`, both the shift and the mask. Without it the clause fails, and it
still fails with either half alone.

### The next key byte

**R3 · a narrowing cast `x as u8`** changes the **context** only where `x` is known to fit: then
the result equals `x`. Without such a fact its value is unknown (it is not known to be
`x % 256`). The fact can come from anywhere. In the guide it is a `requires` saying `x` is a
remainder mod 256; in the exercise it is `wf`, which says the old key byte `mrs[idx].rkey & 0xFF`
is `gens[idx] % 256`, so `(k0 & 0xFF) as u8` needs no further bit fact. The same holds
for `idx as u32`: `idx < mrs.len() <= 0x100_0000` comes from the `requires` and `wf`.
Placeholders: `x: u32`, a ghost count `t: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `x == t % 256,` | ✗ postcondition `b == x,` |
| probe `assert(x < 256);` | ✓ known |

**R4 · `d.wrapping_add(1)` on a `u8` next to a ghost `nat`** changes the **context**: the result is
`(d + 1) % 256`, with no overflow goal, and from `d == n % 256` the verifier gets
`(d + 1) % 256 == (n + 1) % 256` by itself. The ghost field is updated by assigning a new value,
`self.n = Ghost(self.n@ + 1);`. Placeholders: an odometer `struct Odo { d: u8, n: Ghost<nat> }`,
its 8-bit digit `d` showing the true distance `n` mod 256 (`shows`).

| Experiment | Verifier |
|---|---|
| probe `self.d = self.d + 1;` | ✗ overflow `self.d = self.d + 1;` · ✗ postcondition `final(self).shows(),` |
| off R4 `self.d = self.d.wrapping_add(1);` | ✗ postcondition `final(self).shows(),` · ✘ `(mut_ref_future(old(self))).shows()` |
| off R4 `self.n = Ghost(self.n@ + 1);` | ✗ postcondition `final(self).n@ == old(self).n@ + 1,` · ✗ postcondition `final(self).shows(),` |
| probe `assert(self.d == (old(self).d + 1) % 256);` | ✓ known |

The probe `self.d + 1` runs before the wrapping line, so the digit also moves twice and `shows`
fails as well.

### Packing the new R_Key

**R5 · `assert(F) by (bit_vector) requires A;`** changes the **goal list**: each `A` is first a
goal for the ordinary solver, then the bit-vector solver proves `F` from `A` alone. It sees neither
the function's `requires` nor what a `let` variable was bound to, so `A` carries both: the bounds
(a day of `2^20` or more, or a tick of `2^12` or more, would not survive the packing) and the
equation for `w`. Placeholders: `day tick: u32` with `day < 0x10_0000`, `tick < 0x1000`, and
`w = (day << 12) | tick`.

| Experiment | Verifier |
|---|---|
| probe `assert(w >> 12 == day && w & 0xFFF == tick) by (bit_vector);` | ✗ assertion `assert(w >> 12 == day && w & 0xFFF == tick) by (bit_vector);` |
| probe `assert(w >> 12 == day && w & 0xFFF == tick) by (bit_vector) requires w == (day << 12) \| tick;` | ✗ assertion `assert(w >> 12 == day && w & 0xFFF == tick) by (bit_vector) requires w == (day << 12) \| tick;` |
| off R5 `assert(w >> 12 == day && w & 0xFFF == tick) by (bit_vector) requires day < 0x10_0000, tick < 0x1000, w == (day << 12) \| tick;` | ✗ postcondition `w >> 12 == day,` · ✗ postcondition `w & 0xFFF == tick,` · ✘ `w >> 12 == old(day)` · ✘ `w & 4095 == old(tick)` |

Both probes print "bitvector assertion not satisfied": the first has no `requires` at all, the
second is missing the bounds.

### Storing the entry

**R6 · `self.v.set(j, S { .. })` together with `self.g = Ghost(self.g@.update(j, ..))`** changes
the **context**: afterwards entry `j` of the `Vec` field and of the ghost `Seq` field hold the new
values, and every other entry is unchanged. So a well-formedness `forall` over the entries is kept
at every `i != j` by itself, and only entry `j` needs its two new values to agree. A struct literal
may use field shorthand: `Jar { ml: v, sealed }`. Placeholders: `struct Jar { ml: u64, sealed: bool }`,
`struct Shelf { jars: Vec<Jar>, ns: Ghost<Seq<nat>> }` with `agrees`: `jars[i].ml == ns[i]` for
every `i`.

| Experiment | Verifier |
|---|---|
| off R6 `self.jars.set(j, Jar { ml: v, sealed });` | ✗ postcondition `final(self).agrees(),` · ✘ `(mut_ref_future(old(self))).jars.view().index(i).ml == (mut_ref_future(old(self))).ns.index(i)` |
| off R6 `self.ns = Ghost(self.ns@.update(j as int, v as nat));` | ✗ postcondition `final(self).agrees(),` · ✗ postcondition `final(self).ns@ == old(self).ns@.update(j as int, v as nat),` |
| probe `assert(self.jars[j as int].ml == v);` | ✓ known |

### Worked combinations

**W1 · R1 + R5:** advance the tick of a timestamp word, wrapping at `2^12`, and keep its day.
Decode with `>>` and `&` and bridge both to `/` and `%` (R1, with `requires` naming the `let`
variables as in R5), step the tick in arithmetic, pack again, and prove the new word's fields
(R5). The second assert's `requires` say what `day` is (`day == w >> 12`) rather than bound it: the
bit-vector solver derives `day < 2^20` from that by itself.

| Experiment | Verifier |
|---|---|
| off W1 `assert(day == w / 0x1000 && t == w % 0x1000) by (bit_vector) requires day == w >> 12, t == w & 0xFFF;` | ✗ postcondition `w2 / 0x1000 == w / 0x1000,` · ✗ postcondition `w2 % 0x1000 == (w % 0x1000 + 1) % 0x1000,` · ✗ overflow `let t2 = (t + 1) % 0x1000;` |
| off W1 `assert(w2 / 0x1000 == day && w2 % 0x1000 == t2) by (bit_vector) requires day == w >> 12, t2 < 0x1000, w2 == (day << 12) \| t2;` | ✗ postcondition `w2 / 0x1000 == w / 0x1000,` · ✗ postcondition `w2 % 0x1000 == (w % 0x1000 + 1) % 0x1000,` · ✘ `w2 / 4096 == old(w) / 4096` · ✘ `w2 % 4096 == (old(w) % 4096 + 1) % 4096` |

Without the first assert the verifier does not even know `t < 2^12`, so `t + 1` may overflow.

**W2 · R4 + R6:** a row of 8-bit dials, dial `i` showing the ghost count `ns[i]` mod 256; turn
dial `j` one step. The dial wraps (R4); the `Vec` and the ghost `Seq` change at `j` only (R6).

| Experiment | Verifier |
|---|---|
| off W2 `self.ds.set(j, d.wrapping_add(1));` | ✗ postcondition `final(self).show(),` · ✘ `(mut_ref_future(old(self))).ds.view().index(i) == (mut_ref_future(old(self))).ns.index(i) % 256` |
| off W2 `self.ns = Ghost(self.ns@.update(j as int, self.ns@[j as int] + 1));` | ✗ postcondition `final(self).show(),` · ✗ postcondition `final(self).ns@ == old(self).ns@.update(j as int, old(self).ns@[j as int] + 1),` |

The exercise packs like W1, with an 8-bit key byte under a 24-bit index (`a = idx as u32`,
`r = (a << 8) | (k2 as u32)`), and stores like W2, with an `Mr` literal in place of the dial and
the key byte as the wrapping counter.

## Traps

- **`>>` and `&` mean nothing outside `by (bit_vector)`**, and `current` uses `/` and `%`. In
  `check`, decoding with `>>` and `&` needs the bridge for the request's R_Key, or the `<==>` fails
  even though the code is right (R1); decoding with `/` and `%` sidesteps it. In `rebind` nothing
  sidesteps it: the last clause applies `current` to the old stored R_Key, which `wf` describes only
  with `>>` and `&`. Bridge both the shift and the mask for `k0`.
- **Compare key bytes in the form `wf` uses.** `wf` states the stored byte as `mr.rkey & 0xFF`.
  Comparing `mr.rkey % 256 == rkey % 256` leaves the verifier without a link from
  `mr.rkey % 256` to `gens[i] % 256`, and the `<==>` fails.
- **A bit-vector assert sees only its own `requires`.** Not the function's `requires`, not `wf`,
  not what `r` was bound to. Leaving out the bound on `a` or the equation for `r` gives
  "bitvector assertion not satisfied" (R5).
- **`k + 1` on a `u8` overflows at 255.** The key byte is meant to wrap: use `wrapping_add` (R4).
  The ghost `gens` does not wrap, and `(g + 1) % 256` is what the wrapped byte equals.
- **A narrowing cast is exact only where the fit is known** (R3). Here `wf` supplies it for the old
  key byte and bounds the table for `idx as u32`; no extra bit fact is needed.
- **Update the ghost field too.** Storing the new `Mr` without `self.gens = Ghost(…)` breaks both
  `wf` (the key byte no longer matches `gens`) and the `gens` clause (R6).
- **`addr + n` can overflow `u64`** in exec code (R2), as in M217.
- **One rebind, not a window.** The proved property is that the key stored just before is
  refused. A key byte has 8 bits, so after 256 rebinds an old R_Key would be current again; a
  claim about many rebinds would need its own lemma over `gens`, which this problem does not ask.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `>>`, `&` as `/`, `%` | `assert(x >> 8 == x / 256 && x & 0xFF == x % 256) by (bit_vector);` | R1 |
| `off + k <= cap` without overflow | `k > cap \|\| off > cap - k` (then reject) | R2 |
| an enum result that is `Ok` exactly when `P` | `ensures r is Ok <==> P`; reject on `!P` first, then `Ok` | R2 |
| a narrowing cast that is exact | make `x < 256` known first (from `requires`, `wf`, or a bit fact), then `x as u8` | R3 |
| an 8-bit counter that wraps | `k.wrapping_add(1)` (is `(k + 1) % 256`, no overflow goal) | R4 |
| a bit fact about `let` variables | `assert(F) by (bit_vector) requires bounds, r == (a << 8) \| b;` | R5, W1 |
| pack an index above a byte | `let r = (a << 8) \| (b as u32);` with `a < 0x100_0000` | R5 |
| update a ghost field | `self.g = Ghost(self.g@ + 1);`, `self.g = Ghost(self.g@.update(j as int, e));` | R4, R6 |
| replace one struct entry of a `Vec` field | `self.v.set(j, S { f: e, g });` | R6, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
