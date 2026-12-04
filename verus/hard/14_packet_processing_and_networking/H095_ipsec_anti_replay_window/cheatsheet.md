# H095 · IPsec anti-replay window: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`, `spec fn` and `proof fn` with `requires`/`ensures`, `u16`/`u64`,
`if`/`return`, struct methods with `&mut self` and `old(self)`/`final(self)` in `ensures`, `Set`
with `contains`/`insert`/`remove`, `forall` and `&&&`, lemma calls in `proof { }` blocks, and
`assert(F) by (bit_vector);` on a fixed-width fact (M121). **New here:** bit lemmas with a
variable shift amount, `forall` over bit positions proved by the bit-vector solver, constant
shifts that the ordinary solver cannot evaluate, `assert forall … implies … by { lemma(i); }` to
lift a per-bit lemma to every bit, exec shift-amount goals, and a `Ghost<Set<_>>` field updated
next to the exec fields it describes.

**Terms.** *IPsec ESP* (RFC 4303) protects IP packets; every packet of one *security association*
(one sender-to-receiver key) carries a sequence number that the sender increments. The receiver's
*anti-replay check* (§3.4.3) rejects a packet whose number it has already accepted. It keeps only
a *sliding window*: `top`, the highest number accepted so far, and a 64-bit bitmap `bm` in which
bit `i` (bit 0 the least significant, read as `(bm >> i) & 1`) is 1 when number `top - i` was
accepted. A number above `top` moves the window up; a number in `top - 63 ..= top` is checked
against its bit; anything older is rejected. *Extended sequence numbers* are the 64-bit form;
this problem uses them directly and assumes they never wrap. The ghost set `acc` is the abstract
state, every number accepted so far: proofs use it, exec code cannot read it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H095` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause; for `final(self).inv()`, the new field values were not shown to satisfy `inv` | the lemma call whose `ensures` is that clause, made before the fields change |
| assertion failed, on an `assert forall … by { }` | for an arbitrary position `i`, the block did not give the body | the per-bit lemma call (or bit fact) the block is missing (R4) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the `by (bit_vector)` fact from its own `requires` lines; the function's `requires` are not visible to it | add the needed bounds after `requires` on the assert itself (R1) |
| possible bit shift underflow/overflow | an exec `x << d` or `x >> d` whose amount `d` may be 64 or more (16 or more on `u16`) | test the large amounts first and return or use a constant (R5) |
| possible arithmetic underflow/overflow | an exec `-` on `u64` may go below 0 (`self.top - seq` when `seq > self.top`) | compute it only in the branch where it is non-negative |
| precondition not satisfied, at a lemma call, pointing at one of its `requires` | the lemma's `requires` is not known at the call, with the arguments put in | call it where the facts hold: on `*self` before the fields are assigned |
| cannot call function `vstd::set::Set::contains` with mode spec | exec code read the ghost set; Verus stops before verifying | read the bitmap instead; `acc` appears only in specs and proofs |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `old(self)` as `mut_ref_current(old(self))` and `final(self)` as
`mut_ref_future(old(self))`; every parameter `x` prints as `old(x)`. A ghost field's view
`self.acc@` prints as `self.acc`, and `s.contains(x)` on it as `s.to_iset().contains(x)`.
`clip(u64, e)` is `e as u64`, and `tmp%` is an argument computed earlier (`tmp%.inv()` is `inv`
of the struct passed in). Precedence is dropped: `x >> i & 1 == 1` is `((x >> i) & 1) == 1`. Hex
literals print in decimal (`0xFFFE` is `65534`).

---

## Part 1 · `inv`

Statement: you write the body of the window's invariant. `new` must establish it, and
`check_and_update` assumes it and must restore it. Because exec code cannot read `acc`, the answer
"is `seq` in `acc`?" has to come from `bm`, and `inv` is the only place that says the two agree.
The spec cannot be met by a trivial `inv`: `new` has a fixed `top == 0` and empty `acc`, and
`check_and_update` must give the exact answer from every state that satisfies `inv`.

No new construct here: `inv` is an `&&&` of two `forall`s. Its bitmap conjunct has the shape of
the guide's `Lot.inv`, "bit `k` is 1 exactly when `k` is in the set", with the spot `k` replaced
by the number `top - i`. Two details decide whether the milestones go through:

- the conjunct "every accepted number is at most `top`" is what makes the positions uncovered by
  a forward move (and the whole bitmap after a reset) correctly read "not accepted";
- positions are bounded by `i <= top` as well as `i < 64`, so that every position the milestones
  reason about names a real sequence number `top - i` (see the Traps).

In the solution, dropping the first conjunct gives "assertion failed" on `lemma_advance`'s
`assert forall`; dropping the second gives that, the same in `lemma_mark`, and "postcondition not
satisfied" on `check_and_update`'s `r == (…)`.

## Part 2 · `new`

Statement: the struct literal is given (`top` 0, `bm` 0, empty `acc`); `inv` must hold for it.
The parts follow the holes, so R2 comes before R1 here; `guide.rs` keeps the order R1–R6.

### A bit fact about a constant

**R2 · `assert(forall|k: u16| k < 16 ==> (0u16 >> k) & 1 == 0) by (bit_vector);`** changes the
**context**. The ordinary solver gives `>>`, `<<`, `&` and `|` no arithmetic meaning, not even on
constants, so an invariant stated with shifts is unknown for the literal a constructor writes. The
bit-vector solver proves the fact for every position at once (a `forall` is allowed inside
`by (bit_vector)` when its body is pure bit arithmetic), and afterwards it is known.
Placeholders: the guide's `Lot` with a `u16` mask and a ghost `Set<u16>` of taken spots.

| Experiment | Verifier |
|---|---|
| probe `assert((0u16 >> 3u16) & 1 == 0);` | ✗ unknown |
| off R2 `assert(forall\|k: u16\| k < 16 ==> (0u16 >> k) & 1 == 0) by (bit_vector);` | ✗ postcondition `l.inv()` · ✘ `l.taken.to_iset().contains(k)` |

In the exercise the fact is about `0u64` and positions below 64; without it, `new` fails with
"postcondition not satisfied" on `r.inv()`.

## Part 3 · `check_and_update` and the milestones

Statement: accept `seq` exactly when it is above `top`, or inside the window (`top - seq < 64`) and
not in `acc`. An accepted `seq` joins `acc`; a rejected one changes nothing in `acc`; `top`
becomes `seq` when `seq > top`; `inv` holds again at the end.

### Bit lemmas

**R1 · a proof fn whose body is `assert(F) by (bit_vector) requires A;`** changes the **goal
list**: each `A` is a goal where the assert stands, and the bit-vector solver proves `F` from the
`A` lines alone (the fn's own `requires` are not visible to it). Shift amounts may be variables.
The lemma's `ensures` is then usable by the ordinary solver at every call. Placeholders: clearing
bit `k` of a `u16` `x`, read at position `i`.

| Experiment | Verifier |
|---|---|
| probe `assert(((x >> k) >> 1u16) & 1 == (x >> ((k + 1) as u16)) & 1) by (bit_vector);` | ✗ unknown |
| probe `assert(((x >> k) >> 1u16) & 1 == (x >> ((k + 1) as u16)) & 1) by (bit_vector) requires k < 16;` | ✓ known |
| probe `assert(x << 16u16 == 0) by (bit_vector);` | ✓ known |
| off R1 `assert(((x & !(1u16 << k)) >> i) & 1 == if i == k { 0u16 } else { (x >> i) & 1 }) by (bit_vector) requires k < 16, i < 16;` | ✗ postcondition `((x & !(1u16 << k)) >> i) & 1 == if i == k { 0 } else { (x >> i) & 1 }` |

The first probe fails because without `k < 16` the `u16` addition `k + 1` can wrap to 0. The third
shows that inside `by (bit_vector)` a shift by the full width is simply 0; exec code may not do it
(R5). In the exercise, `lemma_shl_bit` and `lemma_set_bit` are each one such assert; without its
`requires` line each gives "bitvector assertion not satisfied". Only `i < 64` is needed there (the
shift amount needs no bound, by the third probe); the solution also lists `d < 64`, which is harmless.

### A constant shift is still a shift

**R3 · `assert(!(1u16 << 0u16) == 0xFFFEu16) by (bit_vector);`** changes the **context**. The
ordinary solver does not know `1u16 << 0u16 == 1`. So a lemma stated with `1 << k` does not apply,
at `k = 0`, to code that writes the constant. One bit_vector assert about the constant links the
two; afterwards the lemma's instance matches. Placeholders: clearing bit 0 with the mask `0xFFFE`.

| Experiment | Verifier |
|---|---|
| probe `assert(!(1u16 << 0u16) == 0xFFFE);` | ✗ unknown |
| off R3 `assert(!(1u16 << 0u16) == 0xFFFEu16) by (bit_vector);` | ✗ postcondition `((x & 0xFFFE) >> i) & 1 == if i == 0 { 0 } else { (x >> i) & 1 }` |

In the exercise the code sets bit 0 with `| 1`, and `lemma_set_bit` speaks of `1u64 << d`: the
link is `1u64 << 0u64 == 1`.

### From one bit to every bit

**R4 · `assert forall|i| P(i) implies Q(i) by { lemma(.., i); }`** changes the **context**: it
proves `Q` for an arbitrary `i` from `P` and the block, then the `forall` is known. When `Q` mixes
bits with a `Set` (which the bit-vector solver cannot see), this is how a per-bit lemma reaches
every bit. Here the `forall` is the `inv` of a struct literal, with the new field values put in:
the lot after spot `k` is freed. Placeholders: `Lot`, the mask after clearing bit `k`.

| Experiment | Verifier |
|---|---|
| off R4 `r1_clear_bit(l.mask, k, i);` | ✗ assertion `(((m >> i) & 1 == 1) <==> l.taken@.remove(k).contains(i))` · ✘ `l.taken.remove(k).to_iset().contains(i)` · ✘ `m >> i & 1 == 1` |

In the exercise `lemma_mark` is exactly this shape with `lemma_set_bit`. `lemma_advance` has two
shapes of the new bitmap inside one block: after a reset (`d >= 64`) a fact about the constant 1
(as R2: `(1u64 >> i) & 1` is 1 only at `i == 0`); after a shift, R3's constant fact and both bit
lemmas, `lemma_set_bit(r.bm << d, 0, i)` and `lemma_shl_bit(r.bm, d, i)`. Without any one of these
four facts the `assert forall` fails ("assertion failed").

### Exec shifts

**R5 · an exec shift `x << d`** adds a **goal**: `d` below the width (16 for `u16`, 64 for
`u64`), reported as "possible bit shift underflow/overflow". Handle the large amounts first.
Placeholders: `x, d: u16`.

| Experiment | Verifier |
|---|---|
| off R5 `if d >= 16 { return 0; }` | ✗ overflow `x << d` · ✘ `d < 16` |

The exercise has two such shifts. Ahead of the window, `bm << d` needs `d < 64`; for `d >= 64`
nothing of the old window survives and the new bitmap is `1` (only `seq` itself). In the window,
`bm >> d` needs `d < 64`, which is the "too old" test the RFC asks for anyway. Without the reset
case, or without the too-old return, the exercise gives exactly this error on the shift.

### The ghost set

**R6 · a `Ghost<Set<T>>` field** changes the **context** when it is assigned: after
`self.taken = Ghost(e);` the verifier knows `self.taken@ == e`, and the other fields keep their
values. Exec code never reads it; it is updated next to the real fields it describes.
Placeholders: the lot's set of taken spots.

| Experiment | Verifier |
|---|---|
| off R6 `self.taken = Ghost(self.taken@.remove(k));` | ✗ postcondition `final(self).taken@ == old(self).taken@.remove(k)` · ✘ `(mut_ref_future(old(self))).taken == (mut_ref_current(old(self))).taken.remove(old(k))` |
| probe `assert(!self.taken@.contains(k));` | ✓ known |

### Worked combination

**W1 · R4 + R5 + R6:** free spot `k` of a lot and keep `inv`. Spots 16 and up do not exist: return
first (R5). Call the lemma on the struct value `*self` **before** the fields change (its `ensures`
is `inv` of the new literal, R4), then update the mask and the ghost set together (R6).

| Experiment | Verifier |
|---|---|
| off W1 `if k >= 16 { return; }` | ✗ overflow `self.mask = self.mask & !(1u16 << k);` · ✗ precondition `k < 16` · ✘ `k < 16` |
| off W1 `proof { r4_leave_keeps_inv(*self, k); }` | ✗ postcondition `final(self).inv()` · ✘ `(mut_ref_future(old(self))).inv()` |
| off W1 `self.taken = Ghost(self.taken@.remove(k));` | ✗ postcondition `final(self).inv()` · ✗ postcondition `k < 16 ==> final(self).taken@ == old(self).taken@.remove(k)` · ✘ `(mut_ref_future(old(self))).taken == (mut_ref_current(old(self))).taken.remove(old(k))` |

Without its guard, W1 also fails the lemma's `requires k < 16`. In the exercise, the matching
checkpoint (no too-old return) shows only the shift error. `check_and_update` is W1's shape in
both accepting cases: the lemma (`lemma_advance` or `lemma_mark`) on `*self`, then every field it
describes, `acc` included. Leaving out the `acc` update in the forward case gives two
"postcondition not satisfied", on `final(self).inv()` and on
`r ==> final(self).acc@ == old(self).acc@.insert(seq)`, like the third W1 row.

## Traps

- **Exec code cannot read `acc`.** `if self.acc@.contains(seq)` stops Verus before verification:
  "cannot call function `vstd::set::Set::contains` with mode spec". The bit `(self.bm >> d) & 1`
  is the exec answer, and `inv` is what makes it the right one.
- **`self.top - seq` underflows when `seq > self.top`.** Computed before the `seq > self.top` test,
  it gives "possible arithmetic underflow/overflow". Branch first.
- **A shift by 64 or more is an exec error** (R5), unlike inside `by (bit_vector)`, where it is 0.
  Both the forward shift and the window bit test need a `d >= 64` case first.
- **The window is `top - seq < 64`, not `<= 64`.** Bit 63 is the oldest position; the boundary is
  part of the spec. A packet older than the window is rejected even if it was never seen (RFC 4303).
- **Call the lemma before the fields change.** Its `requires` mention `r.inv()` and `seq > r.top`
  of the old struct; called on `*self` after the assignments it gives "precondition not satisfied"
  on those two clauses (and the postcondition `final(self).inv()` then fails too).
- **`i <= top` keeps the lemma proofs on meaningful positions.** Without it, `inv` is still true:
  at a position above `top`, `(top - i) as u64` wraps to `2^64 + top - i`, which is above `top`,
  so the first conjunct keeps it out of `acc` and the bit must be 0. But then `inv` speaks about
  those positions too, and the solution's `assert forall`s (over `i <= seq` and `i <= r.top`)
  do not cover them: `lemma_advance` and `lemma_mark` fail with "postcondition not satisfied".
- **`| 1` is not `| (1 << 0)` to the ordinary solver** (R3). Assert the constant fact by
  bit_vector before using `lemma_set_bit` at position 0.
- **The bit-vector solver sees only its own `requires` line** (R1), not the lemma's `requires`.
- **A passing probe `assert` stays a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a bit lemma with a variable shift | `assert(<the ensures>) by (bit_vector) requires d < 64, i < 64;` | R1 |
| bit `i` of `x` | `(x >> i) & 1` (an `== 1` test in specs and exec) | R1 |
| a bit fact about a constant, at every position | `assert(forall\|i: u64\| i < 64 ==> (0u64 >> i) & 1 == 0) by (bit_vector);` | R2 |
| link `1 << 0` to the literal `1` | `assert(1u64 << 0u64 == 1) by (bit_vector);` | R3 |
| lift a per-bit lemma to every bit | `assert forall\|i: u64\| i < 64 && … implies (…) by { lemma(.., i); }` | R4 |
| an exec shift by a variable | test `d >= 64` first, then `x << d` | R5 |
| update the ghost set | `self.acc = Ghost(self.acc@.insert(seq));` | R6 |
| keep a struct invariant across `&mut self` | `proof { lemma(*self, …); }`, then assign every field | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
