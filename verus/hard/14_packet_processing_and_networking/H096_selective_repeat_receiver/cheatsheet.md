# H096 · Selective-repeat receiver with wraparound: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`, `proof fn` and `spec fn` with `requires`/`ensures`, loops with
invariants and `decreases`, `Vec` and its view `v@`, `Seq` (`s.take(n)`, `s.update(i, x)`,
`s.push(x)`), `Set`, `Option` with `is Some` and `->0`, `%` by a literal, `&mut` parameters with
`old(r)` and `final(r)`. From this topic: wrapping 32-bit sequence numbers that compare only within
half the space (E121's `seq_lt` idea). **New here:** a ghost absolute counter beside the wrapping
`u32` the code sees, `Ghost` struct fields, unwrapping a sequence number with the half-space bound,
an `exists` in the `requires` as the channel model and `choose` to name its witness, lemmas about
two snapshots of a struct, keeping a proof far from the resource limit, making a
`forall` fire at a chosen index (including a shifted one), `loop` with `break` and a loop
`ensures`, and a `decreases` on a ghost measure that needs its own invariant.

**Terms.** *ARQ* (Automatic Repeat reQuest) is the family of schemes where lost segments are sent
again. *Selective repeat* is the ARQ scheme where the receiver keeps segments that arrive out of
order in a buffer, the sender resends only the lost ones, and the receiver hands bytes to the
application only in order. The *window* is the next W = 8 byte numbers `nxt .. nxt + 7`; byte `p`
waits in *slot* `p % 8`. TCP numbers bytes with 32-bit *sequence numbers* that wrap, so all
arithmetic on them is mod `2^32` (RFC 9293 §3.4): byte number `a` travels as `a % 2^32`. Two
numbers are compared only when they are less than `2^31` apart, the *half-space* rule of RFC 1982
serial-number arithmetic (E121); the
receiver may rely on it because old segments die in the network before numbers come round again
(the maximum segment lifetime). `rcv_nxt` is the sequence number of the next byte expected, and
`win_off(seq, rcv_nxt) = (seq - rcv_nxt) mod 2^32` is how far into the window a segment lands. The
code never sees an absolute byte number: `nxt`, `sent` and the index `a` are ghost.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H096` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply that clause | the lemma call, `assert` or invariant that supplies the missing fact |
| assertion failed, pointing at an `assert forall … by` | the `by` block did not prove the body for an arbitrary index | an assert inside the block that makes the old `forall` fire (R7) |
| precondition not satisfied, at a lemma call, pointing at one of its `requires` | that `requires` is not known at the call, with the arguments put in | the missing code effect (here: the ghost field was not updated) |
| invariant not satisfied at end of loop body | invariant + loop condition at the start of a pass, then the body, do not give the invariant again | a lemma call in the body (R4), or a stronger invariant |
| decreases not satisfied at end of loop | a pass that reaches the end of the body does not leave the measure smaller and still `>= 0` | an invariant that bounds the measure (W2) |
| note: while loop: not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus stopped listing that loop's failures; more may follow once these are fixed (it says "while loop" for a `loop` too) | fix the listed ones and rerun |
| function body check: Resource limit (rlimit) exceeded | the solver gave up on that function: too many facts to combine | move a step into a lemma whose context is small (Part 1) |
| the same, on a function you did not change, while another function fails | a failing function can make the checks of the functions after it costlier | fix the failing function first (Traps) |
| note: recommendation not met | information printed beside a real error in the same function (an index `s[i]` in spec code not known to be in range) | nothing: fix the real error |
| possible arithmetic underflow/overflow | an exec `+` may leave its type: `lo + 1` on a `u16` does at `0xFFFF` | `wrapping_add` when wrapping is meant (R1) |

In the trees Verus writes `final(r)` as `mut_ref_future(old(r))` and `old(r)` as
`mut_ref_current(old(r))`; a by-value parameter `r1` prints as `old(r1)`. `s.take(n)` prints as
`s.subrange(0, n)`, `x->0` as `x.0`, `s.contains(x)` on a `Set` as `s.to_iset().contains(x)`, and
`clip(nat, e)` is `e as nat`. `tmp%` is an argument computed earlier (`tmp%.nxt` is the `nxt` of the
struct passed to a lemma). Hex literals print in decimal (`0x1_0000_0000` is `4294967296`).

---

## Part 1 · `on_segment`

Statement: given a receiver `r` with `rx_inv` and a segment `(seq, byte)` from the sender, store
the byte in slot `seq % 8` when `win_off(seq, rcv_nxt) < 8`, then deliver the run of full slots.
The ensures say: `rx_inv` again, `sent` unchanged, `nxt` never goes back, nothing is lost, and slot
`nxt % 8` is empty at the end. on_segment needs only `deliver`'s contract, so it comes first. The
store step's proof goes into two lemmas you write, above the milestones: `lemma_unwrap` (the
arithmetic that pins the segment's absolute number down) and `lemma_store` (the receiver before
and after the store).

### A ghost counter beside a wrapping one

**R1 · a `Ghost<nat>` struct field** changes the **context** only when the code assigns it:
`g.total = Ghost(g.total@ + 1);` says the ghost count moved. The `u16` field moves with
`wrapping_add`, which has no overflow goal; its value is `(lo + 1) % 2^16`, so `lo == total % 2^16`
stays true by itself. Placeholders: a turnstile `Gate` with a wrapping `lo: u16` and a ghost
`total`.

| Experiment | Verifier |
|---|---|
| probe `g.lo = g.lo + 1;` | ✗ postcondition `gate_ok(*final(g))` · ✗ overflow `g.lo = g.lo + 1;` |
| off R1 `g.total = Ghost(g.total@ + 1);` | ✗ postcondition `final(g).total@ == old(g).total@ + 1` · ✗ postcondition `gate_ok(*final(g))` · ✘ `gate_ok((mut_ref_future(old(g))))` |

In the exercise, `rcv_nxt` is `lo` and `nxt` is `total`, mod `2^32`. Forgetting
`r.nxt = Ghost(r.nxt@ + 1);` in `deliver` shows up at the lemma call instead: "precondition not
satisfied" on its `r1.nxt@ == r0.nxt@ + 1`.

### Unwrapping with the half-space bound

**R2 · the half-range bound** changes the **context** so a wrapped reading has one meaning. If
`a % 2^16 == v` and `a` lies within `2^15` of `total`, then `d = (v - lo) mod 2^16 < 4` pins `a`
down: `a == total + d`. With literal moduli the verifier does this arithmetic by itself, but only
with the bound; without it `a` could be `total + d - 2^16` as well. Placeholders: a reading `v: u16`
of the count `a`.

| Experiment | Verifier |
|---|---|
| off R2 `g.total@ - 0x8000 <= a < g.total@ + 0x8000,` | ✗ postcondition `a == g.total@ + (v - g.lo) % 0x1_0000` |
| probe `assert(a >= g.total@);` | ✓ known |

In the exercise the bound is inside `from_sender`: `nxt - 2^31 <= a < nxt + 2^31`. The exec
window test needs no proof: vstd specifies `seq.wrapping_sub(rcv_nxt)` as the difference mod
`2^32`, so after `let off = seq.wrapping_sub(r.rcv_nxt);` the verifier knows
`off == win_off(seq, r.rcv_nxt)`, and `off < 8` is `win_off(...) < 8` at the `lemma_store` call
(measured: a probe `assert(off as int == win_off(seq, r.rcv_nxt));` in the solution verifies). It is what
makes an old duplicate (`a < nxt`) land at `win_off >= 2^31`, far outside the window, instead of
in it. `lemma_unwrap` is this entry with `2^32`, `2^31` and 8: its `requires` hold the bound and
no quantifier, so its empty body verifies at once.

**R3 · an `exists` in the `requires`** changes the **context**: some such `a` exists, and the
verifier uses it without being told which one. `choose` names it, but is not needed when the goal
follows by arithmetic. Placeholders: a reading `v` of some count in `total .. total + 3`.

| Experiment | Verifier |
|---|---|
| off R3 `exists\|a: int\| g.total@ <= a < g.total@ + 4 && #[trigger] (a % 0x1_0000) == v,` | ✗ postcondition `(v - g.lo) % 0x1_0000 < 4` |
| probe `let a = choose\|a: int\| g.total@ <= a < g.total@ + 4 && #[trigger] (a % 0x1_0000) == v;` | ✓ known |

In the exercise `lemma_store` could even have an empty body: from `from_sender(r0, seq, byte)`
and `win_off(seq, r0.rcv_nxt) < 8` the verifier finds the hidden index by itself. But it does so
among `rx_inv`'s quantifiers, which is costly: measured on that lemma alone, 3 to 10 units of
solver work (tools/check-file allows 10). `let a = choose|a: int| …;`, with `from_sender`'s body
as the condition, names the index, and `lemma_unwrap(r0.nxt@, a, seq, r0.rcv_nxt)` hands over
`a == nxt + win_off(...)` and `seq % 8 == a % 8`: then the lemma takes under 0.1.

### A lemma about two snapshots

**R4 · `let ghost c0 = *c;` and a lemma about two struct values** change the **context**. The
snapshot names the whole struct before the code changes it; after the change, a `proof` block
calls a lemma on `c0` and `*c`, and its `ensures` becomes known. The lemma's `requires` relate the
two values (one entry pushed, `n` one higher), and the code's own effects prove them.
Placeholders: a `Copier` whose `out` holds the first `n` entries of a ghost list `src`.

| Experiment | Verifier |
|---|---|
| off R4 `proof { r5_take_push(c0, *c); }` | ✗ postcondition `copier_ok(*final(c))` · ✘ `(mut_ref_future(old(c))).out.view() == (mut_ref_future(old(c))).src.subrange(0, (mut_ref_future(old(c))).n)` |

In the exercise this is the shape of both `lemma_store` (snapshot at the start of on_segment,
call after the `set`) and `lemma_deliver_one` (snapshot at the start of a pass of `deliver`, call
at its end). A lemma also has a small context: it sees its own `requires`, not everything the
calling function knows. That matters here. With no store proof at all, on_segment can still
verify, but its cost is high and unstable: measured on on_segment alone, from 3 to more than 30
units depending on unrelated parts of the file; with the `lemma_store` call, 0.2 to 0.5. On copies
of the solution with the call removed, on_segment ran out of resources in 4 of the 8 SKELETON
checkpoints, though on_segment itself was unchanged.

## Part 2 · `lemma_deliver_one` (milestone)

Statement: `r1` is `r0` after one delivery: slot `nxt % 8` cleared, its byte pushed on `out`, `nxt`
and `rcv_nxt` one higher (the latter mod `2^32`). Then `rx_inv(r1)` holds, the 7 other slots are
unchanged, and the cleared slot is empty.

### Prefixes

**R5 · `assert(t.push(x) =~= s.take(n + 1));`** changes the **context**: a prefix with the next
entry pushed is the longer prefix. The two spellings are different terms until `=~=` compares them
element by element. Placeholders: the `Copier` of R4.

| Experiment | Verifier |
|---|---|
| off R5 `assert(c1.out@ =~= c1.src@.take(c1.n@ as int));` | ✗ postcondition `copier_ok(c1)` · ✘ `old(c1).out.view() == old(c1).src.subrange(0, old(c1).n)` |

In the exercise the pushed byte is the head slot's, so the `=~=` also needs `sent[nxt]` to be
that byte: R6.

### Making a forall fire where you need it

**R6 · asserting the trigger term at a chosen index** changes the **context**. A `forall` that is
known is used only at terms of the shape of its trigger, here `f.cells@[(f.base@ + j) % 4]`. The
`requires` speaks of `f.cells@[f.base@ % 4]`, which is a different term, so the forall never fires.
Asserting the cell at `j = 0`, written in the trigger's shape, does it. Placeholders: a ring of 4
flags `Flags`; job `k`'s flag is in cell `k % 4`, and a set flag in the window `base .. base + 3`
means the job is in the ghost set `ready`.

| Experiment | Verifier |
|---|---|
| probe `assert(f.cells@[f.base@ as int % 4]);` | ✓ known |
| off R6 `assert(f.cells@[(f.base@ + 0int) % 4]);` | ✗ postcondition `f.ready@.contains(f.base@ as int)` |

The probe is known (it is the `requires`), and still does not help: it is not the trigger's term.
In the exercise, without `assert(r0.buf@[(n + 0int) % 8] is Some);` (after `let n = r0.nxt@;`)
there are two errors where this row shows one: "assertion failed" on the `=~=` assert, and "postcondition not satisfied" on
`rx_inv(r1)`, with the note "function body check: not all errors may have been reported".

**R7 · `assert forall|j| P(j) implies Q(j) by { … }` over a shifted window** changes the **goal**
into one goal for an arbitrary `j`, with `P(j)` known. After `base` moves up by one, `f1`'s position
`j` is `f0`'s position `j + 1`: inside the block, assert `f0`'s cell at `j + 1` in the trigger's
shape (R6), and `f0`'s forall gives `Q(j)`. Placeholders: `Flags` before (`f0`) and after (`f1`)
the head job is taken.

| Experiment | Verifier |
|---|---|
| probe `assert(f0.cells@[(f0.base@ + (j + 1)) % 4] == f1.cells@[(f1.base@ + j) % 4]);` | ✓ known |
| off R7 `assert(f0.cells@[(f0.base@ + (j + 1)) % 4]);` | ✗ assertion `assert forall\|j: int\| 0 <= j < 4 && #[trigger] f1.cells@[(f1.base@ + j) % 4] implies f1.ready@.contains(f1.base@ + j) by {` |

The probe holds and itself mentions the term at `j + 1`, so with the probe in, the step is no
longer needed: one experiment at a time. For `j = 3`, the position `base + 4` sits in the cleared
cell, so `P(3)` is false; the verifier sees that by itself. The two frame ensures of
`lemma_deliver_one` (the other slots, the cleared slot) also need no step: a cell `p % 8` with
`nxt < p < nxt + 8` is not `nxt % 8`, which linear arithmetic with a literal modulus knows.

## Part 3 · `deliver` (milestone)

Statement: deliver the run of full slots from `nxt` on. Ensures: `rx_inv`, `sent` unchanged, `nxt`
never goes back, the positions from the new `nxt` to the entry window's end hold what they held at
entry, and slot `nxt % 8` is empty.

### A loop that stops at an empty slot

**R8 · `loop { … break; … }` with `invariant J` and `ensures E`** changes the **goal list**: `J`
and `E` must hold at every `break`, `J` after every pass that goes round again, and after the loop
both are known. `E` is the place for what holds only at the break. Placeholders: scanning a
`Vec<Option<u32>>` for its first `None`.

| Experiment | Verifier |
|---|---|
| off R8 `k < v.len() ==> v@[k as int] is None,` | ✗ postcondition `k < v.len() ==> v@[k as int] is None` · ✘ `old(v).view().index(k) is None` |

In the exercise `E` is `r.buf@[r.nxt@ as int % 8] is None`, and the `None => break` arm is where it
holds. A `while r.buf[(r.rcv_nxt % 8) as usize].is_some()` loop, with `unwrap()` in the body,
works as well: at the exit its negated condition is the same fact, so it needs no `ensures`
(measured: it verifies with the same four invariants and `decreases`).

### Worked combinations

**W1 · R1 + R4 + R7:** take the head job of the ring. The code finds the head cell as `lo % 4`:
4 divides `2^16`, so `lo % 4 == base % 4`. Snapshot, clear the cell, advance `lo` (wrapping) and
`base`, then call the shift lemma on the snapshot and `*f`. This is one pass of `deliver`'s loop
body; there, the lemma is `lemma_deliver_one` and the head byte is also pushed on `out`.

| Experiment | Verifier |
|---|---|
| probe `assert(f.lo % 6 == f.base@ % 6);` | ✗ unknown |
| off W1 `proof { r7_shift(f0, *f); }` | ✗ postcondition `flags_ok(*final(f))` · ✘ `flags_ok((mut_ref_future(old(f))))` · ✘ `(mut_ref_future(old(f))).ready.to_iset().contains((mut_ref_future(old(f))).base + j)` |

The probe fails because 6 does not divide `2^16`: a ring whose size does not divide the counter's
range cannot be indexed by the wrapped counter. With 8 and `2^32` the fact is known by itself: in
`deliver`, after `let s = (r.rcv_nxt % 8) as usize;`, a probe `assert(s as int == r.nxt@ % 8);`
verifies (and the same probe with 6 fails), so `r.buf[s]` is the head slot that
`lemma_deliver_one`'s `requires` and the loop's `ensures` speak of. In the exercise, without the
`lemma_deliver_one` call the error is "invariant not satisfied at end of loop body" on
`rx_inv(*r)`, since there the pass is a loop body, not a function.

**W2 · R8 + W1:** take jobs while the head flag is set. Invariants: `base` moved up by at most 4
since entry; the positions from `base` to the entry window's end (`old(f).base@ + 3`) hold what
they held at entry; the positions past the entry window that the window now covers are clear,
because this call cleared them. The last one is why the loop stops: at `base == old base + 4` the
head cell is one of them, so the `decreases` measure `old base + 4 - base` never goes below 0. The
loop's `ensures` is the break's fact.

| Experiment | Verifier |
|---|---|
| off W2 `forall\|p: int\| f.base@ <= p < old(f).base@ + 4 ==> #[trigger] f.cells@[p % 4] == old(f).cells@[p % 4],` | ✗ postcondition `forall\|p: int\| final(f).base@ <= p < old(f).base@ + 4 ==> #[trigger] final(f).cells@[p % 4] == old(f).cells@[p % 4],` · ✘ `(mut_ref_future(old(f))).cells.view().index(p % 4) == (mut_ref_current(old(f))).cells.view().index(p % 4)` |
| off W2 `forall\|p: int\| old(f).base@ + 4 <= p < f.base@ + 4 ==> #[trigger] f.cells@[p % 4] == false,` | ✗ invariant maintained `old(f).base@ <= f.base@ <= old(f).base@ + 4,` · ✗ termination `loop` |
| off W2 `f.cells@[f.base@ as int % 4] == false,` | ✗ postcondition `final(f).cells@[final(f).base@ as int % 4] == false,` · ✘ `(mut_ref_future(old(f))).cells.view().index((mut_ref_future(old(f))).base % 4) == false` |

The second row also prints the note "while loop: not all errors may have been reported; rerun
with a higher value for --multiple-errors". `deliver` is W2 with 8 slots, `Option<u8>` for the
flags, `rx_inv` for `flags_ok`, and the pass inlined. Its invariants need no "sent unchanged": the
loop never assigns that field, and Verus keeps facts about fields a loop does not assign.

## Traps

- **The absolute numbers are ghost.** The code sees `rcv_nxt` and `seq`, never `nxt` or `a`.
  Everything about `nxt` happens in spec code: `r.nxt = Ghost(r.nxt@ + 1);` (R1).
- **`seq < rcv_nxt` is the wrong test across wraparound.** `seq.wrapping_sub(rcv_nxt) < 8` is the
  window test; `win_off` is the same value in spec code. An old duplicate gives a huge offset.
- **The boundary is part of the spec:** `win_off(...) < 8`, not `<= 8`; the half-space bound is
  `nxt - 2^31 <= a < nxt + 2^31`.
- **Slot `seq % 8` is right because 8 divides `2^32`.** A window of 6 or 10 slots could not be
  indexed by the wrapped number (W1's probe). `seq & 7` would also work, but `&` has no arithmetic
  meaning without an `assert(x & 7 == x % 8) by (bit_vector);`, and that assert must name a local
  variable: `r.rcv_nxt & 7` inside `by (bit_vector)` stops Verus with "unsupported for bit-vector:
  expression conversion" (copy the field into a local first).
- **`nat % 8` is a `nat`, and a `Seq` index wants an `int`:** write `r.nxt@ as int % 8`
  (otherwise E0308, mismatched types). `(r.nxt@ + j) % 8` with `j: int` is already an `int`.
- **A `forall` fires only on its trigger's term** (R6, R7). `r0.buf@[r0.nxt@ as int % 8]` is not
  `r0.buf@[(r0.nxt@ + 0int) % 8]` to the solver.
- **A proof near the resource limit is fragile.** With no store proof, on_segment's check costs
  from 3 to more than 30 units depending on unrelated parts of the file, so whether it passes at
  the limit of 10 can flip with an edit elsewhere. `lemma_store` with `choose` and `lemma_unwrap`
  keeps every function far below the limit (R3, R4).
- **Where a lemma goes can matter.** With `lemma_unwrap` and `lemma_store` below the milestones,
  removing the j = 0 assert from `lemma_deliver_one` also made `lemma_store` (under 0.1 units
  alone) run out of resources: a failing function can make the checks of the functions after it
  costlier. Above the milestones, every SKELETON checkpoint shows only its own errors. If a
  function you did not touch runs out of resources, fix the failing one first.
- **Facts from before a loop are lost inside it unless restated** (loop isolation): the entry
  window is `old(r)`, which invariants may mention.
- **A passing probe `assert` stays a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| move the ghost counter with the wrapping one | `r.rcv_nxt = r.rcv_nxt.wrapping_add(1); r.nxt = Ghost(r.nxt@ + 1);` | R1 |
| window test on wrapped numbers | `let off = seq.wrapping_sub(r.rcv_nxt); if off < 8 { … }` | R2 |
| unwrap a sequence number | `lemma_unwrap(nxt, a, seq, rn)` with an empty body: the half-space bound in its `requires` | R2 |
| use an `exists` from the `requires` | `let a = choose\|a: int\| …;` with the exists' body, to name it (nothing, if cost is no concern) | R3 |
| a lemma about the struct before and after | `let ghost r0 = *r;` … change … `proof { lemma(r0, *r); }` | R4 |
| a pushed prefix is the longer prefix | `assert(r1.out@ =~= r1.sent@.take(r1.nxt@ as int));` | R5 |
| make a forall fire at the head | `let n = r0.nxt@; assert(r0.buf@[(n + 0int) % 8] is Some);` | R6 |
| a forall over a window shifted by one | `assert forall\|j: int\| … implies … by { assert(r0.buf@[(n + (j + 1)) % 8] is Some); }` (same `n`) | R7 |
| what holds at the break | `loop invariant … ensures r.buf@[r.nxt@ as int % 8] is None, decreases …` | R8 |
| one pass: snapshot, change, lemma | W1's body | W1 |
| the loop stops within 8 passes | `invariant old(r).nxt@ <= r.nxt@ <= old(r).nxt@ + 8,` and the cleared positions are `None`; `decreases old(r).nxt@ + 8 - r.nxt@` | W2 |
| the ring slot of a wrapped number | `(r.rcv_nxt % 8) as usize` (8 divides `2^32`) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
