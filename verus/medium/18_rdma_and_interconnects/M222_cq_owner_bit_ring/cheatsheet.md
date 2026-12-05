# M222 · Poll a CQ by its owner bit: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `Vec` and its view `v@`,
`&mut self` with `old`/`final`, `spec fn`, `proof fn`, `proof { }` blocks, `Vec::set`. **Seen
before, repeated here** so the sheet stands alone: `by (bit_vector)` for a mask (E134), and a
result specified with `is` and `<==>` (M217, there on an enum of its own). **New here:** a shift
and a mask bridged to `/` and `%`, a truncated hardware counter paired with a ghost `nat`
mirror, `Ghost` fields in an exec struct, `wrapping_add`, a `forall` in a struct invariant
that must be fired at a computed index, and an `Option` result with `r->0`.

**The model.** InfiniBand (IB) Architecture Vol 1, RC (reliable connected) transport only. When
the NIC (network interface card) finishes a work request (WR: one WRITE, READ or SEND the driver
posted), it reports this by writing a **CQE** (completion queue entry) into a **CQ** (completion
queue), a ring of slots in host memory. The driver learns about finished work only by *polling*
the CQ (the verb `ibv_poll_cq`). IBA specifies the verb; how the driver tells a new CQE from an
old one is the hardware's choice. This problem uses a convention like that of mlx5 NICs: the ring
has 8 slots, the NIC writes its entry number `l` (counting from 0, never reset) into slot `l % 8`
with an **owner bit** `(l / 8) % 2`, the parity of its pass round the ring, and every slot starts
with owner 1. The driver keeps a 32-bit **consumer index** `ci`. Slot `ci & 7` holds a new CQE
exactly when its owner bit equals `(ci >> 3) & 1`. Otherwise the slot still holds the entry from
the previous pass, 8 entries back, which the driver has already consumed (a *stale* CQE). `wr_id`
is the 64-bit tag the driver gave the WR when it posted it. A CQ overrun, where the NIC writes
over an entry the driver has not polled, is an error in IBA; the model rules it out with the
`requires` of `nic_write`. The NIC's own producer index is `pi`, which the driver cannot read.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M222` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply the clause | the lemma call (R3, W1), a ghost update (R5), or an assert that fires a `forall` (R6) |
| postcondition not satisfied under `final(self).wf()`, tree `… ✘` on one conjunct of `wf` | the struct invariant is broken at the return: the tree marks the conjunct | the step that keeps that conjunct |
| precondition not satisfied, at `self.slots[s]` or `self.slots.set(s, …)` | the index `s` is not known to be `< 8` | call the lemma first: it says `(c & 7) as int == g % 8` (W1) |
| possible arithmetic underflow/overflow at `self.ci + 1` | exec `+` on a `u32` may pass `2^32 - 1` | `self.ci.wrapping_add(1)` (R4): the hardware index wraps |
| bitvector assertion not satisfied | the bit fact is false at that width, or needs a `requires` the assert does not have | check the constant; bit_vector sees only its own `requires` |
| IntRange error: expected finite-width integer for bit-vector, got Int(Nat) | a `by (bit_vector)` assert mentions an `int`/`nat` variable, such as the ghost count `g` (a cast of a `u32`, `(c & 7) as int`, is fine) | state the fact about the `u32` only, then let ordinary arithmetic carry it to the `nat` (R3) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| note: recommendation not met (on `r->0`, on `hist@[…]`, or "value may be out of range of the target type" on `as u8`) | printed beside a real error; harmless by itself | fix the real error; the note goes with it |

In the trees Verus writes `v[k]` as `v.view().index(k)`, `old(self)`/`final(self)` as
`mut_ref_current(old(self))`/`mut_ref_future(old(self))`, a cast `e as u8` as `clip(u8, e)`, and a
by-value parameter `x` as `old(x)`. `self.hist@` appears as `….hist`.

---

## Part 1 · `lemma_ring_index`

Statement: for the 32-bit index `c` of an unbounded count `g` (`c == g % 2^32`), the slot mask
`c & 7` equals `g % 8` and the phase bit `(c >> 3) & 1` equals `(g / 8) % 2`. Both methods call it,
since they compute with masks while `wf` speaks of `%` and `/` on the ghost counts.

### Masks and shifts

**R1 · `assert(t & 15 == t % 16) by (bit_vector);`** changes the **context**. Exec `&`, `>>` and
`<<` have no arithmetic meaning for the verifier: `t & 15 == t % 16` is unknown until the
bit-vector solver proves it about the fixed-width `t`. Afterwards it is known. A mask `2^k - 1`
is `% 2^k`. Placeholders: `t: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(t & 15 == t % 16);` | ✗ unknown |
| off R1 `assert(t & 15 == t % 16) by (bit_vector);` | ✗ postcondition `(t & 15) as int == t % 16,` |

**R2 · `assert((t >> 4) & 1 == (t / 16) % 2) by (bit_vector);`** changes the **context** the same
way for a shift: `t >> k` is `t / 2^k`, so `(t >> 4) & 1` is bit 4 of `t`, the parity of
`t / 16`. Placeholders: `t: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert((t >> 4) & 1 == (t / 16) % 2);` | ✗ unknown |
| off R2 `assert((t >> 4) & 1 == (t / 16) % 2) by (bit_vector);` | ✗ postcondition `((t >> 4) & 1) as int == (t / 16) % 2,` |

### From the hardware counter to its ghost mirror

**R3 · bit facts about the `u32`, arithmetic about the `nat`** changes the **context** in two
steps. `by (bit_vector)` works on fixed-width integers only, and sees only its own `requires`:
writing `(c & 15) as int == g % 16` inside it is rejected before verification ("IntRange error:
expected finite-width integer for bit-vector, got Int(Nat)"). So prove the bit fact about `c`
(R1). The step from `c` to `g` is ordinary arithmetic, which the verifier does by itself: from
`c == g % 2^32`, and since 16 divides `2^32`, it knows `c % 16 == g % 16` and
`(c / 16) % 2 == (g / 16) % 2`. Placeholders: `c: u32`, `g: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(c % 16 == g % 16);` | ✓ known |
| probe `assert((c / 16) % 2 == (g / 16) % 2);` | ✓ known |
| off R3 `assert(c & 15 == c % 16) by (bit_vector);` | ✗ postcondition `(c & 15) as int == g % 16,` |

The exercise's lemma is R1 and R2 with the CQ's constants: the mask 7 and the shift 3.

## Part 2 · `nic_write`

Statement: the NIC writes entry `n` (`n = hist.len()`), tagged `wr_id`, into slot `n % 8` with
owner `(n / 8) % 2`, and records it in `hist`. `pi == n % 2^32` is the NIC's own producer index;
the `requires` `n < ci_g + 8` says the CQ is not full. `wf` must hold again, with `ci_g` unchanged.

### Ghost state in an exec struct

**R5 · `self.f = Ghost(e);`** changes the **context**: a `Ghost<T>` field is spec state inside an
exec struct, read as `self.f@`, and after the assignment `self.f@ == e` is known. It costs nothing
at run time and exec code can never read it. Whatever a method promises about a ghost field it
must assign. Placeholders: the guide's `struct Belt { t: u32, t_g: Ghost<nat> }`, where `t_g`
mirrors the wrapping counter `t`.

| Experiment | Verifier |
|---|---|
| off R5 `self.t_g = Ghost(self.t_g@ + 1);` | ✗ postcondition `final(self).t_g@ == old(self).t_g@ + 1,` · ✗ postcondition `final(self).t == final(self).t_g@ % 0x1_0000_0000,` · ✘ `(mut_ref_future(old(self))).t == (mut_ref_future(old(self))).t_g % 4294967296` |

### Indexing with a mask

**W1 · R1 + R3:** read a `Vec` of 16 plates at index `t & 15`, where `t == g % 2^32`. The bridge
lemma says the index is `g % 16`: without the call the index is not even known to be below 16, and
the result is not known to be plate `g % 16`.

| Experiment | Verifier |
|---|---|
| off W1 `proof { r3_bridge(t, g); }` | ✗ postcondition `p == plates[(g % 16) as int],` · ✗ precondition `plates[(t & 15) as usize]` |

In `nic_write` the same call, `lemma_ring_index(pi, n)`, makes `(pi & 7) as usize` a valid slot
index and fixes the owner value. After the `set` and the `hist` push (R5) nothing more is needed:
`wf`'s window moves from `[n - 8, n)` to `[n - 7, n + 1)`, entry `n` replaces entry `n - 8` in
slot `n % 8`, and the verifier checks by itself that every other slot keeps its entry (division
by the literal 8 is linear arithmetic for it). Measured on the solution: without the lemma call,
"precondition not satisfied" on `self.slots.set(…)` and "postcondition not satisfied" on
`final(self).wf()`, with a harmless "recommendation not met" on the `as u8` cast; without the
`hist` push, "postcondition not satisfied" on `final(self).wf()` and on the `hist` clause.

The spec does not force the mask form in `nic_write`: `(pi % 8) as usize` and
`((pi / 8) % 2) as u8` also verify there with no lemma call, since `pi == n % 2^32` is given
directly. The masks are what the hardware computes, so the skeleton uses them. In `poll` the
lemma is needed either way: with `%` and `/` and no call, "postcondition not satisfied" on the
`<==>` clause and on the `r is Some ==>` clause.

## Part 3 · `poll`

Statement: return `Some(hist[ci_g])`, and advance `ci` and `ci_g` by one, exactly when
`ci_g < n` (an unpolled entry exists). Otherwise return `None` with `ci_g` unchanged. `wf` and
`hist` are kept. The `<==>` rules out both "always `None`" and returning the stale CQE that
the slot still holds from the previous pass.

### An `Option` result

**R7 · `ensures r is Some <==> P` with `r is Some ==> r->0 == e`** changes the **goal list**:
each return proves both directions for the value it returns. `return None` needs `!P`, and
`Some(x)` needs `P` and `x == e`. `r->0` is the payload of `Some`; for `None` it is an unknown
value, which is why the payload clause sits under `r is Some ==>`. Placeholders: `v: &Vec<u16>`,
`i: usize`.

| Experiment | Verifier |
|---|---|
| off R7 `if i >= v.len() { return None; }` | ✗ postcondition `r is Some <==> i < v.len(),` · ✗ precondition `Some(v[i])` · ✘ `old(i) < spec_vec_len(old(v))` |
| probe `return None;` | ✗ postcondition `r is Some <==> i < v.len(),` · ✘ `r is Some` |

The probe is "always `None`": it fails the direction `P ==> r is Some`.

### The stale case

**R6 · firing a `forall` at a computed index** changes the **context**. A `forall` fact (from a
`requires`, or from an unfolded `wf()`) is used only at terms that match its trigger. With the
trigger `w[l % 16]`, a goal about `w[hi % 16]` matches only with `l = hi`, which lies outside the
range, so nothing is learned. An `assert` that mentions `w[(hi - 16) % 16]` fires the `forall` at
`l = hi - 16`; the verifier then sees `(hi - 16) % 16 == hi % 16` by itself. When an exec read
such as `v[s]` already mentions the right term (here: an `s` known equal to `l % 16` for an `l` in
range), the `forall` fires with no help. Placeholders: `w h: Seq<u16>`, `hi: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(w[(hi - 1) % 16] == h[hi - 1]);` | ✓ known |
| off R6 `assert(w[(hi - 16) % 16] == h[hi - 16]);` | ✗ postcondition `w[hi % 16] == h[hi - 16],` |

In `poll`, the owner test splits the work in two. On a mismatch, the read `self.slots[s]` fires
`wf`'s window `forall` at `l = ci_g` by itself, so the verifier knows `ci_g == n`. On a match it
must rule out `ci_g == n`, where the slot holds an older entry, or the initial owner if `n < 8`.
Working out which entry and mentioning it is the exercise's one creative step. Measured on the
solution: without that assert, "postcondition not satisfied" on `final(self).wf()` and on
`r is Some <==> old(self).ci_g@ < old(self).hist@.len()`, plus harmless "recommendation not met"
notes. Name the counterexample yourself rather than trusting the tree's marks: `n >= 8`,
`ci_g == n`, and the slot still holding the entry from the previous pass.

### Advancing a 32-bit index

**R4 · `x.wrapping_add(1)`** changes the **goal list**: there is no overflow goal, and the result
is `(x + 1) % 2^32`. A wrapped counter keeps its mirror: from `c == g % 2^32` the verifier
knows `c.wrapping_add(1) == (g + 1) % 2^32` by itself. Plain `c + 1` adds an overflow goal that
fails at `c == 2^32 - 1`. Placeholders: `c: u32`, `Ghost(g): Ghost<nat>`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = c + 1;` | ✗ overflow `let bad: u32 = c + 1;` · ✘ `c + 1 < 4294967296` |
| off R4 `d = d.wrapping_add(1);` | ✗ postcondition `d == (g + 1) % 0x1_0000_0000,` |

**W2 · R4 + R5 + R7:** hand out the belt's current turn number when `ready`, then advance `t`
with `wrapping_add` and its ghost mirror with a `Ghost` assignment; otherwise return `None` and
change nothing. This is `poll`'s control flow, with a given `ready` in place of the owner test.

| Experiment | Verifier |
|---|---|
| off W2 `if !ready { return None; }` | ✗ postcondition `r is Some <==> ready,` · ✘ `old(ready)` |
| off W2 `self.t_g = Ghost(self.t_g@ + 1);` | ✗ postcondition `final(self).t == final(self).t_g@ % 0x1_0000_0000,` · ✗ postcondition `r is Some ==> r->0 == old(self).t && final(self).t_g@ == old(self).t_g@ + 1,` · ✘ `(mut_ref_future(old(self))).t == (mut_ref_future(old(self))).t_g % 4294967296` |

## Traps

- **`&` and `>>` mean nothing to the verifier outside `by (bit_vector)`** (R1, R2). Without the
  lemma, `(ci & 7) as usize` is not even known to be below 8.
- **bit_vector sees only `u32`s and its own `requires`.** A `nat` inside it is rejected before
  verification ("IntRange error"). Prove the fact about the `u32`; the `%`-of-`%` step to the ghost
  count is automatic (R3).
- **Do not decide by comparing indices.** The driver cannot read the NIC's producer index `pi`;
  the owner bit is the only sign of a new CQE, and the spec makes `poll` read it.
- **The hardware index wraps.** `self.ci + 1` overflows at `2^32 - 1`; `wrapping_add(1)` keeps
  `ci == ci_g % 2^32` with `ci_g + 1` (R4).
- **Ghost fields change only by assignment** (R5). Forget `self.hist = Ghost(…)` or
  `self.ci_g = Ghost(…)`, and `wf` and the `hist`/`ci_g` clauses fail.
- **The stale case needs a nudge** (R6). On an owner match the slot might, as far as the verifier
  knows, still hold the entry from the previous pass; `wf` says what that entry's owner is only
  at its own index term. Slots never written (`n < 8`) are covered by `wf`'s second `forall`, which
  fires at `self.slots[s]` by itself.
- **Check before you move.** Return `None` before changing `ci` or `ci_g`: the `None` clause says
  `ci_g` is unchanged.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `t & (2^k - 1)` as `t % 2^k` | `assert(t & 15 == t % 16) by (bit_vector);` | R1 |
| bit `k` of `t` as a parity | `assert((t >> 4) & 1 == (t / 16) % 2) by (bit_vector);` | R2 |
| a bit fact about the ghost count `g` | prove it about `c: u32`; `c == g % 2^32` carries it to `g` by itself | R3 |
| a 32-bit index that wraps | `self.ci = self.ci.wrapping_add(1);` (gives `(ci + 1) % 2^32`) | R4 |
| update a ghost field | `self.ci_g = Ghost(self.ci_g@ + 1);`, `self.hist = Ghost(self.hist@.push(x));` | R5 |
| use a `forall` at an index no term mentions | `assert(w[(hi - 16) % 16] == h[hi - 16]);` | R6 |
| an `Option` that is `Some` exactly when `P` | `ensures r is Some <==> P, r is Some ==> r->0 == e`; `if !P { return None; }` | R7 |
| index a ring by a mask | `proof { lemma(t, g); }` then `v[(t & 15) as usize]` | W1 |
| the CQ's slot and phase | `(ci & 7) as usize`, `((ci >> 3) & 1) as u8`, after `lemma_ring_index(ci, ci_g@)` | Part 1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
