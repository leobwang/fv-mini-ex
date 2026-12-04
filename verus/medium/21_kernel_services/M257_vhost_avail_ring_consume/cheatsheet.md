# M257 · Consuming an adversarial avail ring: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation (M037 R3), `u16`, `Vec`, its view `v@` and `push`, "every entry pushed so far is right"
invariants (M037 R7, M250 R5), `spec fn`, `Result` and `match`, the topic's `Errno` (E144).
**New here:** `wrapping_sub`/`wrapping_add` on a free-running `u16` index, a `Ghost<nat>`
parameter for the count that never wraps, `%` slot arithmetic over that count, an invariant
that links the running `u16` to the ghost count, an `exists` witness asserted before an early
return, and an `ensures` that matches a `Result` with a pair payload.

**The model** (frozen in the spec; a named subset of the virtio 1.x split virtqueue):

| Name | Meaning |
|---|---|
| `QSZ` | 8: the queue size. The avail ring has `QSZ` entries, and a valid head (descriptor index) is `< QSZ` |
| `ring` | the avail ring, written by the guest: `ring.len() == QSZ`, every entry arbitrary |
| `avail_idx` | the guest's free-running `u16` index: how many entries it has made available in all, mod 2^16. Arbitrary |
| `l` (ghost) | how many entries the device has consumed in all. A `nat`, so it never wraps; exec code cannot read it |
| `last_avail` | the device's `u16` copy of that count: `last_avail == l % 65536` (a `requires`) |
| `pending(avail_idx, last_avail)` | `(avail_idx - last_avail) % 65536` over `int`: how many new entries the guest claims, correct across a wrap |
| `ring_slot(l, k)` | `(l + k) % QSZ`: where the k-th new entry sits. Since 8 divides 65536, it equals `(last_avail + k) % QSZ` |
| `Ok((heads, new_last))` | the batch is valid: `heads` are the `pending` new heads in order, `new_last == (l + pending) % 65536` |
| `Err(Errno::EINVAL)` | exactly when `pending > QSZ` or some new entry is `>= QSZ` (Linux: "Invalid available index change", "Guest says index … is available") |

Linux takes one head per call; this model checks the whole batch and takes all of it or none.
A batch with `pending == 0` is valid and returns no heads.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M257` checks that.
To try a step of the exercise, edit a copy of `problem.rs` and run `./check -v --scratch <copy>`
(`tools/check-file <copy>` runs the same check without `-v` and shows only the tail of the output,
which can cut off the first error).

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (tree `0 <= avail_idx - last_avail ✘` or `idx + 1 < 65536 ✘`) | an exec `-` on `u16` may go below 0, or an exec `+` may pass 65535 | `wrapping_sub` / `wrapping_add` when wrapping is the meaning (R1, R2) |
| postcondition not satisfied (`failed this postcondition` under the `ensures` match, `at this exit` at one `return`) | at that return the context does not imply the arm of the value returned | the invariant or `assert` that carries the fact there (R4, R5) |
| a tree line `(exists \|k\| let tmp%% = 0 in … ) ✘` | the `exists` part of the `Err` arm was not proved: no witness `k` was tried | `assert` the body at the witness before the return (R5) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant for `i + 1` | a missing companion invariant (`heads.len() == i`, or the index link of R4) |
| precondition not satisfied, pointing into `std_specs/vec.rs` | a `v[i]` read whose index is not known to be `< v.len()` | restate `ring.len() == QSZ` in the invariant |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| cannot access spec-mode place in executable context | exec code read the ghost `l` (`let z = l;`) | use `l` only in `requires`, `ensures`, invariants and `assert` |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`/`exists`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, a named
constant as `QSZ()`, and every parameter as `old(…)`.

---

## Part 1 · `consume`

Statement: count the new entries with `wrapping_sub` and reject more than `QSZ`. Then read the
new entries one by one from the ring slot of each, reject the batch at the first one that is not a
valid head, and otherwise return all of them with the `u16` index after them.

### Counting across a wrap

**R1 · `x.wrapping_sub(y)`** changes the **context**: it has no overflow goal, and its result is
known to be `(x - y) mod 2^8` (for `u8`; `mod 2^16` for `u16`), which is the spec function's
`(x - y) % 256` with no extra step. A plain `x - y` adds an overflow goal that fails whenever
`y > x`, which happens every time the guest's index wraps past 0. A guarded form
`if x >= y { x - y } else { 0 }` verifies its arithmetic but is the wrong number after a wrap.
Placeholders: the deli counter's `taken served: u8`, `waiting(taken, served)`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u8 = taken - served;` | ✗ overflow `let bad: u8 = taken - served;` · ✘ `0 <= taken - served` |
| probe `return if taken >= served { taken - served } else { 0 };` | ✗ postcondition `w == waiting(taken, served)` |

### The count that never wraps

**R2 · `Ghost(t): Ghost<nat>` with `requires served == t % 256`** changes the **context**: `t` is a
spec value (it exists only for the proof) known in `requires`, `ensures`, invariants and asserts,
and the `requires` ties the wrapping `u8` to it. Exec code cannot read `t`. `wrapping_add` keeps
the link: `served.wrapping_add(1)` is `(t + 1) % 256`. A plain `served + 1` is an overflow error at
255. Placeholders: `served: u8`, the ghost count `t` of customers called since opening.

| Experiment | Verifier |
|---|---|
| off R2 `served == t % 256,` | ✗ postcondition `s == (t + 1) % 256` |
| probe `return served + 1;` | ✗ overflow `return served + 1;` · ✘ `served + 1 < 256` |

### Slots

**R3 · `%` by a literal** changes the **context**: `x % 4` is known to be in `[0, 4)`, and the
verifier reduces `(t % 256) % 4` to `t % 4` by itself, because 4 divides 256. So the wrapping
`u8` taken mod `SEATS` is the place of the never-wrapping count, with no lemma. In the exercise
8 divides 65536 in the same way, so `idx % QSZ` is `ring_slot(l, i)` once `idx` is linked to
`l + i` (R4). Placeholders: `served: u8`, `t`, `place(t, j) = (t + j) % 4`.

| Experiment | Verifier |
|---|---|
| probe `assert((t % 256) % 4 == t % 4);` | ✓ known |

### The running index

**R4 · the invariant `cur == (t + i) % 256`** changes the **goal list**: it says what the running
`u8` is after `i` steps, in terms of the ghost count. Each pass's `wrapping_add` keeps it (R2), it
makes `cur % 4` the place of the `i`-th customer (R3) in every pass, and after the loop it gives
the ensures at `i == k`. Without it the loop forgets everything about `cur`. Placeholders:
`served: u8`, `k: u8` steps, `t`.

| Experiment | Verifier |
|---|---|
| off R4 `cur == (t + i) % 256,` | ✗ postcondition `s == (t + k) % 256` |
| probe `assert(cur % 4 == place(t, i as int));` | ✓ known |

### The witness of a bad entry

**R5 · `assert(P(w));` before a return whose `ensures` is `exists|k| … P(k)`** changes the
**context**: it adds the fact at `w`, and with it the term the `exists` needs. The exec code read
`table[served % 4]`, a term that does not mention `place(t, 0)`, so the verifier does not try
`k == 0` by itself, even though R3 makes the two equal. (M250's early return needed no witness:
there the getter's result already mentioned the spec term.) Placeholders: `table: &Vec<u32>`
with `table.len() == SEATS`, `served`, `t`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(table[place(t, 0)] > 0);` | ✗ postcondition `b ==> exists\|k: int\| 0 <= k < SEATS && table[place(t, k)] > 0` |

### A `Result` with a pair

**R6 · `ensures match r { Ok((a, b)) => …, Err(e) => … }`** changes the **goal list**: each return
proves only the arm of the value it returns, and the pattern `Ok((a, b))` names the two parts of
the pair. Error values are compared with `==` in spec code (`e == DeskErr::Full`). Without the
early `Err` return, the `Ok` return must prove `x < 200` for every `x`. Placeholders: `x: u8`, the
guide's `DeskErr`, the pair (row, column).

| Experiment | Verifier |
|---|---|
| off R6 `if x >= 200 { return Err(DeskErr::Full); }` | ✗ postcondition `Ok((row, col)) => x < 200 && row == x / 4 && col == x % 4,` · ✘ `old(x) < 200` |
| probe `return Ok((x % 4, x / 4));` | ✗ postcondition `return Ok((x % 4, x / 4));` · ✘ `row == old(x) / 4` |

### Worked combination

**W1 · R1 + R2 + R4 + R6:** call every waiting customer, or refuse with `Err(DeskErr::Full)` if
more wait than there are `SEATS`. Count with `wrapping_sub` and reject more than `SEATS` (R1, the
`Err` arm of R6), walk a running `u8` `cur` that tracks `t + i` with `wrapping_add` (R2, R4), and
return the pair `(new served, place of the next customer)` (the `Ok` arm of R6). The place is
`cur % SEATS` with no lemma (R3).

| Experiment | Verifier |
|---|---|
| off W1 `if w > SEATS { return Err(DeskErr::Full); }` | ✗ postcondition `Ok((cur, (cur % SEATS) as usize))` · ✘ `waiting(old(taken), old(served)) <= SEATS()` |
| off W1 `cur == (t + i) % 256,` | ✗ postcondition `Ok((cur, (cur % SEATS) as usize))` · ✘ `s == (old(t) + waiting(old(taken), old(served))) % 256` |
| probe `assert(w == waiting(taken, served));` | ✓ known |

The probe sits after the loop: there the check before the loop is known again (only the loop
body is isolated), so W1's invariant needs nothing but the index link. W1 has no early return
inside its loop.

The exercise adds three things to W1, each from an entry or an assumed pattern. Each pass reads
the ring at the slot of the running index (R3), so the ring's length must be restated inside the
loop. The heads are pushed with an "every entry pushed so far is right" invariant (M250 R5's
shape) that also records validity. And a bad head returns from inside the loop with its witness
asserted (R5); that return proves `k < pending` only if the count's link to `pending` is
restated in the invariant, because the loop body forgot it.

## Traps

- **`avail_idx - last_avail` is an overflow error** whenever the guest's index has wrapped past 0
  (R1). Use `wrapping_sub`: the subtraction mod 2^16 is exactly `pending`.
- **A non-wrapping test is wrong, not just unproved.** `avail_idx < last_avail || avail_idx -
  last_avail > QSZ` verifies its arithmetic but rejects a legal batch after a wrap
  (`last_avail == 65534`, `avail_idx == 2`: 4 pending), so the `Err` arm fails at that return.
  Linux casts the difference to `u16` for this reason.
- **`idx + 1` overflows at 65535.** The index is free-running: step it with `wrapping_add` (R2).
- **The loop forgets the `requires` and the check before it** (M037 R3). Restate
  `ring.len() == QSZ` (for the read) and `n == pending(…)` (for the return inside the loop).
  After the loop they are known again.
- **The running index must be linked to the ghost count** (R4), or nothing connects
  `ring[idx % QSZ]` to `ring[ring_slot(l, k)]`. Restating only `last_avail == l % 65536` is not
  enough for a running `idx`; `(l + i) % 65536` is what `idx` is.
- **The `exists` of the `Err` arm needs its witness** (R5): `assert` the bad entry at
  `ring_slot(l, i)` before `return Err(…)`.
- **`l` is ghost.** It appears in invariants and asserts, never in exec code
  ("cannot access spec-mode place in executable context").
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a difference of free-running indices | `let n = a.wrapping_sub(b);` (spec: `(a - b) % 65536`) | R1 |
| a count that never wraps, for the proof | parameter `Ghost(l): Ghost<nat>`, `requires last == l % 65536` | R2 |
| step a free-running index | `idx = idx.wrapping_add(1);` | R2 |
| the slot of a wrapping index | `(idx % QSZ) as usize`; `(x % 65536) % 8 == x % 8` is automatic | R3 |
| link the running index to the ghost count | `invariant idx == (l + i) % 65536` | R4 |
| prove an `exists` at an early return | `assert(P(i));` just before the `return` | R5 |
| an `ensures` over a `Result` with a pair | `match r { Ok((a, b)) => …, Err(e) => e == E::X && … }` | R6 |
| a `requires` or earlier check inside the loop | restate it in the invariant | M037 R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
