# M214 · tRRD and tFAW with a ring of four: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: structs and `impl` blocks, `&mut self` methods with `old(self)` and
`final(self)` in the contract, `Vec` and its view `v@`, `Vec::set`, `spec fn`, `forall`,
`assert forall … implies … by { }`, `Ghost<T>` and `x@`. **New here:** a ghost history
(`Ghost<Seq<u64>>`) whose tail a ring buffer mirrors, the trigger shape of a forall indexed by
`(head + k) % 4`, `%` by a literal, the counterexample a `false` result of a `bool ==` clause
needs when the forall's trigger is two entries, and the index shift after the ring's head moves
on.

**Terms.** A DRAM **rank** is a group of chips that answer one command together; it has several
**banks**. **ACT** (activate) opens a row of a bank so it can be read or written; opening a row
draws a burst of current, so JEDEC limits how often ACTs may come. **tRRD** (row-to-row delay)
is the least number of clock cycles between ACTs to two different banks of the rank; here 4.
(Two ACTs to the same bank are spaced by **tRC**, which this subset leaves out.) **tFAW**
(four-activate window) says no window of tFAW cycles may hold more than four ACTs; here 20. In
this problem it is stated in its equivalent per-ACT form: an ACT comes at least 20 cycles after
the ACT four before it. tFAW only adds a constraint because it is more than `4 * tRRD = 16`, as
on real parts: ACTs at 0, 4, 8, 12, 16 meet tRRD, and the fifth breaks tFAW. A **two-entry
trigger** `#[trigger] acts[i] … #[trigger] acts[j]` on a `forall|i, j|` means the verifier
builds an instance only when terms for both entries are around; an instance then creates no new
entry terms, so instances cannot set off more instances. A **ring buffer** of 4 slots keeps the last 4 values of a stream: `head` is the slot
of the oldest, the next ones follow at `(head + 1) % 4`, `(head + 2) % 4`, …, and a new value
either fills the next free slot or overwrites the oldest and moves `head` on.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M214` checks that.
To try a SKELETON checkpoint, copy `solution.rs`'s function into a copy of `problem.rs` (or your own
attempt), delete that step, and run `tools/check-file <copy>.rs`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `t == self.log@.last()` or `t == self.log@[…]` | the ring clause of `well_formed` was not used at the slot you read: the read's index does not have the trigger's shape | assert the instance with the index written `(self.head + K) % 4` (R1) |
| postcondition not satisfied, on `ok == legal(…push(now))` at `return false` | the verifier did not find an instance of `legal` that breaks for the longer log; it points at the clause | assert the broken instance, both entries written on `s.push(now)` (R3) |
| postcondition not satisfied, on `ok == legal(…push(now))` and on `final(self).well_formed()`, pointing at the tFAW clause | `true` was returned for an ACT that breaks tFAW: the tFAW check is missing or off by one | check `now - first < 20` with `first` from `oldest` |
| postcondition not satisfied, on `final(self).well_formed()` | one clause fails at the return; the ✔/✘ tree marks it with `✘` | the ring clause: the assert forall (R5, W1); the log: the ghost push (R4) |
| assertion failed, on an `assert forall` | the block did not prove the body for an arbitrary `k`: an instance of the old forall is missing inside | the old ring clause at `k + 1` (R5, W1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| `(mut_ref_future(old(self))).well_formed() ✘` in the tree | `final(self).well_formed()`; `mut_ref_current(old(self))` is `old(self)` | look at the `✘` clause under it |
| function body check: Resource limit (rlimit) exceeded | the verifier ran out of budget in that function before it decided; often a missing fact elsewhere in it | fix the function's other errors first, then compare with its SKELETON |
| note: function body check: not all errors may have been reported | Verus stopped after the first failures in that function | fix those first; more may follow |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`, and a
Ghost field `self.log@` as plain `self.log`.

---

## Part 1 · `newest`

Statement: with at least one ACT in the log, return the last ACT time, `log.last()`, read from the
ring.

### One instance of the ring clause

**R1 · `assert(v[(h + (n - 1)) % 5] == w[n - 1]);`** changes the **context**: it names one
instance of a forall whose trigger is `v[(h + k) % 5]`. The verifier uses a forall only at terms
that match its trigger, and matching is by the shape of the term, not by arithmetic: the term
must be `v[(h + something) % 5]`. `v[(h + n - 1) % 5]` is `v[((h + n) - 1) % 5]`, and `v[h % 5]`
has no `+` at all, so neither fires the forall, although each equals an instance. Asserting the
instance with the index in the trigger's shape (`h + (n - 1)`, `h + 0`) fires it, and afterwards
the arithmetic links it to the other spelling. Placeholders: `v w: Seq<u32>`, `h n: int` with
`0 <= h`, `0 < n <= 5`.

| Experiment | Verifier |
|---|---|
| probe `assert(v[(h + n - 1) % 5] == w[n - 1]);` | ✗ unknown |
| probe `assert(v[h % 5] == w[0]);` | ✗ unknown |
| off R1 `assert(v[(h + (n - 1)) % 5] == w[n - 1]);` | ✗ postcondition `v[(h + n - 1) % 5] == w[n - 1]` · ✘ `old(v).index((old(h) + old(n) - 1) % 5) == old(w).index(old(n) - 1)` |
| off R1 `assert(v[(h + 0) % 5] == w[0]);` | ✗ postcondition `v[h % 5] == w[0]` · ✘ `old(v).index(old(h) % 5) == old(w).index(0)` |

In the exercise the forall is `well_formed`'s ring clause, with trigger
`self.ring[(self.head + k) % 4]`, and the newest entry is `k = count - 1`.

### Wrapped indices

**R2 · `%` by a literal** changes nothing: the verifier does linear arithmetic modulo a constant
by itself. A wrapped index is below the modulus, so `self.ring[(…) % 4]` is in bounds once
`ring.len() == 4` is known; adding the modulus changes nothing; and a head moved by one,
`(h + 1) % 5`, plus `k` lands where `h` plus `k + 1` does. No lemma is needed. Placeholders:
`h k: int` with `0 <= h < 5`, `0 <= k`.

| Experiment | Verifier |
|---|---|
| probe `assert((h + k) % 5 < 5);` | ✓ known |
| probe `assert((h + 5) % 5 == h);` | ✓ known |
| probe `assert(((h + 1) % 5 + k) % 5 == (h + (k + 1)) % 5);` | ✓ known |

## Part 2 · `oldest`

Statement: with at least 4 ACTs, return the ACT four back, `log[log.len() - 4]`, read from the
ring. Then `count == 4`, and that ACT is entry `k = 0` of the ring clause, in slot `head`.

The read `self.ring[self.head]` has no `+`, so it is R1's second case: assert the instance with the
slot written `(self.head + 0) % 4`. That `(head + 0) % 4 == head` needs nothing (R2).

## Part 3 · `try_act`

Statement: return whether an ACT at `now` keeps the log legal, that is `legal(log.push(now))`. If
it does, record it: the ring gets `now` (in the next free slot, or over the oldest), and the ghost
log gets `now` appended. If not, the log is unchanged. `well_formed` holds again either way.

### Refusing

**R3 · returning `false` for `ensures b == P(s.push(x))`** changes the **goal**: with `b` false the
goal is `!P(s.push(x))`, and `P` is a forall, so the verifier must find an instance that is
false. It does not search for one, and when the trigger is two entries (`s[i]` and `s[j]`) it
builds an instance only from terms for both. The broken pair ends at the new last entry,
`s.len()`. Assert the broken instance itself, with both entries written on `s.push(x)`:
`s.push(x)[s.len() as int] > s.push(x)[s.len() - 1] + 100`. Mentioning only the new entry is
not enough: in the exercise, `assert(s.push(now)[s.len() as int] == now);` before the
`return false` still leaves the postcondition failing. Returning `true` needs nothing: the old
forall covers the old pairs and the branch condition covers the new one. Placeholders: the
guide's `quiet(s)` (no sample more than 100 above the one before), `s: Ghost<Seq<u32>>` with
`quiet(s@)`, `last == s@.last()`, a new sample `x`.

| Experiment | Verifier |
|---|---|
| probe `assert(!quiet(s@.push(x)));` | ✗ unknown |
| off R3 `assert(s@.push(x)[s@.len() as int] > s@.push(x)[s@.len() - 1] + 100);` | ✗ postcondition `b == quiet(s@.push(x))` · ✘ `quiet(old(s).push(old(x)))` |
| probe `assert(quiet(s@.push(x)));` | ✓ known |

In the exercise the pairs are `(s.len() - 1, s.len())` for the tRRD clause and
`(s.len() - 4, s.len())` for the tFAW clause, one assert before each `return false`.

### Recording the ACT

**R4 · `self.log = Ghost(e);` inside `proof { }`** changes the **context**: the Ghost field gets
the spec value `e`, and afterwards `self.log@ == e`. Nothing else changes and nothing is
compiled. A history grows with `Ghost(s.push(x))`, where `s` is a snapshot taken before (or
`self.log@` itself). Placeholders: the guide's `Delay`, its ghost history `heard`, a sample `x`.

| Experiment | Verifier |
|---|---|
| off R4 `self.heard = Ghost(self.heard@.push(x));` | ✗ postcondition `final(self).heard@ == old(self).heard@.push(x)` · ✘ `(mut_ref_future(old(self))).heard == (mut_ref_current(old(self))).heard.push(old(x))` |

### The ring clause again

**R5 · an index shift inside `assert forall|k| … implies … by { }`** changes the **context**.
After a rotation (the oldest slot overwritten, the head moved on by one) the new entry `k` is the
old entry `k + 1`. The old forall is needed at `k + 1`, a term no line mentions, so it does not
fire. One assert of the old trigger term at `k + 1` inside the block supplies it. The last entry,
the value just written, needs nothing; nor do entries that kept their slot (the ring was not
full). Placeholders: `r w: Seq<u32>` of length 3 with `r[(h + k) % 3] == w[k]`, the rotated
`r.update(h, x)` with head `(h + 1) % 3` and window `w.drop_first().push(x)`.

| Experiment | Verifier |
|---|---|
| probe `assert(r.update(h, x)[((h + 1) % 3 + k) % 3] == r[(h + (k + 1)) % 3]);` | ✓ known |
| off R5 `assert(r[(h + (k + 1)) % 3] == w[k + 1]);` | ✗ assertion `assert forall\|k: int\| 0 <= k < 3 implies #[trigger] r.update(h, x)[((h + 1) % 3 + k) % 3] == w.drop_first().push(x)[k] by {` |

### Worked combinations

**W1 · R2 + R4 + R5:** the guide's 3-tap delay line hears a sample: overwrite the oldest tap
(slot `pos`), move `pos` on by one, append to the ghost history, then `ok()` again with an
`assert forall` over the three taps and the shifted old instance for the first two. Snapshots
`r`, `s`, `p` of the taps, the history and `pos` keep the inner assert short.

| Experiment | Verifier |
|---|---|
| off W1 `self.heard = Ghost(s.push(x));` | ✗ assertion `#[trigger] self.taps[(self.pos + k) % 3] == self.heard@[self.heard@.len() - 3 + k] by {` · ✗ postcondition `final(self).heard@ == old(self).heard@.push(x)` |
| off W1 `assert(r[(p + (k + 1)) % 3] == s[s.len() - 3 + (k + 1)]);` | ✗ assertion `#[trigger] self.taps[(self.pos + k) % 3] == self.heard@[self.heard@.len() - 3 + k] by {` |

**W2 · R1 + R3:** may sample `x` come next on the delay line? Read the newest tap. Its index
`(self.pos + 2) % 3` already has the trigger's shape (`k = 2`), so it needs no assert; a refusal
needs the broken instance of `quiet`, both entries named (on a ghost snapshot `h` of the
history).

| Experiment | Verifier |
|---|---|
| probe `assert(last == self.heard@.last());` | ✓ known |
| off W2 `assert(h.push(x)[h.len() as int] > h.push(x)[h.len() - 1] + 100);` | ✗ postcondition `b == quiet(self.heard@.push(x))` · ✘ `quiet(old(self).heard.push(old(x)))` |

The exercise's `try_act` combines both: W2's decision twice, the tRRD check with `newest` and
the pair `(s.len() - 1, s.len())`, then, when the ring is full, the tFAW check with `oldest` and
the pair `(s.len() - 4, s.len())`; then W1's recording, with a second case for a ring that is
not yet full.

## Traps

- **The trigger is matched by shape, not by value** (R1). `self.ring[(self.head + self.count - 1) % 4]`
  equals an instance of the ring clause, but it is `(head + count) - 1`, not `head + k`, so it
  fires nothing. Assert the instance with `self.head + (self.count - 1)`. The same holds for
  `self.ring[self.head]`: write `self.head + 0`.
- **`false` needs a counterexample, both entries named** (R3). `ok == legal(s.push(now))` with
  `ok` false is the goal `!legal(s.push(now))`. Each clause of `legal` triggers on two entries,
  so write the broken instance with both: `s.push(now)[s.len() - 1]` (tRRD) or
  `s.push(now)[s.len() - 4]` (tFAW) against `s.push(now)[s.len() as int]`.
- **tFAW is a check of its own.** With tFAW = 20 > 4 * tRRD, an ACT can pass tRRD and still
  break tFAW. Without the tFAW check, `try_act` accepts it and the postconditions fail at the
  tFAW clause.
- **`now - last` and `now - first` cannot underflow.** The requires puts `now` at or above
  `log.last()`, and `newest` returns exactly `log.last()`. `first` (from `oldest`) is at or below
  `log.last()` by `legal`'s first clause, at the pair `(log.len() - 4, log.len() - 1)`, whose two
  entries the two calls' ensures mention. The requires `now < 2^62` keeps all times far from
  `u64::MAX`.
- **Snapshot before you change anything.** `let ghost s = self.log@; let ghost r = self.ring@;
  let ghost h = self.head as int;` must come before the `set`; afterwards `self.ring@` and
  `self.head` are already the new ones.
- **Only the full ring needs an assert inside the assert forall** (R5). When `count < 4` every
  old entry kept its slot, and the new one is the slot just written.
- **`legal` of the longer log needs nothing on acceptance.** The two checks passed for the pairs
  that end at the new entry, and `legal(log)` covers the old pairs.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the ring clause at slot `(head + K) % 4` | `assert(self.ring[(self.head + K) % 4] == self.log@[self.log@.len() - self.count + K]);` with `K` spelled so the index is `self.head + …` | R1 |
| an index that wraps, in bounds | `(self.head + self.count) % 4`, `(self.head + 1) % 4`: nothing to prove | R2 |
| `false` for `ok == legal(s.push(now))`, tRRD broken | `assert(s.push(now)[s.len() - 1] + 4 > s.push(now)[s.len() as int]);` before `return false;` | R3 |
| `false` for `ok == legal(s.push(now))`, tFAW broken | `assert(s.push(now)[s.len() - 4] + 20 > s.push(now)[s.len() as int]);` before `return false;` | R3 |
| append to the ghost log | `proof { self.log = Ghost(s.push(now)); }` | R4 |
| the ring clause after the head moved on | `assert forall\|k: int\| 0 <= k < self.count implies #[trigger] self.ring[(self.head + k) % 4] == … by { if s.len() >= 4 && k < 3 { assert(r[(h + (k + 1)) % 4] == s[s.len() - 4 + (k + 1)]); } }` | R5 |
| the old ring, log and head in proof code after a change | `let ghost r = self.ring@; let ghost s = self.log@; let ghost h = self.head as int;` first | W1 |
| read the newest slot when the index already has the trigger's shape | nothing to assert | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
