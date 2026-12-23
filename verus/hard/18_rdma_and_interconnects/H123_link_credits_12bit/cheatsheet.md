# H123 · Link-level credits with 12-bit FCTBS/FCCL: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entries **W1**–**W2** are `w1_route` and `w2_run_ok`. Toggle its step, save, and watch the same
errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` and `proof fn` with `requires`/`ensures`, `if`/`else`,
`match` on an enum with named fields (`Pkt::Data { blocks, .. } => …`), structs and the update
syntax `S { f: e, ..s }`, `Seq` and its operations (`push`, `remove`, `drop_first`, `len`), `int`
and `nat`. **Seen before, repeated here** so the sheet stands alone: H108's state machine written
as spec fns (`init`, one spec fn per action, `next_step`, `is_behavior`, `safety`), an invariant
found by counterexamples to induction (R1), induction over a behavior (R6) and the `assert forall`
that ends it (W2). **New here:** 12-bit registers paired with unbounded ghost mirrors and the
`% 4096` facts the solver knows by itself (R2); when a wrapped 12-bit comparison may be trusted
(R3); a pairwise fact over a lossy FIFO, which `remove`, `drop_first` and `push` keep with no help
(R4); an induction whose bound moves in the recursive call (R5, W1); and a case split on the step,
which keeps `next_preserves` under the solver's resource limit, with one lemma per step to name the
conjunct each step breaks.

**The model.** InfiniBand (IB) Architecture Vol 1, **link layer** only: one physical link between
two ports. Link-level flow control sits below every transport service, so no queue pair appears. Data
crosses the link in packets measured in **blocks** of 64 bytes, on a **VL** (virtual lane, a
separate set of buffers; one VL here). The receiving port has a buffer of `C = 1024` blocks and
never drops a packet for lack of room, so the sender must never send more than fits:
**credit-based flow control**. The sender counts **FCTBS** (flow control total blocks sent), the
receiver counts **ABR** (adjusted blocks received), and the receiver tells the sender an absolute
**FCCL** (flow control credit limit) = ABR + free buffer blocks: "you may have sent up to this
many blocks in total". The sender may send `b` more blocks while FCTBS + b <= FCCL. All three
are **12-bit** fields in the hardware (values 0..4095, they wrap), so the test is done modulo
4096: `(fccl - (fctbs + b)) % 4096 <= 2048`. A data packet can be lost on the link (a CRC error,
for instance); its blocks then never reach ABR, and the receiver would under-count forever.
**Flow-control packets** (`Fc` here) repair that: the sender sends its FCTBS, and on arrival the
receiver sets ABR := FCTBS, as if every block sent before it had arrived (the lost ones are not
in the buffer, so this only returns credit). In the model the forward link `fwd` carries `Data`
and `Fc` packets and the back link `back` carries `Credit` updates (an FCCL); both are FIFO
sequences that may lose any packet but never duplicate or reorder (one physical link delivers in
order). Each 12-bit register `x` has an unbounded **ghost mirror** `x_g`: the count it would show
with no wrapping, which only the proof sees. Each forward packet also carries a ghost `fctbs_g`,
the sender's `fctbs_g` right after it left; for an `Fc` that is the mirror of its `fctbs`.
**safety** is **credit conservation**: the buffer plus every data block still on the forward link
fits in `C`, so no arrival can overflow the buffer.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H123` checks that.
To try a SKELETON checkpoint, copy `solution.rs` or your `problem.rs` somewhere, edit the copy,
and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `ensures inv(st2)` in a step lemma | some conjunct of `inv` at the new state is not proved; the ✔/✘ tree marks which | read the `✘` line. If the old state your `inv` allows could really break it, strengthen `inv` (R1) |
| postcondition not satisfied, on `safety(st)` in `inv_safe` | `inv` does not bound `buf + inflight(fwd)`: a conjunct is missing, or the helper lemma is not called | the helper lemma (R5, W1), or the missing role |
| precondition not satisfied, at a call of the helper lemma or of `next_preserves` | the caller does not know the callee's `requires` | the conjunct of `inv` the `✘` names, or the induction hypothesis (R6) |
| function body check: Resource limit (rlimit) exceeded | the solver gave up on that function, here `next_preserves` doing all eight steps in one body, with no ✔/✘ tree | a `match` on the step; let its arms call one lemma per step, so that a missing conjunct shows as that lemma's `✘` lines |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `old(st2)` is the parameter `st2`; `tmp%` is an argument at a call; `tmp%% <= tmp%%` is one link of a chained comparison `a <= b <= c` |
| note: function body check: not all errors may have been reported | Verus stopped listing failures in that function | harmless: fix the listed ones and save again |

In this exercise the trees are long: `./check verus H123` prints the last 25 lines of Verus's
output and only the message and location of each earlier error. `./check -v verus H123` prints
all of it.

---

## Part 1 · `inv`

Statement: `inv(st)` is the invariant. It must hold at `init`, be kept by every step, and give
`safety` (through `inv_safe`). Its body is yours.

### Counterexamples to induction

**R1 · an invariant conjunct** changes the **goal list**. "Every state of every behavior is safe"
is a statement about whole runs. An invariant turns it into small goals: `inv` at the start,
every step keeps `inv`, and `inv ==> safety`. The property alone is rarely kept: some state is ok
but one step takes it to a bad state. If no run reaches that state, it is a **counterexample to
induction**, and `inv` needs a conjunct that rules it out (which must itself hold at the start
and be kept). Placeholders: a `Lift` with 8 places, `inside` riders and `room` places offered at
the door; `Board` needs `room > 0`; ok means `inside <= 8`. The state `inside == 8, room == 1` is
ok, and one Board makes it 9: "riders plus offered places never exceed 8" rules it out. This is
the shape of the whole exercise: blocks in the buffer plus the room the receiver has promised
never exceed C.

| Experiment | Verifier |
|---|---|
| off R1 `&&& l.inside + l.room <= 8` | ✗ postcondition `r1_inv(l2),` |

### 12-bit registers and their mirrors

**R2 · a mirror fact `x == x_g % 4096`** in the **context**. A 12-bit register `x` shows its
unbounded ghost count `x_g` modulo 4096. With a literal modulus the solver knows
`x_g == 4096 * (x_g / 4096) + x_g % 4096` by itself (ANNOTATION_EFFECTS, `/` and `%` by a literal),
so the mirror fact survives a step that adds `d` to both sides with no lemma. Without the fact,
nothing links the register to the count. In the exercise there are three mirrored registers
(`fctbs`, `fccl`, `abr`), and every `Fc` packet and `Credit` carries one more 12-bit value with its
mirror: that is role 1 and a part of roles 4 and 5. Placeholders: `odo`, a car's 12-bit odometer,
and `odo_g`, the miles it really drove; `d` more miles.

| Experiment | Verifier |
|---|---|
| off R2 `odo == odo_g % 4096,` | ✗ postcondition `(odo + d) % 4096 == (odo_g + d) % 4096,` |
| probe `assert(0 <= odo < 4096);` | ✓ known |

**R3 · trusting a wrapped comparison** changes the **context** the test needs. The 12-bit test
`(lim - (odo + d)) % 4096 <= 2048` compares two registers that have both wrapped. It implies the
true comparison `odo_g + d <= lim_g` once the context says the count is not already past the
limit (`odo_g <= lim_g`) and `d` is small (`1 <= d <= 64`): a true shortfall of at most 64 wraps to
4032 or more, far above 2048. The converse (the true comparison implies the 12-bit test) needs a
gap `lim_g - odo_g` of at most 2048, which the probe shows is unknown. Safety needs only the
first direction. Placeholders: `odo`/`odo_g` as in R2, a 12-bit display `lim` of the lease limit
`lim_g` (miles).

| Experiment | Verifier |
|---|---|
| off R3 `odo_g <= lim_g,` | ✗ postcondition `(lim - (odo + d)) % 4096 <= 2048 ==> odo_g + d <= lim_g,` |
| probe `assert(odo_g + d <= lim_g ==> (lim - (odo + d)) % 4096 <= 2048);` | ✗ unknown |

In the exercise this is what role 2 must supply: without it, SendData's lemma cannot read the
frozen test in `send_data` as a true comparison of the ghost counts.

### Order on a lossy FIFO

**R4 · a pairwise fact** `forall|i, j| 0 <= i < j < q.len() ==> R(q[i], q[j])`, with both reads
marked `#[trigger]` (one trigger must mention both `i` and `j`), in the **context**. vstd says
where each entry of `q.remove(k)`, `q.drop_first()` and `q.push(x)` came from, so the verifier
carries a pairwise fact to all three by itself: a lost packet, a delivered head, a sent packet.
`push` also needs the new entry related to every old one (the second step). In the exercise both
links are FIFOs in send order (roles 4 and 5), and Fc's resync is why role 4 must be pairwise:
when an `Fc` moves `abr_g` up to its `fctbs_g`, each packet behind it must still have room for its
blocks above the new `abr_g`, which a fact about each packet alone does not say. Placeholders: a
deli queue `q: Seq<int>` of ticket numbers growing from head to tail, a position `k`, a new
ticket `x`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|i: int, j: int\| 0 <= i < j < q.len() ==> #[trigger] q[i] < #[trigger] q[j],` | ✗ postcondition `q.remove(k)[i] < #[trigger] q.remove(k)[j],` · ✗ postcondition `q.push(x)[i] < #[trigger] q.push(x)[j],` · ✘ `old(q).remove(old(k)).index(i) < old(q).remove(old(k)).index(j)` · ✘ `old(q).drop_first().index(i) < old(q).drop_first().index(j)` · ✘ `old(q).push(old(x)).index(i) < old(q).push(old(x)).index(j)` |
| off R4 `forall\|i: int\| 0 <= i < q.len() ==> #[trigger] q[i] < x,` | ✗ postcondition `q.push(x)[i] < #[trigger] q.push(x)[j],` · ✘ `old(q).push(old(x)).index(i) < old(q).push(old(x)).index(j)` |

With the solution's `inv`, every step lemma verifies with an empty body: the pairwise facts move
through `push`, `drop_first` and `remove` on their own.

## Part 2 · `behavior_safe` and the milestones

Statement: for a behavior `bh` with its steps `steps` (`is_behavior`), every state `bh[k]` is
safe. The milestones `inv_safe` (inv gives safety), `next_preserves` (one step keeps inv) and
`inv_at` (the induction) are optional.

### An induction whose bound moves

**R5 · a recursive `proof fn` whose bound changes in the recursive call.** The call on the rest
of the sequence (`s.drop_first()`) is the induction hypothesis: it changes the **context**, but
only for the arguments it is called at, and only if its `requires` hold there. Here they hold at
a new lower bound, the first entry `s[0]`, since every later entry is above it (the pairwise fact,
R4). At the old bound `lo` the hypothesis gives `lo + (s.len() - 1) <= hi`, one short of the goal.
Placeholders: house numbers `s: Seq<int>` along a street, growing, all in `(lo, hi]`.

| Experiment | Verifier |
|---|---|
| off R5 `r5_houses(s.drop_first(), s[0], hi);` | ✗ postcondition `lo + s.len() <= hi,` |

**W1 · R4 + R5 on a delivery van's route:** each stop unloads `boxes` boxes, one minute per box,
and the van leaves it at minute `leave`. If the first stop is left no earlier than `lo` plus its
boxes, every stop is left by `hi`, and a later stop is left at least its boxes after an earlier
one, all the boxes fit between `lo` and `hi`. `unload` peels the first stop, like the exercise's
`inflight`, so the induction runs on `drop_first`, and the bound moves to the minute the van left
the first stop; the pairwise fact gives the rest of the route its first-stop requires at that new
bound. The exercise's helper lemma for `inv_safe` has the same induction over packets; its
requires are whatever `inv` gives you about `fwd`.

| Experiment | Verifier |
|---|---|
| off W1 `w1_route(s.drop_first(), s[0].leave, hi);` | ✗ postcondition `lo + unload(s) <= hi,` |

### A case split on the step, and one lemma per step

`next_preserves` must show that each of the eight steps keeps `inv`. With the solution's `inv`,
a lemma per step verifies with an empty body, yet `next_preserves` with an empty body stops with
**Resource limit (rlimit) exceeded**: the solver works on one function at a time, with one budget,
and all eight steps at once exceed it. A `match` on the step splits the goal into eight cases, and
that is the fix: with the finished `inv` even empty arms verify. The step lemmas are for the
search. While `inv` is still missing a conjunct, the empty-arm version can again stop at the
rlimit, with no ✔/✘ tree (measured with role 4's pairwise fact missing), whereas a lemma per step
reports exactly which conjunct its step breaks. So write the step lemmas first, and let the
`match` call them. No guide entry: the effect appears only at
the exercise's size. (A small case may need no lemma: in R6 below, `Leave` has none.)

### Induction over a behavior

**R6 · a recursive `proof fn` with `decreases k`** is an induction on `k`. The call at `k - 1`
changes the **context**: the invariant at `ls[k - 1]` is known. `lift_run` gives the step
`moves[k - 1]` from `ls[k - 1]` to `ls[k]` (its forall fires on the term `moves[k - 1]`), and a
`match` on that step calls its step lemma. For `k == 0` the start state satisfies the invariant by
itself. Placeholders: a run `ls: Seq<Lift>` with its `moves: Seq<Move>`.

| Experiment | Verifier |
|---|---|
| off R6 `r6_inv_at(ls, moves, k - 1);` | ✗ precondition `r1_inv(l),` · ✗ postcondition `r1_inv(ls[k]),` · ✘ `tmp%.inside + tmp%.room <= 8` |

Without the hypothesis the verifier knows nothing about `ls[k - 1]`, so the step lemma's
`requires` fails, and so does the postcondition.

**W2 · R6 + an `assert forall`:** every lift of a run is ok. The `by` block calls the induction
lemma at `k`, and `lift_ok` is a conjunct of the invariant. In the exercise `safety` is not a
conjunct, so the `by` block makes a second call, `inv_safe(bh[k])`.

| Experiment | Verifier |
|---|---|
| off W2 `assert forall\|k: int\| 0 <= k < ls.len() implies lift_ok(#[trigger] ls[k]) by { r6_inv_at(ls, moves, k); }` | ✗ postcondition `forall\|k: int\| 0 <= k < ls.len() ==> lift_ok(#[trigger] ls[k]),` |

## Traps

- **Safety does not belong in `inv`.** `inflight` peels the head of `fwd`, so it unfolds by
  itself for Recv (`drop_first`) but says nothing about `fwd.push(..)` (SendData, SendFc) or
  `fwd.remove(i)` (LoseFwd) without an induction. `inv = safety(st)` fails in exactly those three
  step lemmas. Keep `inv` about ghost counts and send order, and derive safety once, in
  `inv_safe` (R5, W1).
- **"The sender is not past its limit" is needed for safety, not for any step** (R3). Leave it
  out of `inv` and every step lemma still passes; only `inv_safe` fails, because the chain from
  `inflight` to `C` has lost a link. The 12-bit test matters only for keeping that conjunct: with
  it, SendData's lemma reads the wrapped test as a true comparison of ghost counts. So a failing
  `inv_safe` with every step lemma passing means a link of that chain is missing, not a step.
- **A per-packet bound is not enough on `fwd`** (R4). An `Fc` moves `abr_g` up to its own
  `fctbs_g`; the packets behind it need room above the new `abr_g`, which only a pairwise fact
  gives.
- **Credits can be stale but never ahead.** `back` is FIFO, and the receiver's limit
  `abr_g + C - buf` never decreases (Drain raises it, Data leaves it unchanged, Fc never lowers it). So an older
  `Credit` never promises more than a newer one, and installing one never takes the sender past
  what the receiver can still honor: role 5.
- **`% 4096` with a literal needs no lemma** (R2). Do not reach for `vstd::arithmetic::div_mod`:
  the mirror conjuncts are the whole 12-bit argument.
- **`next_preserves` with no case split runs out of resources,** and then prints no ✔/✘ tree to
  learn from. A `match` on the step fixes that; calling one lemma per step from its arms also
  tells you which conjunct each step breaks.
- **The trees are long.** `./check verus H123` can cut off the top of one, and lists an earlier
  error without its tree; run `./check -v verus H123` to see every `✘`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| find a missing `inv` conjunct | read the `✘` of a failing `ensures inv(st2)`; add the fact that rules out the bad old state | R1 |
| a 12-bit register and its ghost count | `inv` conjunct `x == x_g % 4096` (literal modulus: no lemma) | R2 |
| trust the wrapped test `(lim - (x + d)) % 4096 <= 2048` | know `x_g <= lim_g` and `1 <= d <= 64`; it then gives `x_g + d <= lim_g` | R3 |
| send order on a lossy FIFO | `forall\|i: int, j: int\| 0 <= i < j < s.len() ==> R(#[trigger] s[i], #[trigger] s[j])` | R4 |
| a sum over a sequence bounded by its order | `proof fn` on `s.drop_first()` with the lower bound moved to the head's value | R5, W1 |
| a step relation with many cases (rlimit) | a `match` on the step, its arms calling one lemma per case: `match step { Step::A(x) => a_keeps(st, st2, x), … }` | |
| the invariant at every state of a behavior | `proof fn inv_at(…, k) decreases k { if k > 0 { inv_at(…, k - 1); next_preserves(bh[k - 1], bh[k], steps[k - 1]); } }` | R6 |
| safety at every state | `assert forall\|k\| 0 <= k < bh.len() implies safety(#[trigger] bh[k]) by { inv_at(…, k); inv_safe(bh[k]); }` | W2 |
| 12-bit values | 0..4095; the test's threshold is 2048, half the range | |
