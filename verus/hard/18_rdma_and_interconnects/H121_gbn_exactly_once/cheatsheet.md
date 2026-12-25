# H121 · Go-Back-N delivers an ordered prefix and never acknowledges a missing WRITE: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entries **W1**–**W3** are `w1_step_keeps`, `w2_head_is_wanted` and `w3_inv_at` with
`w3_run_in_order`. Toggle its step, save, and watch the same errors appear. Generic annotations
are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` and `proof fn` with `requires`/`ensures`, `if`/`else`,
`match` on an enum, structs and struct update syntax (`S { f: v, ..s }`), `Seq` and its
operations (`push`, `take`, `remove`, `drop_first`, indexing). From M192:
`assert forall|x| P(x) implies Q(x) by { … }` proves a forall one instance at a time.
**Seen before, repeated here** so the sheet stands alone: `psn_add` and 24-bit PSNs (E133, M224),
a state machine as spec fns with an invariant you write (H108). **New here:** channels as lossy
first-in-first-out `Seq`s, a forall over a channel's contents that survives push, remove and
drop_first, extensionality on `take` prefixes inside an invariant, a bound that makes a wrapped
number name one position, and an induction whose base case needs a lemma.

**The model.** InfiniBand (IB) Architecture Vol 1, RC (reliable connected) transport only: one
*queue pair* (QP) on each side, joined by one connection that IB delivers in order. The
*requester* posts work: here each posted work request (a WQE, work queue element) is an
**RDMA WRITE**, which asks the other side to place a payload in its memory, and each WRITE fits
in one packet. Every packet carries a **PSN** (packet sequence number) of 24 bits; the first one
is the connection's initial PSN `isn`, and WRITE `k` (counting from 0) travels with
`psn_add(isn, k) = (isn + k) mod 2^24`. The *responder* keeps the PSN it expects next, its
*ePSN*. A packet with that PSN is new: it places the data and expects the next PSN. A packet
with another PSN is a *duplicate* (a copy of a packet it already placed) or comes *after a lost
packet*; it discards it. It answers with an **ACK** (acknowledgement) that is *cumulative*: in
IB an ACK carries the PSN of the last packet it acknowledges (one less than the new ePSN) and
acknowledges every packet up to that one. After a gap, IB sends instead a **NAK** (negative
acknowledgement, "PSN sequence error") that carries the ePSN itself. The model merges the two,
a choice made the way TCP numbers its ACKs: an ACK carries the number `a` of the WRITE the
responder expects next (the IB ACK's PSN plus one), which acknowledges every WRITE before `a`,
and a NAK is that same ACK. The requester keeps `una`, the oldest WRITE not acknowledged,
and `nxt`, the next WRITE to send (the names come from TCP's `snd.una`/`snd.nxt`). When no ACK
comes in time, it *goes back*: `nxt := una`, and it sends every WRITE from `una` again. That is
**Go-Back-N** (IBA Vol 1 §9.7, reliable service). Retransmission is why the responder sees
duplicates at all, and the PSN check is what keeps it from placing a WRITE twice. A WRITE whose
ACK the requester has seen gets a successful *completion* (a CQE in its completion queue): the
application may then rely on the data being placed. So the model's safety has two halves: what
the responder placed is exactly the posted WRITEs, in order, each once; and `una` never passes
what was placed. Model choices, all in the frozen spec: both channels are FIFO and lose entries
anywhere, never duplicating or reordering them; an ACK names the next expected WRITE, as above,
and carries that WRITE number already decoded (decoding a 24-bit PSN is M224); fewer than
`2^24` WRITEs are posted in all, so no PSN is used twice (real RC wraps PSNs and stays correct
by keeping fewer than `2^23` outstanding, which is M224's window); each packet also carries its
WRITE's true number `num`, which no step reads: it is there so `inv` can talk about it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H121` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `ensures inv(st2)` | some conjunct of `inv` at the new state is not proved; the ✔/✘ tree marks which | read the `✘` line: supply the missing fact with an `assert` (R2, R3), or, if the old state could really break it, strengthen `inv` (R1) |
| postcondition not satisfied, `✘` on `….delivered == ….posted.subrange(0, ….epsn)` | an equation between sequences inside `inv` is not proved; Verus prints `s.take(n)` as `s.subrange(0, n)` | an `=~=` assert between the two sides (R2, R3) |
| assertion failed, on an `=~=` assert | the two sequences differ at some entry as far as the verifier knows: a fact about the old state is missing | usually an `inv` conjunct: that the head packet is the expected WRITE (W2), or that `epsn` is within `posted` |
| precondition not satisfied, at a milestone call, `✘ inv(tmp%)` | the caller does not know `inv` at the old state | the induction hypothesis, the call at `k - 1` (R6) |
| postcondition not satisfied, on `ensures inv(bh[k])`, at `k == 0` | the base case: `inv` at the initial state is not proved by itself | call `init_inv` there (W3) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `old(st2)` is the parameter `st2`; `empty()` is the empty sequence; `tmp%` is an argument at a call |
| Resource limit (rlimit) exceeded | the solver searched too long, typically for a step of the behavior it was not pointed at | name the step: in the guide `assert(tank_fill(ts[k - 1], ts[k]));` (R6), in the exercise the call to `step_preserves` |
| note: function body check: not all errors may have been reported | Verus stopped listing failures in that function | harmless: fix the listed ones and save again |

In this exercise the trees are long: `./check verus H121` prints the last 25 lines of Verus's
output and only the message and location of each earlier error. `./check -v verus H121` prints
all of it.

---

## Part 1 · `inv`

Statement: write the invariant `inv(st)`: facts about a state that hold at `init`, are kept by
every step, and give `safety`. `safety` alone is not kept (R1).

### Counterexamples to induction

**R1 · an invariant conjunct** changes the **goal list**. "Every state of every behavior is
safe" is a statement about whole runs. With an invariant it becomes three obligations about one
state or one step: `inv` at the start, `inv` kept by every step, `inv ==> safety`. If `inv` is
too weak, the step lemma fails on a **counterexample to induction**: a state that `inv` allows,
that no run reaches, and that one step takes to a bad state. The fix is a conjunct that rules it
out. In the guide, `tank_ok` (level `>= 0`) alone is not kept: a tank at level 0 with inflow -5
is ok and one Fill breaks it, so the conjunct `inflow >= 0` joins the invariant. In the exercise
`safety(st)` alone fails the same way: Recv could place a packet that carries the wrong data, or
whose PSN matches by accident, and RecvAck could move `una` past `delivered`. Placeholders: the
`Tank` fields `level`, `inflow`.

| Experiment | Verifier |
|---|---|
| off R1 `&&& t.inflow >= 0` | ✗ postcondition `r1_inv(t2),` · ✗ postcondition `r1_inv(ts[k]),` |

The second failure is R6's induction, which uses the same invariant.

### A fact about every entry of a lossy channel

**R4 · `forall|k: int| 0 <= k < q.len() ==> P(q[k])`** in the **context** survives what a lossy
FIFO channel does to `q`, with no help: `q.push(x)` when `P(x)` holds (Send), `q.remove(i)` (an
entry lost at index `i`: DropFwd, DropBack) and `q.drop_first()` (the head taken off: Recv,
RecvAck). The verifier knows where each entry came from (`q.remove(i)[k]` is `q[k]` below `i`
and `q[k + 1]` from `i` on), so the fact fires at the old index. What it cannot do is invent the
fact: it must already be known, in the exercise as a conjunct of `inv`. Put `#[trigger]` on
`q[k]`, the term that appears whenever an entry is used. Placeholders: `belt: Seq<Jar>`,
`jar_ok(j, made, base)`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|k: int\| 0 <= k < belt.len() ==> jar_ok(#[trigger] belt[k], made, base),` | ✗ postcondition `jar_ok(#[trigger] belt.push(j)[k], made, base)` · ✗ postcondition `belt.remove(i)[k]` · ✘ `old(belt).push(old(j)).index(k).lot < old(made).len()` |
| probe `assert(jar_ok(belt.drop_first()[0], made, base));` | ✗ unknown |

The probe fails although every jar is ok: `belt` may have one entry, and then
`belt.drop_first()[0]` is no entry at all. The forall facts carry their index bounds.

### A wrapped number names one position

**R5 · a bound in the `requires`** changes the **context**. A stamp that wraps
(`stamp(base, n) = (base + n) % 100`) repeats: `stamp(base, 3) == stamp(base, 103)`, so equal
stamps alone say nothing about equal numbers. With both numbers in `0..99`, they differ by less
than 100, and then equal stamps mean equal numbers. The verifier proves that from the bounds by
itself (`%` by a literal is linear arithmetic); drop a bound and it fails. In the exercise the
modulus is `2^24` and the bound is the lifetime bound on `posted`. Placeholders: `base`, `m`,
`n: int`.

| Experiment | Verifier |
|---|---|
| off R5 `0 <= m < 100,` | ✗ postcondition `m == n,` |
| probe `assert(stamp(base, 3) == stamp(base, 103));` | ✓ known |

**W2 · R4 + R5:** the packer at the end of the belt takes the head jar only if its stamp is the
stamp of the lot it wants next. Every jar is stamped with its own lot (R4's fact), and fewer
than 100 lots were made (R5's bound), so the head is that lot and holds what that lot was filled
with. This is Recv in the exercise: once `inv` has the packet conjunct and the lifetime bound,
"the head's PSN is `psn_add(isn, epsn)`" gives "the head is WRITE `epsn`" with no proof.

| Experiment | Verifier |
|---|---|
| off W2 `made.len() < 100,` | ✗ postcondition `belt[0].fill == made[want],` · ✗ postcondition `belt[0].lot == want,` · ✘ `old(belt).index(0).lot == old(want)` |
| off W2 `forall\|k: int\| 0 <= k < belt.len() ==> jar_ok(#[trigger] belt[k], made, base),` | ✗ postcondition `belt[0].fill == made[want],` · ✗ postcondition `belt[0].lot == want,` · ✘ `old(belt).index(0).fill == old(made).index(old(want))` |

## Part 2 · `behavior_safe` and the milestones

Statement: every state of every behavior is safe. The milestones are `inv`'s three obligations
(`init_inv`, `step_preserves` with its Recv case `recv_preserves`, `inv_safe`) and the
induction `inv_at`.

### Prefixes inside the invariant

**R2 · `assert(s.take(n + 1) =~= s.take(n).push(s[n]));`** changes the **context**. A prefix that
grows by one entry is the shorter prefix with `s[n]` pushed. When that equation sits inside a
spec fn (`prefix_of` in the guide, `inv` in the exercise), the verifier does not compare the two
sequences by itself. `=~=` makes it compare them entry by entry (extensionality), and afterwards
it knows they are equal. The empty prefix needs the same: `s.take(0) =~= Seq::empty()`. A bare
`==` between two sequences at the top of an `assert` or `ensures` is compared entry by entry
automatically (the probe), which is why the step is needed only inside a spec fn. Placeholders:
`songs`, `played: Seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert(songs.take(played.len() as int + 1) == played.push(songs[played.len() as int]));` | ✓ known |
| off R2 `assert(songs.take(0) =~= Seq::<int>::empty());` | ✗ postcondition `prefix_of(Seq::<int>::empty(), songs),` · ✘ `empty() == old(songs).subrange(0, empty().len())` |
| off R2 `assert(songs.take(played.len() as int + 1) =~= played.push(songs[played.len() as int]));` | ✗ postcondition `prefix_of(played.push(songs[played.len() as int]), songs),` |

**R3 · `assert(s.push(x).take(n) =~= s.take(n));`** changes the **context**: a push at the end
leaves every prefix of length `n <= s.len()` as it was. Again only `=~=` makes the verifier
compare entry by entry. In the exercise Post pushes onto `posted`, and the prefix that
`delivered` must equal is unchanged. Placeholders: `songs`, `played: Seq<int>`, `x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(songs.push(x)[played.len() as int] == x);` | ✗ unknown |
| off R3 `assert(songs.push(x).take(played.len() as int) =~= songs.take(played.len() as int));` | ✗ postcondition `prefix_of(played, songs.push(x)),` · ✘ `old(played) == old(songs).push(old(x)).subrange(0, old(played).len())` |

The probe fails because `played` may be shorter than `songs`: the entry at `played.len()` of
the longer list is `x` only when `played.len() == songs.len()`.

**W1 · R2 + R3 inside a `match` on the step:** the jukebox's step lemma. Each arm proves the
invariant for its own kind of step, and an arm binds the step's parameter (`x` in `Queue(x)`)
for the lemma it calls. Queue pushes onto `songs` (R3); Play pushes the next song onto `played`
(R2). This is `step_preserves`: Post is the Queue case, Recv calls its own milestone, and the
other five arms are empty.

| Experiment | Verifier |
|---|---|
| off W1 `r3_push_keeps_prefix(p.songs, p.played, x);` | ✗ postcondition `box_inv(p2),` · ✘ `old(p2).played == old(p2).songs.subrange(0, old(p2).played.len())` |
| off W1 `r2_take_grows(p.songs, p.played);` | ✗ postcondition `box_inv(p2),` · ✘ `old(p2).played == old(p2).songs.subrange(0, old(p2).played.len())` |

### Induction over a behavior

**R6 · a recursive `proof fn` with `decreases k`** is an induction on `k`. The call at `k - 1`
is the induction hypothesis: it changes the **context**, and afterwards the invariant at
`ts[k - 1]` is known. With the step from `ts[k - 1]` to `ts[k]` (here the run's forall, named by
an assert; in the exercise the call to `step_preserves`) the verifier gets the invariant at
`ts[k]`. `decreases k` makes the recursion terminate. Placeholders: `ts: Seq<Tank>`, `k: int`.

| Experiment | Verifier |
|---|---|
| off R6 `r6_inv_at(ts, k - 1);` | ✗ postcondition `r1_inv(ts[k]),` · ✘ `old(ts).index(old(k)).inflow >= 0` |

Without the assert that names the step, this experiment runs out of resources instead.

**W3 · R6 + R2 + W1 + M192's `assert forall`:** every state of a jukebox run satisfies the
invariant. Here the base case needs a step too: at `k == 0` both lists are empty, and "`played`
is `songs.take(0)`" takes R2's `=~=` (in the exercise: the call to `init_inv`, whose body is
that assert). For `k > 0`: the call at `k - 1`, then the step lemma for `moves[k - 1]`.
`w3_run_in_order` then calls the induction at every `k` inside an `assert forall`; that is
`behavior_safe`. `inv_safe` needs no call there: the verifier unfolds `inv` by itself.

| Experiment | Verifier |
|---|---|
| off W3 `assert(ps[0].songs.take(0) =~= ps[0].played);` | ✗ postcondition `box_inv(ps[k]),` · ✘ `old(ps).index(old(k)).played == old(ps).index(old(k)).songs.subrange(0, old(ps).index(old(k)).played.len())` |
| off W3 `w3_inv_at(ps, moves, k - 1);` | ✗ precondition `w1_step_keeps(ps[k - 1], ps[k], moves[k - 1]);` · ✘ `box_inv(tmp%)` |
| off W3 `w1_step_keeps(ps[k - 1], ps[k], moves[k - 1]);` | ✗ postcondition `box_inv(ps[k]),` · ✘ `old(ps).index(old(k)).played.len() <= old(ps).index(old(k)).songs.len()` |
| off W3 `assert forall\|k: int\| 0 <= k < ps.len() implies box_inv(#[trigger] ps[k]) by { w3_inv_at(ps, moves, k); }` | ✗ postcondition `forall\|k: int\| 0 <= k < ps.len() ==> box_inv(#[trigger] ps[k]),` |

## Traps

- **Safety is not an invariant.** With `inv = safety(st)`, `recv_preserves` and
  `step_preserves` fail. Each failure points at a state no behavior reaches; add the fact that
  rules it out (R1) instead of fighting the proof.
- **Recv compares PSNs, not WRITE numbers.** `psn_add` wraps at `2^24`, so a matching PSN names
  WRITE `epsn` only while every number in play is below `2^24`. The frozen Post guard keeps
  `posted` short, but `inv` has to say so (the lifetime bound, R5), or the head of `fwd` could be
  a different WRITE with the same PSN.
- **An equation about `posted.take(epsn)` needs a bound on `epsn` beside it.** `take` past the
  end of a sequence says nothing useful, and `inv_safe` then cannot get `safety`'s first line.
- **A packet's `num` must name a WRITE that was posted.** Otherwise a Post could change the
  entry `posted[num]` that the packet's data is compared with.
- **Equations inside `inv` need `=~=`.** A top-level `==` between sequences in an `assert` is
  compared entry by entry automatically; the same equation inside a spec fn is not (R2, R3).
  Verus prints `s.take(n)` as `s.subrange(0, n)` in the trees.
- **The base case of the induction is not free here.** `init` says `delivered` is empty, and
  `inv` wants it to equal `posted.take(0)`: call `init_inv` at `k == 0` (W3).
- **Losing and taking packets needs nothing.** A forall over a channel's entries survives
  `remove(i)` and `drop_first()` by itself (R4); do not write shifted-index proofs for them.
- **`una` and the ACKs.** RecvAck can set `una` to any ACK that reaches the head of `back`, so
  whatever bound keeps `una` behind what was placed must hold for every ACK in `back` too. Recv's
  new ACK is its new `epsn` (`epsn + 1` after placing).
- **The trees are long.** `./check verus H121` can cut off the top of one, and lists an earlier
  error without its tree; run `./check -v verus H121` to see every `✘`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| find a missing `inv` conjunct | read the `✘` of a failing `ensures inv(st2)`; add the fact that rules out the bad old state | R1 |
| a fact about every entry of a channel | `forall\|i: int\| 0 <= i < q.len() ==> P(#[trigger] q[i])` in `inv`; push, remove, drop_first keep it alone | R4 |
| equal wrapped numbers mean equal numbers | both numbers bounded below the modulus (`0 <= m < 100`) | R5 |
| a prefix grows by one entry | `assert(s.take(n + 1) =~= s.take(n).push(s[n]));` | R2 |
| the empty prefix | `assert(s.take(0) =~= Seq::<int>::empty());` | R2 |
| a push at the end keeps a prefix | `assert(s.push(x).take(n) =~= s.take(n));` | R3 |
| one lemma per kind of step | `match step { Step::A(x) => lemma_a(st, st2, x), …, _ => {} }` | W1 |
| the head of a lossy channel is the expected entry | `inv` holds the per-entry fact and the bound; nothing to write | W2 |
| the invariant at every state of a behavior | `proof fn inv_at(…, k) decreases k { if k == 0 { init_inv(bh[0]); } else { inv_at(…, k - 1); step_preserves(…); } }` | R6, W3 |
| a property at every state | `assert forall\|k\| 0 <= k < bh.len() implies P(#[trigger] bh[k]) by { inv_at(…, k); }` | W3 |
| PSN of WRITE `k` | `psn_add(isn, k) == (isn + k) % 0x100_0000` | model |
