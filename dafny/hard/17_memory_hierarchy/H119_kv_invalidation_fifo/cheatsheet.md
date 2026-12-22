# H119 · Invalidation protocol over FIFO channels: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the predicate or lemma whose name
starts with **Rn** there, or the one named here (R1 is `AllMoving` with `R1_lanes`; R4 is the two
lines of `PackOk` with `R4_step`). Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M202: an inductive invariant over the messages in flight, written line by line from
the step that fails, and a witness run with stepping-stone asserts (its R4, R5 and W2); M197's
run lemma: an induction over a sequence of ops, stated for every related state, with
`{:induction false}` and `decreases |ops|`; and Dafny basics: lemmas, datatypes and update
`d.(f := v)`, `match`, sets, sequences and slices. **New here:** a protocol over two kinds of
channel at once (a FIFO sequence per client, a set back to the server); position facts in a
FIFO queue (`x in q`, the last element, a slice without it); a broadcast written as a sequence
comprehension; an invariant whose lines are kept only with each other's help across both
channels; a `forall` over clients whose binder needs its subset type; locating the op that
breaks a line with an empty `match`; and a witness for an `exists` inside a predicate.

**Symbols.** In **server-driven client caching** the server that owns the data also tracks which
clients keep a copy, and a write must **invalidate** those copies before it commits, or a client
goes on reading the old value. Google's Chubby works this way: its master holds a modification
back until every client cache that may hold the data has acknowledged an invalidation (or let its
lease run out; there are no leases here). AFS callbacks also track holders. Here the server owns
one key. It sends the
value to a client that asks (a **fill**) and remembers it as a **holder**. A write sends every
holder an invalidation (`Inval`) and waits for each one's acknowledgement (`Ack`) before the new
value **commits**. A client may also drop its copy silently (**evict**) and stays a holder: the
server does not know.

| Name | Meaning |
|---|---|
| `Client` | an int `0..2` (3 clients); `NC = 3` |
| `Msg` = `Reply(v)` \| `Inval` | server to client: the value `v`, or "drop your copy" |
| `CMsg` = `FillReq(c)` \| `Ack(c)` | client `c` to server: "send me the value", or "I have dropped it" |
| `PW(v, waiting)` | a write in progress: new value `v`, and the clients whose `Ack` it still waits for |
| `Sys(value, holders, pend, cache, toC, toS)` | the committed value; the clients sent the current value since the last write (one sent an older value may still hold it until that write's `Inval` arrives); the write in progress (`None` or `Some(PW(…))`); `cache[c]`, client `c`'s copy (`None`: no copy); `toC[c]`, the FIFO queue to client `c`, oldest first; `toS`, the set of client messages in flight |
| `WF(s)` | one cache entry and one queue per client: `\|s.cache\| == NC && \|s.toC\| == NC` |
| `Enabled(s, op)`, `Next(s, op)`, `Out(s, op)` | when an op may run; the next state; what it returns (`Some(cache[c].val)` for a `Read`) |
| `Runs(s, ops)`, `After(s, ops)` | every op of `ops` is enabled where it runs; the state at the end |
| `EnabledNF`, `NextNF`, `RunsNF`, `AfterNF` | the same over a channel that delivers the **newest** message first: a client receives the LAST message of its queue |
| `Stale(s)` | some client caches a value different from the committed one |
| start state | `Sys(v, {}, None, [None, None, None], [[], [], []], {})`: committed value `v`, nothing cached, queued, pending or held |

| Op | Enabled when | Step (`Next`) |
|---|---|---|
| `Read(c)` | `cache[c]` is `Some` | nothing changes; returns `cache[c].val` |
| `Miss(c)` | `cache[c]` is `None` and no `FillReq(c)` in flight | adds `FillReq(c)` to `toS` |
| `Fill(c)` | `FillReq(c)` in `toS`, no write pending | removes it; `holders + {c}`; appends `Reply(value)` to `toC[c]` |
| `RecvReply(c)` | the head of `toC[c]` is a `Reply` | `cache[c] := Some(its v)`; drops the head |
| `RecvInval(c)` | the head of `toC[c]` is `Inval` | `cache[c] := None`; drops the head; adds `Ack(c)` |
| `Evict(c)` | `cache[c]` is `Some` | `cache[c] := None` (still a holder) |
| `Write(v)` | no write pending | `pend := Some(PW(v, holders))`; appends `Inval` to the queue of every holder; `holders := {}` |
| `RecvAck(c)` | `Ack(c)` in `toS`, a write pending | removes it; removes `c` from `waiting` |
| `Commit` | a write pending with `waiting == {}` | `value := v`; `pend := None` |

Why FIFO matters: `Write` queues its `Inval` **behind** a `Reply` already on its way. Delivered in
order, the `Reply` installs the old value and the `Inval` then removes it before the commit. If the
`Inval` overtakes the `Reply` (the NF variant), the client acknowledges first, the write commits,
and the old `Reply` arrives afterwards and stays: `NoFifoIsStale`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H119` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, with related locations "this is the postcondition that could not be proved" (`ensures Inv(Next(s, op))`) and "this proposition could not be proved" (a line of `Inv`) | that **line** of `Inv` fails after some enabled step. The line named is the one that breaks, often not the one that is missing | ask which op breaks it (an empty `match op`, R4) and what that op needs to know; add the line that says it |
| the same error at `case Commit =>` (with the `match`) | that op breaks the line | the same |
| a postcondition could not be proved on this return path, at `InvSafe`'s ensures | `Inv` does not say a cached copy holds the committed value | the cached-value line |
| index out of range, on a line of `Inv` | a `forall c ::` with no type: `s.toC[c]` made `c` an `int` | `forall c: Client ::` (R1) |
| value does not satisfy the subset constraints of 'Client', at `Ack(c)` | the same untyped binder, passed to a constructor whose field is a `Client` | `forall c: Client ::` (R1) |
| cannot prove termination; try supplying a decreases clause | a run lemma's recursive call with the default measure (the state first) | `decreases \|ops\|` (R5) |
| a precondition for this call could not be proved (related location: a line of `Inv`) | the caller does not know `Inv` of the state it passes | the call that gives it: `InvRun` before `InvSafe`, `InvStep` before the recursive call |
| assertion might not hold, at a stepping stone (related location: `RunsNF`'s body) | the verifier cannot unfold the run that far from what it knows | a stepping stone one step further on (closer to the end of the run) |
| function precondition could not be proved, at an `AfterNF(…)` | `AfterNF` requires `RunsNF` at that suffix, not yet known | assert `RunsNF` at that suffix first |
| Verification out of resource / timed out | one assert asks for too many unfoldings at once | break the run into stepping stones; keep the `NextNF` chain (Traps) |

---

## Part 1 · `Inv`

Statement: yours. A predicate that holds at every start state, is kept by every enabled step and
gives `InvSafe`. The SKELETON lists five roles, nine lines in the solution. Each line is about
one client and both its channels: what may be queued to it, what it may have sent back, and what
it may cache.

### Quantifying over clients

**R1 · a binder typed by a subset type, `forall k: Lane :: … belts[k] …`,** changes the **goal**:
`k` is known to lie in `0 .. NL - 1`, so `belts[k]` is in range once `|belts| == NL` is known (the
exercise's `WF`, which `Inv` requires). A binder with no type gets its type from its uses. An
index makes it an `int`, and `belts[k]` is then out of range; a use as a constructor argument
whose field is a `Lane` then fails with "value does not satisfy the subset constraints of
'Lane'". Placeholders: `belts: seq<seq<Item>>` with `|belts| == NL`, `back: set<Slip>`,
`AllMoving(belts)`: every belt is non-empty.

| Experiment | Verifier |
|---|---|
| off R1 `requires \|belts\| == NL` | ✗ index `forall k: Lane :: \|belts[k]\| > 0` |
| probe `assert \|belts[2]\| > 0;` | ✓ known |
| probe `assert forall k :: k >= 0 ==> \|belts[k]\| > 0;` | ✗ assertion `assert forall k :: k >= 0 ==> \|belts[k]\| > 0;` · ✗ index `assert forall k :: k >= 0 ==> \|belts[k]\| > 0;` |
| probe `assert forall k :: Slip(k) in back ==> \|belts[k]\| > 0;` | ✗ unknown (the error is "value does not satisfy the subset constraints of 'Lane'") |
| probe `assert forall k: Lane :: Slip(k) in back ==> \|belts[k]\| > 0;` | ✓ known |

In the exercise, type every client binder: `forall c: Client ::`. A binder for a value carried
inside a message needs no type, like `w` in `forall k: Lane, w :: Box(w) in belts[k] ==> …`.

### Positions in a FIFO queue

**R2 · positions in a FIFO sequence** change the **context** with no step. After `q + [x]`, `x` is
the last element and the old elements keep their places. `q[1..]` drops the first element (the
one a client receives) and shifts the rest down by one. `x in q` says `x` is somewhere in `q`, and
`x !in q[..|q| - 1]` says it is not before the last place. Together they are a position fact,
"`x` occurs once, as the last element": `StopLast` in the guide, the exercise's Inval line. It
survives receiving the head, and sending a `Stop` onto a belt with none, with no step. Appending
anything after a `Stop` breaks it (the last probe), which is why the exercise's `Fill` must not
run while an `Inval` may be queued. Placeholders: `q: seq<Item>` non-empty, `w: int`.

| Experiment | Verifier |
|---|---|
| off R2 `requires StopLast(q)` | ✗ postcondition `ensures StopLast(q[1..])` |
| probe `assert (q + [Stop])[\|q\|] == Stop;` | ✓ known |
| probe `assert Stop in q ==> q[\|q\| - 1] == Stop;` | ✓ known |
| probe `assert q[0] == Stop ==> q == [Stop];` | ✓ known |
| probe `assert StopLast(q + [Box(w)]);` | ✗ unknown |

The third probe is the exercise's `RecvInval`: an `Inval` at the head that is also the last
message leaves an empty queue behind it.

### A broadcast

**R3 · `seq(n, i requires 0 <= i < n => e)`** (a sequence comprehension) changes the **context**:
its length is `n` and element `i` is `e` at `i`, for every `i`, with no step. The lambda body is
checked on its own, so an index `belts[i]` inside it needs the lambda's `requires`. The
exercise's `Write` is written this way: one step appends an `Inval` to the queue of every
holder. Placeholders: `belts` with `|belts| == NL`, `S: set<Lane>`.

| Experiment | Verifier |
|---|---|
| off R3 `requires 0 <= i < NL` | ✗ index `=> if i in S then belts[i] + [Stop] else belts[i]);` |
| probe `assert \|t\| == NL;` | ✓ known |
| probe `assert forall k: Lane :: k in S ==> t[k] == belts[k] + [Stop];` | ✓ known |
| probe `assert forall k: Lane :: k !in S ==> t[k] == belts[k];` | ✓ known |

### Worked combination

**W1 · R1 + R3 + R2: a broadcast keeps a position fact on every queue.** After the broadcast,
`StopLast` holds on every belt (a `forall` over `Lane`): a belt in `S` had no `Stop` before (R2),
and the others are unchanged (R3). Without "a belt in `S` had no `Stop`", a second `Stop` could
land behind the first. In the exercise, that fact for `Write` comes from the Inval line "a write
is pending" (no write is pending when `Write` runs).

| Experiment | Verifier |
|---|---|
| off W1 `requires forall k: Lane :: k in S ==> Stop !in belts[k]` | ✗ postcondition `forall k: Lane :: StopLast(t[k])` |

## Part 2 · `InvStep` (milestone)

Statement: every enabled step keeps `Inv`. With a complete `Inv` the body stays empty: the
verifier unfolds `Next` and `Inv` for each op by itself. The work is in `Inv`; this lemma is where
its missing lines show up.

**R4 · an invariant line about a position, kept with the help of another line,** changes the
**context** of the step lemma. `PackOk` has three lines. `TakeStop` keeps "shut means empty" only
because `StopLast` says nothing is behind the `Stop`; `TakeBox` keeps "never late" only because
"shut means empty" says a shut packer has no box to take. The error's related location is the line
that **breaks**, not the line that is missing. The step lemma's body is a `match` with one empty
case per act: the verifier needs nothing in the cases, but an error is then reported at the case
of the act that breaks the line, not at the opening brace. Placeholders: a `Packer(belt, shut,
late)`, acts `Load(w)`, `Close`, `TakeBox`, `TakeStop`.

| Experiment | Verifier |
|---|---|
| off R4 `&& StopLast(p.belt)` | ✗ postcondition `case TakeStop =>` |
| off R4 `&& (p.shut ==> p.belt == [])` | ✗ postcondition `case TakeBox =>` |

The first row's related location is the `shut` line, the second's the `late` line. In the
exercise: without the Ack line "no Inval queued to `c`", the error's related location is the
Inval line "a write is pending and `c` is waiting", at `case RecvAck(c) =>` once the `match` is
written. Without role 5 ("a pending write has no holders"), two errors at `case Commit =>`,
related locations the two value lines: `Commit` changes the value, and a copy covered only by its
client being a holder is still there.

## Part 3 · `InvSafe` (milestone)

Statement: under `Inv`, a `Read` returns the committed value. It is the cached-value line of `Inv`;
the body stays empty.

## Part 4 · `InvRun` (milestone)

Statement: `Inv` at the start of a run gives `Inv` at its end, for **every** state with `Inv`. An
induction from the start states alone fails: after the first op the state is no longer a start
state.

**R5 · a run lemma with `{:induction false}` and `decreases |acts|`** changes the **goal list**:
the recursive call on the rest of the run is the induction hypothesis you write, and
`decreases |acts|` is its termination measure (the default measure starts with the packer, which
a step does not make smaller). The step lemma (R4) gives the invariant at the next packer, which
the recursive call requires. Placeholders: a packer `p` with `PackOk(p)`, a run `acts` with
`Ok(p, acts)`.

| Experiment | Verifier |
|---|---|
| off R5 `decreases \|acts\|` | ✗ termination `R5_run(Do(p, acts[0]), acts[1..]);` |
| off R5 `R5_run(Do(p, acts[0]), acts[1..]);` | ✗ postcondition `&& StopLast(p.belt)` · ✗ postcondition `&& (p.shut ==> p.belt == [])` · ✗ postcondition `&& !p.late` |

### Worked combination

**W2 · R4 + R5: the invariant at the end of every run from the start, and its consequence.**
`R5_run` is stated for every packer with `PackOk`; the empty open belt is one of them, with no
step, and "never late" is a line of `PackOk`.

| Experiment | Verifier |
|---|---|
| off W2 `R5_run(Packer([], false, false), acts);` | ✗ postcondition `ensures !End(Packer([], false, false), acts).late` |

## Part 5 · `ReadsAreCurrent`

Statement (frozen): in every state a run reaches from a start state, a `Read` returns the committed
value. As W2: `InvRun` at the start state (whose `Inv` needs no step), then `InvSafe` at the end
state when the `Read` is enabled. With a complete `Inv` the `InvSafe` call is redundant: the
verifier reads `Inv`'s body.

## Part 6 · `NoFifoIsStale`

Statement (frozen): over the newest-first channel, some run from a start state ends `Stale`. The
run, the states and the stepping stones are M202's W2 with seven ops. One thing is new: `Stale` is
itself an `exists` (over clients), and it needs its own witness.

**R6 · a witness for an `exists` inside a predicate** changes the **context**. `SomeEmpty(t)` is an
`exists` over lanes, and the verifier never invents the lane. Assert the body at a concrete lane,
so that the term `t[k]` is in the proof, and the `exists` follows. In the exercise the outer
`exists ops` gets its witness from the stepping stones that mention `ops`; the inner one needs an
assert about client 0's cache at the last state. Placeholders: `belts` with lane `k` empty and
`k !in S`, `t` the broadcast of R3.

| Experiment | Verifier |
|---|---|
| probe `assert SomeEmpty(t);` | ✗ unknown |
| off R6 `assert t[k] == [];` | ✗ postcondition `ensures SomeEmpty(seq(NL, i requires 0 <= i < NL =>` |

## Traps

- **`Inval`, not `Inv`.** The invalidation message is `Inval`, because `Inv` is the invariant. The
  committed value is the field `value`, because `val` is `Option`'s field (`cache[c].val`).
- **Type the client binder.** As in R1's probes (`forall k :: … belts[k] …` out of range,
  `forall k :: Slip(k) in back ==> …` outside `Lane`): in the exercise an untyped binder on the
  cached-value line gives "index out of range" on that line (and two errors that follow from it),
  and on the Ack line "no Inval queued to `c`" it gives "value does not satisfy the subset
  constraints of 'Client'" at `Ack(c)`. The other Ack line verifies untyped, because `c in` the
  waiting set types `c`. Write `forall c: Client ::` on every one (R1).
- **"Last" is not "once".** The Inval line written as "if an `Inval` is queued, the last message is
  `Inval`" allows two `Inval`s in one queue: one error in `InvStep`, related location the Ack line
  "no Inval queued to `c`" (after `RecvInval` the second one is still there, next to the `Ack`).
  Say the `Inval` is not before the last place, as the guide's `StopLast` does (R2).
- **The error names the line that breaks.** Without role 5 the errors point at the two value lines,
  which are right; the missing line is about holders. Ask what the op in the error's case does
  (R4).
- **Find the op with an empty `match`.** In `InvStep`, `match op { case Read(c) => … case Commit =>
  }` with empty cases verifies exactly when the empty body does, and moves each error to its op's
  case. Measured: without the Ack "no Inval" line the error moves to `case RecvAck(c) =>`; without
  the position line, two errors at `case RecvInval(c) =>`.
- **`{:induction false}` on `InvRun`.** Without it, Dafny's own induction proves `InvRun` with an
  empty body (measured). That is still a proof, but the induction is then not yours; keep it on
  any run lemma you add, with `decreases |ops|`.
- **State `InvRun` for every state with `Inv`,** not for start states (Part 4).
- **The witness run: keep the `NextNF` chain.** Written-out states (`s2 := Sys(v, {0}, None, …)`
  with one `assert NextNF(s1, ops[1]) == s2;` per step) give two errors, "assertion might not
  hold", at the `Fill` and `Write` steps: nested sequences need a stepping stone per queue first
  (`assert NextNF(s1, ops[1]).toC[0] == [Reply(v)];`). The chain `var s2 := NextNF(s1, ops[1]);`
  needs none. Asking for the whole run in one assert (`RunsNF(s0, ops)` and `AfterNF(s0, ops)`
  only) gives "assertion might not hold" on both.
- **Write a DIFFERENT value.** `Write(v)` with the committed value leaves nothing stale; the run is
  legal and `Stale` fails at the end.
- **Milestones are optional.** They fit an `Inv` written as in the SKELETON. If yours differs,
  change or delete them; only `ReadsAreCurrent` and `NoFifoIsStale` are frozen.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: a missing line of `Inv`, a missing stepping stone, or a missing witness.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about every client | `forall c: Client :: … s.toC[c] …` (typed: `c` indexes a sequence) | R1 |
| a value carried by a message | `forall k: Lane, w :: Box(w) in belts[k] ==> …` (`w` untyped) | R1 |
| "occurs once, as the last element" | `Stop in q ==> Stop !in q[..\|q\| - 1]` (`StopLast`) | R2 |
| what sending and receiving do to a queue | `q + [x]`: `x` last; `q[1..]`: drop the head; both known with no step | R2 |
| send to several queues in one step | `seq(NC, i requires 0 <= i < NC => if i in S then q[i] + [x] else q[i])` | R3 |
| a line that only keeps another line | find it from the failing step; the error names the line that breaks | R4 |
| see which op breaks a line | `match op { case Read(c) => … case Commit => }`, every case empty | R4 |
| an invariant at the end of every run | `lemma {:induction false} R5_run(p, acts) … decreases \|acts\|`, body: the step lemma at the first act, then the recursive call on the rest | R5 |
| from the start state to the end of a run | call the run lemma at the start state, then the safety lemma at the end | W2 |
| an `exists` over runs | name `ops` and the states; `RunsNF` then `AfterNF` at each suffix from the end back (M202 W2) | |
| an `exists` inside a predicate | `assert t[k] == [];` for `SomeEmpty(t)`: the body at a concrete lane | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
