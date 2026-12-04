# H080 · Chandy-Lamport snapshot conserves money: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** H074's moves: a protocol as a ghost state machine with the obligations `InitInv`,
`InvStep` and `InvSafe`; one lemma per kind of step and the split of `Next` with
`if exists … { var … :| …; } else if …`; `InvAt` by induction on a run index; `BehaviorSafe` as a
`forall` statement with `ensures`. M127's witnesses for an `exists` invariant (`assert P(t);`,
`var x :| P(x);`). M020's sequence extensionality. **New here:** FIFO channels as sequences (a
send appends, a receive takes the head); sums over sequences, with a stepping stone for a
third level of unfolding and an append lemma proved by induction; a ghost tag on messages; the
shape of a FIFO channel as an invariant, with the position of the Marker as an `exists`
witness that moves when the channel changes; and designing the accounting equation that makes
the snapshot theorem inductive.

**Chandy-Lamport.** A snapshot records a global state of a running system without stopping it.
The initiator records its own state and sends a Marker on each outgoing channel. A node that
receives a Marker for the first time records its own state and sends the Marker on. After
recording, a node also records every message it receives on a channel until the Marker arrives
on that channel: those messages were in flight when the snapshot was cut. Because channels are
FIFO, money sent before the sender recorded arrives ahead of the Marker, and money sent after
arrives behind it. So the recorded balances plus the recorded channel contents count every unit
of money exactly once: a complete snapshot of a bank conserves money, even though no two nodes
recorded at the same moment. Here the ring has one channel into each node, so a node other
than the initiator records exactly when the Marker arrives on its only channel: on this ring
only node 0 ever records channel state (`recChan[1]` and `recChan[2]` stay 0). The FIFO order of
`chan[1]` and `chan[2]` still matters: it decides whether money reaches its node before or
after that node records.

**Symbols.** `N = 3`; a `Node` is `0`, `1` or `2`, and `Succ(i)` is the next node on the ring
(`Succ(2) == 0`). `bal[i]`: node `i`'s money. `chan[i]`: the FIFO channel into node `i`, head
first. `Money(amt, pre)`: `amt` units of money; `pre` is a ghost tag, true when the sender had
not recorded when it sent. `Marker`: the snapshot marker. `recorded[i]`, `rec[i]`: node `i` has
recorded, and the balance it recorded. `markerSeen[i]`: node `i` has received the Marker.
`recChan[i]`: the money node `i` recorded as in flight on `chan[i]`. The spec has no function
for the node before `i` (the sender on `chan[i]`): write one yourself (the solution's `Pred(i)`),
or state a per-channel conjunct by sender, over `chan[Succ(i)]`. With the node split at the end
of each step lemma (Traps), `Pred(Succ(i))` is concrete and needs no assert. `Sum(v)`: the sum of a
`seq<nat>`, peeling off the head. `InFlight(c)`: the money in the `Money` messages of `c`, also
peeling off the head. `T`: the money in `Init`. `Complete(s)`: every node has recorded and seen
the Marker. `Inv(s, T)`: your invariant.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H080` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location "this proposition could not be proved" at one conjunct of your `Inv`) | after this step, that conjunct is not known for the next state. In a step lemma it is reported at the lemma's last statement (the node split), not at the line that is missing | conservation: an `InFlightAppend` or `SumThree` call; your own sum over a channel: its append lemma; the shape conjunct: a witness (R3, R4); in `RecvMoneyStep`, at the snapshot account, with all calls present: a conjunct missing from `Inv` |
| the same at `InvSafe`'s `if Complete(s) {`, related location Safety's snapshot theorem | the snapshot account does not become `Sum(rec) + Sum(recChan) == T` | the snapshot-account conjunct; then, in `InvSafe`, a lemma that the account's in-flight part is 0 at each channel, and `SumThree` at `rec` and `recChan` |
| the same at a sum lemma (`SumThree`, `InFlightAppend`) | the unfolding or the induction is incomplete | a stepping stone (R1); the extensionality assert or the recursive call (R2) |
| assertion might not hold (+ related location at one conjunct of your marker predicate) | the position you gave for the Marker fails that conjunct; one error per failing conjunct | the Marker's new position (R3, R4) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` asks for a Marker position the context does not say exists: the facts there still allow a shape with no Marker | name the position where the facts pick the shape conjunct's Marker case: inside `if` "sender recorded, Marker not seen", or where the step's guard rules out the other cases (a Marker at the head) |
| a precondition for this call could not be proved (at `InvStep(b[k - 1], b[k], T)`, related location `requires Inv(s, T) && Next(s, s')`) | `Inv(b[k - 1])` is not known; once per conjunct of `Inv` after `WF` | the induction hypothesis: the recursive call at `k - 1` (H074's R4) |
| Verification out of resource | one lemma has too much to do at once | per-step lemmas, and a split on the node at the end of each (Traps) |

---

## Part 1 · `BehaviorSafe` and its milestones

Statement: every state of every run is safe: money is conserved, and once the snapshot is
complete it records exactly `T`. `Safety` is not inductive: a node that receives money between
recording and the Marker adds it to `recChan`, and `Safety` says nothing about which money in
flight will be counted that way. So you design `Inv`, prove `InitInv`, the step lemmas,
`InvStep` and `InvSafe`, carry `Inv` along the run (`InvAt`), and end with `Safety` at each
index. The milestones below `BehaviorSafe` are these lemmas; the SKELETON gives the order.

### Sums over the three nodes

**R1 · a stepping-stone assert** changes the **context**. On a symbolic argument the verifier
unfolds a recursive function about two levels by itself. A sum over exactly three entries needs
three, so state the innermost term with its value: mentioning it unfolds the last level. In the
guide `Stock` peels off the *last* entry; the exercise's `Sum` peels off the *head*, so its
innermost term is a different slice. Placeholders: `Stock(v)`, `v: seq<nat>` with `|v| == 3`.

| Experiment | Verifier |
|---|---|
| probe `assert Stock(v) == Stock(v[..2][..1]) + v[1] + v[2];` | ✓ known |
| off R1 `assert Stock(v[..1]) == v[0];` | ✗ postcondition `ensures Stock(v) == v[0] + v[1] + v[2]` |

The probe is the two levels the verifier unfolds by itself, down to the term
`Stock(v[..2][..1])`; the step names the innermost term and its value, which adds the third.
In the exercise, `SumThree` turns every `Sum` over the nodes into three
named terms, so a point update `bal[i := …]` or a recorded value becomes plain arithmetic.

### Money in a channel

**R2 · an append lemma for a head-first sum, by induction** changes the **context**. A send
appends to a channel, but `InFlight` peels off the head, so `InFlight(c + [m])` unfolds to the
head of `c` plus `InFlight((c + [m])[1..])`. The extensionality assert turns that tail into
`c[1..] + [m]`, and the recursive call (the induction hypothesis) gives its value.
`{:induction false}` turns off Dafny's own induction, so the call is visible. Both steps are
needed. Placeholders: `Loaves(q)`, the loaves on a belt `q: seq<Item>`; `x` the appended item.

| Experiment | Verifier |
|---|---|
| off R2 `assert (q + [x])[1..] == q[1..] + [x];` | ✗ postcondition `ensures Loaves(q + [x]) == Loaves(q) + (if x.Tray? then x.n else 0)` |
| off R2 `R2_append(q[1..], x);` | ✗ postcondition `ensures Loaves(q + [x]) == Loaves(q) + (if x.Tray? then x.n else 0)` |

In the exercise, `InFlightAppend` is R2. Any sum of your own over a channel needs the same
lemma, and `InvSafe` needs a third induction of the same shape: your sum is 0 on a channel with
nothing in it to count (the recursive call alone; no append, so no extensionality step).

### Where the Marker is

Where the shape conjunct says a channel holds the Marker, it names its position: a predicate
`P(c, k)` for "the Marker at `k`, with what may lie on each side of it", and
`exists k: nat :: P(c, k)`. Each step that changes such a channel needs a witness for the new
channel.

**R3 · `assert P(q', k);` after an append** changes the **context**. The goal is
`exists k: nat :: P(q', k)`, and the verifier never invents `k`. Appending behind the Marker (the
guide's bell) leaves it where it was: name the old `k` with `:|`, then assert the predicate of
the new sequence at the same `k`. Placeholders: `BellAt(q, k)`, the bell at `k`, trays before it
early, trays behind it late.

| Experiment | Verifier |
|---|---|
| probe `assert exists k: nat :: BellAt(q + [Tray(n, true)], k);` | ✗ unknown |
| off R3 `assert BellAt(q + [Tray(n, true)], k);` | ✗ postcondition `ensures exists k: nat :: BellAt(q + [Tray(n, true)], k)` |

**R4 · after a receive, the witness is `k - 1`.** Taking the head shifts every index down by one:
`q[1..][j]` is `q[j + 1]`. The head was a tray, so the bell was not at 0 (the first probe), and
the bell of `q[1..]` is at `k - 1`. The old `k` fails at the bell's position and at the pointwise
conjunct. Placeholders: as in R3, with `q[0].Tray?`.

| Experiment | Verifier |
|---|---|
| probe `assert k > 0;` | ✓ known |
| probe `assert BellAt(q[1..], k);` | ✗ unknown |
| off R4 `assert BellAt(q[1..], k - 1);` | ✗ postcondition `ensures exists k: nat :: BellAt(q[1..], k)` |

The predicate reads the tag **pointwise**, by index (`forall j :: … j != k ==> … late == (j > k)`).
Written with slices instead (all early in `q[..k]`, all late in `q[k + 1..]`), the exercise's `k - 1`
witness after a receive is not found (Traps).

### Worked combinations

**W1 · R1 + R2 in a per-step lemma:** loading `n` loaves from a shelf onto the belt keeps the
bakery's count, shelves plus belt plus sold. `Stock` at the shelves before and after the load
(R1), and the append lemma at the belt (R2). Each call is needed. Placeholders: `Bakery(shelf,
belt, rung, sold)`, `Load(s, s', o, n)`.

| Experiment | Verifier |
|---|---|
| off W1 `R1_three(s.shelf);` | ✗ postcondition `ensures Stock(s'.shelf) + Loaves(s'.belt) + s'.sold == total` |
| off W1 `R1_three(s'.shelf);` | ✗ postcondition `ensures Stock(s'.shelf) + Loaves(s'.belt) + s'.sold == total` |
| off W1 `R2_append(s.belt, Tray(n, s.rung));` | ✗ postcondition `ensures Stock(s'.shelf) + Loaves(s'.belt) + s'.sold == total` |

This is conservation in the exercise: every step lemma that sends calls the append lemma at the
channel that grows (a Marker too: it carries no money, but the verifier does not know
`InFlight(c + [Marker]) == InFlight(c)` without the lemma), and `SumThree` at the balances.

**W2 · R3 + R4 in per-step lemmas:** loading after the bell, selling, and putting the bell on the
belt keep "the bell is on the belt, early trays before it, late trays behind it". A bell just
appended sits at the old length `|q|`.

| Experiment | Verifier |
|---|---|
| off W2 `assert BellAt(s'.belt, k);` | ✗ postcondition `ensures exists k: nat :: BellAt(s'.belt, k)` |
| off W2 `assert BellAt(s'.belt, k - 1);` | ✗ postcondition `ensures exists k: nat :: BellAt(s'.belt, k)` |
| off W2 `assert BellAt(q + [Bell], \|q\|);` | ✗ postcondition `ensures exists k: nat :: BellAt(q + [Bell], k)` |
| probe `var k: nat :\| BellAt(q, k);` (in `W2_close`) | ✗ unknown: "cannot establish the existence of LHS values that satisfy the such-that predicate" |

When the bell itself leaves the head (`W2_bell_out`), what is left is all late trays, and the
lemma verifies with an empty body: an `exists` among the facts is used by the verifier on its
own (only an `exists` to prove needs a witness), and `q[0] == Bell` forces the bell's position
to 0. Naming the position is allowed there, because the `exists` is known, but not needed:

| Experiment | Verifier |
|---|---|
| probe `var k: nat :\| BellAt(q, k); assert k == 0;` | ✓ known |

In the exercise the same three moves appear in `TransferStep` (a recorded sender appends behind
the Marker), `RecvMoneyStep` (the head leaves) and `InitiateStep` / `RecvMarkerStep` (a Marker is
sent). The fourth case is `W2_bell_out`: in `RecvMarkerStep` the channel the Marker leaves
becomes all money sent after recording (the "Marker seen" shape), and the solution writes
nothing for it.

## Traps

- **Conservation alone is inductive; the snapshot theorem is not.** `Inv` = `WF` plus
  conservation passes every step lemma and fails `InvSafe` at the snapshot theorem. The snapshot
  account must hold at every state, not only at the end, and must say what the snapshot will
  count once it is complete.
- **Only node 0 records channel state.** Nodes 1 and 2 have one incoming channel each and record
  exactly when the Marker arrives on it, so they are never between recording and the Marker and
  their `recChan` stays 0. Your account does not need this fact: one written for any node, as
  if every node could record channel money, works.
- **Relate each node's two flags.** Without a conjunct linking `recorded[i]` and `markerSeen[i]`,
  `RecvMoneyStep` fails at the snapshot account: the verifier also considers states the protocol
  never reaches, such as a node that has seen the Marker but never recorded, and money arriving
  there breaks the account.
- **Read the tag pointwise.** A marker predicate built from slices (one tag on every message of
  `c[..k]`, the other on every message of `c[k + 1..]`) gives "assertion might not hold" at
  `RecvMoneyStep`'s `k - 1` witness, related location those slices: the slices of `c[1..]` are
  new terms, not matched with the slices of `c` the shape conjunct speaks about. A pointwise
  form like the guide's `BellAt` (`forall j :: … j != k ==> …`, the tag decided by comparing `j`
  with `k`) works with no extra step.
- **A Marker append needs the append lemmas too.** It adds 0, but `InFlight(c + [Marker])` is a new
  term the verifier does not unfold by itself.
- **Errors land at the last statement.** In a step lemma, a missing call or witness is reported at
  the lemma's last line (the node split `if i == 0 {} else if i == 1 {} else {}`), or at the
  opening brace when the lemma has no `if`; the related location names the conjunct of `Inv`.
- **Split on the node.** `if i == 0 {} else if i == 1 {} else {}` as the last statement of a step
  lemma with a node parameter makes `Succ(i)`, the updated channel and every sum concrete. The
  solution's step lemmas verify without it too, but use 2 to 3 times the resources (about 3.2M of
  the 5M limit the reference solution meets, against 1.0M to 1.4M with it).
- **`{:induction false}` on `InFlightAppend`.** Without the attribute, Dafny's automatic induction
  makes the recursive call for you: the lemma verifies with that call deleted, and R2 is never
  practiced. Keep it, and put it on your own append and zero-sum lemmas for the same reason.
- **`Inv` as `true` passes many milestones.** With the stub's `true`, `InitInv`, the four step
  lemmas, `InvStep` and `InvAt` verify with empty bodies, because every lemma about `true` does.
  An empty milestone that passes is not done until `Inv` is.
- **A `:|` needs its `exists` known at that line.** `var k: nat :| P(c, k);` works only where
  the facts pick the shape conjunct's Marker case. In `TransferStep` and `RecvMoneyStep` that
  means inside `if s.recorded[…] && !s.markerSeen[…] { … }`; at the top of `TransferStep` it gives
  "cannot establish the existence of LHS values that satisfy the such-that predicate" (and the
  witness assert after it, three "assertion might not hold", one per conjunct of `MarkerAt`). In
  `RecvMarkerStep` the head is the Marker, which rules out both all-money shapes, so a `:|` at
  the top works; no witness is needed there anyway (`W2_bell_out`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Here the missing fact is usually a lemma call, a
  witness, or a conjunct of `Inv`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a sum over exactly three entries | `lemma SumThree(v) requires \|v\| == N ensures Sum(v) == v[0] + v[1] + v[2]` with one stepping stone | R1 |
| unfold one more level | `assert F(innermost) == value;` | R1 |
| a sum over `c + [m]` for a head-first function | `{:induction false}`; `if \|c\| > 0 { assert (c + [m])[1..] == c[1..] + [m]; L(c[1..], m); }` | R2 |
| a sum that is 0 on a channel with nothing to count | induction: `if \|c\| > 0 { L(c[1..]); }` | R2 |
| "the bell at `k`, one tag before it, the other after it" (guide) | `0 <= k < \|q\| && q[k] == Bell && forall j :: 0 <= j < \|q\| && j != k ==> q[j].Tray? && q[j].late == (j > k)` | R3 |
| the Marker's position, given the shape | `var k: nat :\| P(c, k);` inside the case that gives the `exists` | R3 |
| witness after appending behind the Marker | `assert P(c + [x], k);` | R3, W2 |
| witness after the head leaves | `assert P(c[1..], k - 1);` | R4, W2 |
| witness for a Marker just sent | `assert P(c + [Marker], \|c\|);` | W2 |
| the channel the Marker just left (its head) | nothing: the `exists` in the facts and the Marker at the head give position 0 | W2 |
| name a position with `:\|` | only where the facts rule out every shape with no Marker | W2, Traps |
| conservation across a send | append lemma at the channel that grows; `SumThree` before and after | W1 |
| make a node index concrete | `if i == 0 {} else if i == 1 {} else {}` at the end of the lemma | Traps |
| `Inv` at every index, `Safety` at every index | H074's `InvAt` and `forall k \| … ensures Safety(b[k], T) { InvAt(…); InvSafe(…); }` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
