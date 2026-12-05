# M211 · Duplicate atomics are replayed, not re-executed: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes, `match` and update syntax
`d.(f := v)`, sequences and slices `s[..k]`, maps, multisets, `exists` and `forall`.
**New here:** a protocol as a state machine with step labels (`Step`, `NextStep`, `Next`), a
channel as a multiset, writing an inductive invariant yourself for the frozen triple
(`Init ==> Inv`, `Inv && Next ==> Inv'`, `Inv ==> Safe`), invariant conjuncts over a multiset and
over a map, naming the step label with `:|`, and a trace that witnesses a bad run.

**The domain in one paragraph.** An RDMA FETCH_ADD is a one-sided atomic: the requester asks the
remote NIC (the responder) to add a value to an 8-byte word in its memory and send back the
value the word had before (the original value). On an InfiniBand RC (reliable connected) queue
pair every request carries a PSN (packet sequence number), and the responder keeps the expected
PSN `e`. A lost response makes the requester retransmit, so the responder can receive the same
request twice. A WRITE is idempotent, so re-executing it does no harm; a FETCH_ADD is not: running
it twice adds twice. So the responder saves each atomic's result (the "atomic response
resources" of the IB spec) and answers a duplicate (PSN below `e`) from the saved result without
touching memory again. The exercise models RC only, one word, FETCH_ADD only, unbounded PSNs, a
responder that saves every result, an unbounded word (no 2^64 wrap), and both QPs staying in
RTS. The QP state machine around it is not part of this model: states RESET, INIT, RTR (ready to
receive), RTS (ready to send) and ERR (error), with SQD (send queue drain) and SQE (send queue
error) omitted; ModifyQP, the verb that changes the state, has seven edges (RESET->INIT,
INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET, any->ERR); PostSend (post a send work
request) is legal only in RTS and PostRecv (post a receive buffer) in INIT, RTR or RTS. NAKs,
CMP_SWAP, memory windows, zero-length requests and posts in ERR being flushed are not modeled
either.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M211` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures`, then the part of a predicate that fails) | at that point the context does not imply the `ensures`; the last related location is the conjunct that is not known | an invariant conjunct, a lemma call or an `assert` that supplies the missing fact |
| a precondition for this call could not be proved (+ related location: the `requires`) | a lemma is called where its `requires` is not known | a conjunct of the invariant that gives it, or call it only in the case where it holds |
| assertion might not hold (+ related locations inside a step predicate) | the asserted step does not lead from the first state to the second; the related location is the part that differs | write the second state as that step really leaves it |
| upper bound below lower bound or above length of sequence | a slice `s[..p]` with `p <= \|s\|` not known | state a bound on `p` first, in the same conjunct |
| element might not be in domain | a map lookup `m[k]` where `k in m` is not known | guard it: `k in m ==> … m[k] …` |
| Warning: Could not find a trigger for this quantifier | a `forall` whose body has no term to trigger on, such as `m[j := v][k]` | name the updated map as its own variable (R2); warnings fail the checker |

---

## Part 1 · `Inv`

Statement: write the body of the ghost predicate `Inv(s)`. The frozen lemmas `InitInv`
(`Init(s) ==> Inv(s)`) and `InvSafe` (`Inv(s) ==> Safe(s)`) have empty bodies, so your `Inv` must
give both with no proof, and `InvStep` (Part 2) must show every step keeps it. `Safe` alone is not
enough: a state can be safe and still hold a request with the wrong operand, or a cache entry
with the wrong value, and the next Deliver then breaks `Safe`. Each conjunct of `Inv` is a fact
that a step reads and `Safe` does not give.

### Facts about everything in flight

**R1 · `forall n :: n in m ==> P(n)` over a multiset** changes the **context**: every element of
the multiset, each copy alike, satisfies `P`. After `m + multiset{x}` the verifier knows the
elements are those of `m` and `x`; after `m - multiset{x}`, that every element was already in
`m`. So the fact is kept by adding an `x` that satisfies `P` (a Send) and by removing anything
(a Drop, a Deliver), with no proof steps. Placeholders: the board `b` and its tray
`b.tray: multiset<Note>`, the predicate `GoodNote(b, n)`, and a Post step `BAct(b, b', Post(k))`.

| Experiment | Verifier |
|---|---|
| off R1 `requires forall n :: n in b.tray ==> GoodNote(b, n)` | ✗ postcondition `ensures forall n :: n in b'.tray ==> GoodNote(b', n)` |
| probe `assert Note(k, b.pts[k]) in b'.tray;` | ✓ known |
| probe `assert forall n :: n in b'.tray && n != Note(k, b.pts[k]) ==> n in b.tray;` | ✓ known |

### Facts about a map

**R2 · `forall k :: k in m ==> P(k, m[k])` over a map** changes the **context**: every key of `m`
has a value that satisfies `P`. The guard `k in m` comes first because the lookup `m[k]` needs it.
After `m[j := v]`, `j` is a key with value `v` and every other key keeps its membership and value,
so the fact is kept by a `v` that satisfies `P` at `j`. A conjunct that needs a bound for its
value (`Sum(s.adds[..p])` needs `p <= |s.adds|`) states that bound first, inside the same
`forall`. Placeholders: `m m2: map<nat, int>` with `m2 == m[j := v]`, `P(k, x)` = `x >= k`.

| Experiment | Verifier |
|---|---|
| off R2 `requires forall k :: k in m ==> m[k] >= k` | ✗ postcondition `ensures forall k :: k in m2 ==> m2[k] >= k` |
| probe `assert j in m2 && m2[j] == v;` | ✓ known |
| probe `assert forall k :: k in m2 && k != j ==> k in m && m2[k] == m[k];` | ✓ known |

## Part 2 · `InvStep`

Statement: from `Inv(s)` and `Next(s, s')`, prove `Inv(s')`. `Next(s, s')` is
`exists st :: NextStep(s, s', st)`, and `NextStep` is a `match` on the step label, six cases.

### Naming the step

**R3 · `var a :| P(a);`** changes the **context**. From a known `exists a :: P(a)` (here `Next`
unfolds to one) it picks one such `a` and names it; afterwards `P(a)` is known and nothing else
about `a`. The name is what lets code talk about the step: branch on it (`if a.Take? && …`) or
pass it on. In the guide `a` is declared first only so that the file still resolves with the
step commented out. Placeholders: boards `b b': Board` with `BNext(b, b')`, the label `a: Act`.
In the exercise's `InvStep` the name is the general method but not strictly needed: a guard on
the state alone, `if s.e < |s.adds| { SumSnoc(s.adds, s.e); }`, also verifies, because the
verifier splits the `exists` inside `Next` by itself and the extra `Sum` fact does no harm in the
other cases. With the name the call says which step needs it.

| Experiment | Verifier |
|---|---|
| off R3 `a :\| BAct(b, b', a);` | ✗ postcondition `ensures BAct(b, b', a)` |
| probe `assert a.Post? \|\| a.Take? \|\| a.Lose?;` | ✓ known |

### Unfolding the sum one element

**R4 · `assert s[..k + 1][..k] == s[..k];`** changes the **context**. A spec function that peels
off the last element (`Best` in the guide, `Sum` in the exercise) is defined on `s[..k + 1]` from
`s[..k + 1][..k]`, and the verifier does not see by itself that this is `s[..k]`. The assert makes
it compare the two element by element (extensionality); afterwards `Best(s[..k + 1])` unfolds to
`Max(Best(s[..k]), s[k])`. The last element itself, `s[..k + 1][k] == s[k]`, is known without a
step. Put the step in a small lemma with the bound `0 <= k < |s|` in its `requires`, and call that
lemma where the unfolding is needed. Placeholders: `s: seq<int>`, `k: int`.

| Experiment | Verifier |
|---|---|
| probe `assert s[..k + 1][k] == s[k];` | ✓ known |
| off R4 `assert s[..k + 1][..k] == s[..k];` | ✗ postcondition `ensures Best(s[..k + 1]) == Max(Best(s[..k]), s[k])` |

### Worked combination

**W1 · R1 + R3 + R4:** every step keeps `BGood`: `done` is a real round count, `hi` is the best of
the rounds done, and every note on the tray tells the truth (R1). Name the step (R3). Only a
`Take` of the next round's note changes `hi`, and there `Best` must unfold one element (R4). The
unfolding lemma needs `done < |pts|`, which comes from the tray conjunct: the note taken is for
round `done` and is good. All the other cases verify with no help.

| Experiment | Verifier |
|---|---|
| off W1 `&& (forall n :: n in b.tray ==> GoodNote(b, n))` | ✗ postcondition `&& b.hi == Best(b.pts[..b.done])` · ✗ precondition `R4_unfold(b.pts, b.done);` |
| probe `assert b.done < \|b.pts\|;` | ✓ known |
| off W1 `R4_unfold(b.pts, b.done);` | ✗ postcondition `&& b.hi == Best(b.pts[..b.done])` |

The first row is the point of the tray conjunct: without it, the state still looks fine, but
the verifier cannot tell that the note taken is for a real round with the right score.

## Part 3 · `NaiveDoubleCounts`

Statement: for any operands `adds` with `adds[0] != 0` and any initial value `w0`, return a trace
`t` of the naive responder (`NaiveIsTrace(t)`: `t[0]` satisfies `Init`, and every two
consecutive states are one `NaiveNext` step apart) that starts with these `adds` and `w0` and
ends with the word at `w0 + 2 * adds[0]`, a state that breaks `Safe`.

### Supplying a step label

**R5 · `assert NextStep(s0, s1, label);`** before a `Next(s0, s1)` goal changes the **context**.
`Next` is an `exists` over step labels, and the verifier never invents a witness: it tries only
terms already in the proof. Asserting the step at a concrete label puts the term in, and the
`exists` follows. Placeholders: two literal boards, the label `Post(0)`.

| Experiment | Verifier |
|---|---|
| probe `assert BNext(Board(pts, 0, 0, multiset{}), Board(pts, 0, 0, multiset{Note(0, pts[0])}));` | ✗ unknown |
| off R5 `assert BAct(Board(pts, 0, 0, multiset{}), Board(pts, 0, 0, multiset{Note(0, pts[0])}), Post(0));` | ✗ postcondition `ensures BNext(Board(pts, 0, 0, multiset{}), Board(pts, 0, 0, multiset{Note(0, pts[0])}))` |

### Worked combination

**W2 · R5 on a whole run:** three boards in which round 0's note is posted and taken. Name the
states with `var`, the first as a constructor call and each later one as an update `b.(…)` of the
one before, written as its step leaves it (multisets as literals). Assert each step at its label
(R5), then return the states as a sequence literal: the `forall` inside `BIsTrace` is then
checked pair by pair.

| Experiment | Verifier |
|---|---|
| off W2 `assert BAct(b0, b1, Post(0));` | ✗ postcondition `ensures BIsTrace(t) && t[\|t\| - 1].done == 1` |
| off W2 `assert BAct(b1, b2, Take(n));` | ✗ postcondition `ensures BIsTrace(t) && t[\|t\| - 1].done == 1` |

The exercise's trace is the same pattern with five states and four steps: a request needs two
copies in flight before the naive responder can execute it twice.

## Traps

- **`Safe` is the conclusion, not the invariant.** `Inv := Safe(s)` fails in `InvStep`: a safe
  state may hold a request with a wrong operand or a wrong cache entry, and the next Deliver
  breaks `Safe`. Add a conjunct for each fact a step reads.
- **The cache conjunct is the lesson.** A replay answers `Resp(p, cache[p])`. Unless `Inv` says
  every saved value is `w0 + Sum(adds[..p])`, a replayed response cannot be shown correct, and the
  response line of `Safe` is the one that fails.
- **Bounds before slices and lookups.** `Sum(s.adds[..p])` needs `p <= |s.adds|`, and `s.cache[p]`
  needs `p in s.cache`, both earlier in the same conjunct. Without the bound: "upper bound below
  lower bound or above length of sequence".
- **`e <= |adds|` needs the requests conjunct.** `e` goes up only when a request with PSN `e`
  arrives, so `r.psn < |adds|` for every request in flight is what keeps `e` in range (and what
  the `Sum` unfolding lemma's `requires` needs).
- **Deliver takes a copy out of the channel.** To deliver one request twice, put two copies in
  flight first (Send it twice, or DupReq).
- **Re-execution rewrites the cache.** `Execute` saves the value it read in `cache[r.psn]` every
  time it runs, so after the naive responder re-executes request 0, `cache[0]` is
  `w0 + adds[0]`, not `w0`. A state that keeps the old cache fails its step assert.
- **No arithmetic on an update inside a `forall`.** `forall k :: k in m[j := v] ==> m[j := v][k] …`
  gives "Could not find a trigger", a warning, and warnings fail the checker. Name the updated map
  (`m2 == m[j := v]`) as R2 does.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about everything in a channel | `&& (forall r :: r in s.reqs ==> P(r))` | R1 |
| a fact about every saved entry of a map | `&& (forall p :: p in m ==> bound(p) && P(p, m[p]))` | R2 |
| name the step that `Next` says exists | `var st :\| NextStep(s, s', st);` | R3 |
| help only one kind of step | `if st.Deliver? && st.r.psn == s.e { … }` | R3, W1 |
| unfold a last-element fold one step | a lemma with `requires 0 <= k < \|a\|` and body `assert a[..k + 1][..k] == a[..k];` | R4 |
| prove `Next(s0, s1)` for given states | `assert NextStep(s0, s1, Label(x));` | R5 |
| build a trace | `var s1 := s0.(f := v);` … then `t := [s0, s1, …];` | W2 |
| try a step on the exercise | a copy of `problem.dfy`, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
