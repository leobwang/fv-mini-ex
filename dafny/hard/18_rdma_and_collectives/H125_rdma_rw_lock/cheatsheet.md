# H125 · Reader-writer lock from FETCH_ADD and CAS: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences, slices and sequence update `s[i := v]`, `exists` and `forall`, `forall`
statements; a protocol as a ghost state machine (`Init`, step labels, `NextStep`, `Next`) and
the three obligations of an inductive invariant; designing that invariant yourself (H075); the
spinlock built on one-sided CMP_SWAP (M213). **New here:** counting the clients in a given
state with a counting function that takes a predicate as a parameter; the two lemmas every
counting proof needs (how a count moves when one element changes, and "count is 0 iff no
element qualifies"), each an induction you start yourself under `{:induction false}`; a token
invariant, where a shared word equals a weighted count of local states; and the induction over
the indices of a trace.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location (the `ensures`, or the conjunct of a predicate that could not be proved). Every
row is a result the verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H125` checks
that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures`, then the conjunct) | on the path ending at the marked line (the lemma's `{`, an `if`, a `case`), what the verifier knows does not give that conjunct | the lemma call or the invariant conjunct that supplies it |
| a precondition for this call could not be proved (+ related locations: the `requires`, the conjunct) | the caller does not know the callee's `requires` there | an earlier call that gives it (the induction hypothesis in InvAt) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not establish its `ensures` for the arbitrary index | a lemma call in the body |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| a call to a ghost function is allowed only in specification contexts | code (not a lemma or a spec) calls `Count`, `Inv`, … | these exist only for the verifier: use them in lemmas and asserts |

---

## Part 1 · `Inv`

**The domain.** RDMA atomics run on the server's network card, not its CPU:
FETCH_ADD adds to an 8-byte word and returns the original value, CMP_SWAP(e, w) writes `w` only
if the word equals `e` and also returns the original. With RC (reliable connected) transport,
each queue pair (QP) executes its verbs in post order, and the card executes each atomic
indivisibly. The lock word packs two counters: bit 32 (`WBIT = 2^32`) for a writer, and the low
bits for the number of readers. A reader adds 1 and looks at what was there: a writer bit means
"undo and retry". A writer swaps 0 for `WBIT`, which succeeds only on a completely free word.
Releases subtract what was added. (Releasing the writer with an RDMA WRITE of 0, as M213's
spinlock does, would be unsafe here: it erases the +1 of every reader that is in the middle of
backing off.) Real locks need fewer than 2^32 readers for readers to make progress; safety does
not depend on that, and the model has any number N >= 1 of clients.

Statement: write the inductive invariant. `Safe` is not inductive: a state where a reader is
Reading while the word is 0 and a writer's CMP_SWAP is queued satisfies `Safe`, yet the CMP_SWAP
then succeeds and the writer is Writing two steps later. That state is unreachable, because a
reading reader's +1 is in the word, so the word is not 0.
Inv must say so: **tokens**. A client holds a token from the moment its successful "+" verb
executes until its "-" verb executes. A reader's FETCH_ADD(+1) always succeeds; a writer's
CMP_SWAP succeeds only when it finds 0 (a failed one added nothing, and no "-" verb follows it).
The word is `WBIT * (writer tokens) + (reader tokens)`. Around that
equation, Inv needs each client's local shape (what `q` and `resp` go with each `pc`), "at most one
writer token", and "an entered reader (one that is Reading, or whose +1 saw no writer bit)
excludes every writer token". The SKELETON lists the roles; the counting uses the given function
`Count(xs, p)`.

### Counting with a predicate

**R3 · a function-typed parameter (`p: T -> bool`)** changes the **context** where it is applied.
`Count(xs, p)` takes a predicate as an argument; you pass one of your own ghost predicates by
name, `Count(s.cl, WTok)`. Inside `Count`, `p(x)` is then `WTok(x)`, and the verifier unfolds
`WTok`'s body there by itself. Two different predicates give two counts of the same sequence, which
is how one `Count` serves writer and reader tokens. Placeholders: the guide's `Tally(xs, p)` over
`seq<int>`, `IsEven`, an even `x`.

| Experiment | Verifier |
|---|---|
| probe `assert Tally([x], IsEven) == 1;` | ✓ known |
| probe `assert Tally([x], IsEven) == Tally([x + 2], IsEven);` | ✓ known |

**R4 · multiplication by a literal** changes nothing you must write: it is linear arithmetic,
which the verifier decides by itself. From `1000 * w + r < 1000` with `w r: nat` it knows
`w == 0`, but not `r == 0`. In the exercise this is what makes the token equation useful:
`WBIT * W + R == 0` gives `W == 0` and `R == 0` (a CMP_SWAP found the word free), and
`WBIT * W + R < WBIT` gives `W == 0` (a reader's +1 saw no writer bit). Keep the factor a literal
or a `const` like `WBIT`: a product of two variables is nonlinear, where the verifier is much
less reliable. Placeholders: `w r: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert w == 0;` | ✓ known |
| probe `assert r == 0;` | ✗ unknown |

## Part 2 · `CountUpdate`

Statement: changing element `i` of `xs` to `v` changes the count by what `i` stops and starts
contributing: `Count(xs[i := v], p) == Count(xs, p) - [p(xs[i])] + [p(v)]`, where `[b]` is 1 if
`b` holds and 0 otherwise. A protocol step changes one client, so this is how every count in
InvStep moves.

**R1 · `{:induction false}` and a recursive call on the prefix** changes the **context**. A lemma
about a function that peels off the last element is proved for `xs` from the same lemma for
`xs[..|xs| - 1]`: the recursive call is the induction hypothesis. `{:induction false}` means
Dafny assumes nothing for you, so the call is a real step. Here the call needs `i < |xs| - 1`, so
that index `i` is still inside the prefix; when `i == |xs| - 1` the update hits the last element,
and the definition alone finishes. The prefix of the updated sequence is the updated prefix with
no extensionality step (the probe). Placeholders: the guide's `Total(xs)` (the sum of a
`seq<nat>`), `0 <= i < |xs|`, `v: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert xs[i := v][..\|xs\| - 1] == xs[..\|xs\| - 1][i := v];` | ✓ known |
| off R1 `R1_TotalUpdate(xs[..\|xs\| - 1], i, v);` | ✗ postcondition `ensures Total(xs[i := v]) == Total(xs) - xs[i] + v` |

## Part 3 · `CountZero`

Statement: `Count(xs, p) == 0` exactly when no element of `xs` satisfies `p`. Used both ways: at
Init (no client holds a token, so each count is 0) and in a step (a count is 0, so no client holds
that token).

**R2 · an `<==>` with a `forall` side, by the same induction** changes the **context**. The
recursive call on the prefix gives the equivalence there; the last element finishes both
directions. Afterwards a caller gets both directions at once, and the `forall` side at any index
it mentions. Without `{:induction false}` Dafny would prove this lemma by itself, and the
milestone would have no work in it. Placeholders: `xs: seq<nat>` (a sum of naturals is 0 iff
every element is 0).

| Experiment | Verifier |
|---|---|
| off R2 `R2_TotalZero(xs[..\|xs\| - 1]);` | ✗ postcondition `ensures Total(xs) == 0 <==> forall i :: 0 <= i < \|xs\| ==> xs[i] == 0` |

## Part 4 · `InitInv`

Statement: Init gives Inv. Every client is Idle with an empty QP and no response, so it holds no
token, but `Count` over a sequence of unknown length does not unfold to 0 by itself. CountZero,
right to left, at `s.cl` with each token predicate gives both counts as 0, and the word is 0
(R2; W2 does the same at index 0 of a trace).

## Part 5 · `InvStep`

Statement: one Next step keeps Inv. Name the step, move both counts with CountUpdate at the actor,
and in the Exec case turn the word's value into per-client facts with CountZero.

**R5 · `var m :| GNextStep(g, g', m);` and `match m`** changes the **context**. `GNext(g, g')`
says only that SOME move leads from `g` to `g'`. The such-that statement names one; a `match m`
then splits on it, giving each case's fields (here the bay `i`) as names you can pass to a lemma.
`case _ =>` covers every constructor not listed. Without a name there is nothing to call the
update lemma at. In the exercise every `Step` constructor has the field `c`, so `st.c` needs no
`match` at all: only the Exec split needs one. Placeholders: the guide's car park `Park(board,
bays, sweeping)` and its moves `Arrive(i)`, `Depart(i)`, `Sweep`, `Done`.

| Experiment | Verifier |
|---|---|
| off R5 `m :\| GNextStep(g, g', m);` | ✗ postcondition `ensures g'.board == Total(g'.bays)` |
| probe `assert g'.bays == g.bays;` | ✓ known |

### Worked combination

**W1 · R5 + R1 + R2:** every move keeps all of `GInv` (the board is `Total(bays)`, every bay is 0
or 1, and the sweeper meets no car). Name the move; in Arrive and Depart, the update lemma at the
actor's bay moves the board's equation; in Sweep (allowed only when the board shows 0), the zero
lemma turns "Total is 0" into "every bay is empty", which the new sweeping clause needs. The probe
in the Sweep case shows that before the call that per-bay fact is not known. InvStep is the same
shape with two counts, and with Exec in the role of Sweep.

| Experiment | Verifier |
|---|---|
| off W1 `R1_TotalUpdate(g.bays, i, 1);` | ✗ postcondition `g.board == Total(g.bays)` |
| off W1 `R1_TotalUpdate(g.bays, i, 0);` | ✗ postcondition `g.board == Total(g.bays)` |
| probe `assert forall i :: 0 <= i < \|g.bays\| ==> g.bays[i] == 0;` | ✗ unknown |
| off W1 `R2_TotalZero(g.bays);` | ✗ postcondition `(g.sweeping ==> forall i :: 0 <= i < \|g.bays\| ==> g.bays[i] == 0)` |

## Part 6 · `InvAt`

Statement: Inv holds at every index `k` of a trace `t`.

**R6 · induction over an index, by a recursive call at `k - 1`** changes the **context**. To show
a fact at every index of a sequence whose neighbours are linked, prove it at `k` from the fact at
`k - 1` (the call) and the link between `k - 1` and `k`; `k == 0` is the base case. With
`{:induction false}` the call is a real step. (InvAt in the exercise has no such attribute, and
needs the call anyway: Dafny does not find this induction by itself.) Placeholders: `t: seq<int>`
with `t[0] >= 0` and every neighbour at least as large.

| Experiment | Verifier |
|---|---|
| off R6 `R6_index(t, k - 1);` | ✗ postcondition `ensures t[k] >= 0` |

### Worked combination

**W2 · R6 + R2 + W1:** `GInv` holds at every index of a car-park trace. Index 0: the zero lemma
right to left (every bay is empty at `GInit`, so `Total` is 0). Index `k > 0`: the call at
`k - 1` gives `GInv(t[k - 1])`, then W1 on the pair. Without the call at `k - 1`, every conjunct
of W1's `requires GInv(g)` fails at the W1 call.

| Experiment | Verifier |
|---|---|
| off W2 `R2_TotalZero(t[0].bays);` | ✗ postcondition `g.board == Total(g.bays)` |
| off W2 `W2_at(t, k - 1);` | ✗ precondition `g.board == Total(g.bays)` · ✗ precondition `(forall i :: 0 <= i < \|g.bays\| ==> g.bays[i] <= 1)` · ✗ precondition `&& (g.sweeping ==> forall i :: 0 <= i < \|g.bays\| ==> g.bays[i] == 0)` |
| off W2 `W1_step(t[k - 1], t[k]);` | ✗ postcondition `g.board == Total(g.bays)` · ✗ postcondition `&& (g.sweeping ==> forall i :: 0 <= i < \|g.bays\| ==> g.bays[i] == 0)` |

## Part 7 · `TraceSafe`

Statement (the frozen goal): every state of every trace is Safe.

**W3 · a `forall` statement over the trace:** prove `GSafe(t[k])` for an arbitrary index `k` by
calling W2 at `k`; `GSafe` follows from `GInv` with no further step. In the exercise, the
solution's Inv states Safe's two foralls in token form (roles 3 and 4), so `Safe(t[k])` follows
from `Inv(t[k])` the same way. If your Inv says "at most one writer token" as a count instead
(`Count(s.cl, WTok) <= 1`), you need a lemma that two distinct qualifying elements make a count
of at least 2.

| Experiment | Verifier |
|---|---|
| off W3 `W2_at(t, k);` | ✗ forall postcondition `ensures GSafe(t[k])` |

## Traps

- **Tokens are local states, not program counters.** A reader still holds its token while its
  FETCH_ADD(-1) sits in its QP (BackingOff or Leaving with a nonempty `q`), and a writer holds its
  token from the moment its CMP_SWAP executes on a free word, before it sees the response
  (Trying with `resp == Some(0)`). Leave either out, and the word equation breaks at the step that
  executes or consumes that verb.
- **"Any reader token excludes a writer token" is false.** A reader's FETCH_ADD(+1) may execute
  while the writer holds the lock: the reader then holds a token until it backs off. Only an
  *entered* reader (Reading, or a +1 response below `WBIT`) excludes the writer.
- **`{:induction false}` on the counting milestones.** Without it, Dafny proves CountZero with an
  empty body by automatic induction, and the milestone teaches nothing. With it, Dafny assumes no
  induction hypothesis: you write the recursive call on `xs[..|xs| - 1]` yourself (R1, R2).
- **CountUpdate's call needs `i < |xs| - 1`.** Calling it on the prefix with `i == |xs| - 1` is a
  precondition error. That case needs no call.
- **`Count` does not unfold over a sequence of unknown length.** At Init every client is Idle, yet
  `Count(s.cl, WTok) == 0` is not known until CountZero says so (InitInv).
- **CountZero only in the Exec case.** It is needed only where the word decides something, and
  calling it in every case makes InvStep slower: in the solution, about 1.6 times the work, which
  still verifies at the learner limit (`./check`, resource limit 10M) but runs out of resource at
  the 5M limit the reference solutions must meet. The margin is thin, so keep the Exec split.
- **A forall fact fires only at terms that match its trigger.** CountZero's `forall` side is used
  at `p(xs[i])` terms; that is why roles 3 and 4 are written over `WTok(s.cl[c])`, the same terms.
- **Releasing the writer with an RDMA WRITE of 0** (as in M213) would be unsafe here: a reader
  backing off still has its +1 in the word, and the WRITE erases it, so its later -1 makes the word
  negative. The model releases with FETCH_ADD(-WBIT).
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact (often a missing token state in Inv), not a bug in the model.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| count the clients a predicate holds for | `Count(xs, P)` with your own `ghost predicate P(l: Client)` | R3 |
| a shared number as a weighted count | `n == K * Count(xs, P) + Count(xs, Q)`, `K` a literal or a `const` (linear) | R4 |
| how a count moves when element `i` changes | `CountUpdate(xs, i, v, p)`: recursive call on `xs[..\|xs\| - 1]` when `i < \|xs\| - 1` | R1 |
| count 0 iff no element qualifies | `CountZero(xs, p)`: recursive call on `xs[..\|xs\| - 1]` | R2 |
| an induction you start yourself | `lemma {:induction false} L(xs …)`, then call `L` on the smaller argument | R1, R2, R6 |
| name the step of a `Next` | `var st :\| NextStep(s, s', st);` | R5 |
| a step changed one element | the update lemma at the actor's index and its new value, once per counted predicate (W1: `R1_TotalUpdate(g.bays, i, 1);`) | W1 |
| a number's value says a count is 0 | in the one case that reads the number, the zero lemma per predicate (W1's Sweep: `R2_TotalZero(g.bays);`) | R4, W1 |
| a count is 0 at the start | the zero lemma per predicate, right to left (W2: `R2_TotalZero(t[0].bays);`) | R2, W2 |
| a fact at every index of a trace | base case at 0; at `k > 0` the call at `k - 1`, then the step lemma on `(t[k - 1], t[k])` (W2) | R6, W2 |
| every state of a trace is safe | a `forall k \| 0 <= k < \|t\| ensures …` statement whose body calls the per-index lemma at `k` (W3) | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
