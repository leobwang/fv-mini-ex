# H099 · Optimistic concurrency control: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences and slices, datatypes with destructors (`h[p].start`), maps and sets, ghost functions,
and E119's write-skew doctors. **New here:** a function value stored in a datatype
field and called in code, map restriction by a map comprehension and merge (`+`, `.Keys`, `!!`), sequences of maps built
at the back, `{:trigger}` against a matching loop, a bool flag through nested loops, and induction
lemmas with `{:induction false}` that start at a lower bound and call another lemma at a chosen
instance.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H099` checks that. To try a SKELETON
checkpoint, copy `problem.dfy`, edit the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that says what the variable is (R3, R5), or the lemma call that supplies the fact (R6, R7) |
| this invariant could not be proved to be maintained by the loop | one pass of the body, from what the invariants say, does not give the invariant again | an invariant about another variable the body reads (`ws`, `snaps`), or the inner loop's invariant (R5) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass: an inner invariant that lacks the outer part, or a predicate still `false` | restate the outer part (R5); write the predicate's body |
| Verification out of resource (RunOcc) | the verifier gave up, here because a quantified fact fires on every term that unfolding `OccState`/`Writes` makes (a matching loop) | `{:trigger snaps[i]}` on the snapshot invariant (R4) |
| index out of range | `snaps[i]` or `ws[u]` with the index not known to be below the length | the length invariant (R3) |
| a precondition for this call could not be proved (+ related location: the lemma's `requires`) | a lemma called at arguments where its `requires` does not hold | other arguments: Frame needs `h[p].start <= n <= p` (R7) |
| ghost variables such as w are allowed only in specification contexts | code computed `w` from a ghost function (`Writes`, `OccState`) | compute it in code: call `prog` on the stored snapshot (R1) |

---

## Part 1 · `RunOcc`

The domain. Under **optimistic concurrency control** a transaction takes no locks. It runs in
three phases: a *read phase* on a snapshot of the database (the state after some number of
commits, `start`), in which it computes its writes privately; a *validation phase* at commit;
and a *write phase*, in which its writes are installed. **Backward validation** checks the
committing transaction `p` against the transactions that committed while it ran: if some `u`
with `start <= u < p` wrote a key that `p` read, `p` may have read a stale value and must abort.
In this model `h` lists the transactions in commit order, each with its snapshot `start`, its
read set `rs` and its program `prog`, a function from its view (the snapshot restricted to
`rs`) to its write set. `Validated` says every transaction passes; RunOcc is the engine that
checks it while it replays the commits.

Statement: return `ok == Validated(d0, h)` and `db == OccState(d0, h, |h|)`. Both are ghost, so the
code keeps what a real validator keeps: every snapshot (`snaps[i]`, the state after `i` commits)
and every committed write set (`ws[u]`). A transaction reads `snaps[h[p].start]`, not the latest
state, and is checked against `ws[h[p].start .. p - 1]`.

### Programs as values

**R1 · a function-typed field `f: int -> int` and a lambda `(x: int) => …`** change the
**context**. Code may call a function value (`r.f(a)`, in the exercise `h[p].prog(view)`). The
verifier evaluates a lambda literal applied to a value, and it knows that a function value gives
equal results on equal arguments. It knows nothing else about an unknown function, so
`r.f(a) == r.f(b)` needs `a == b`. Placeholders: `r: Rule`, `a b: int`.

| Experiment | Verifier |
|---|---|
| off R1 `requires a == b` | ✗ postcondition `ensures y == r.f(b)` |
| probe `assert Rule(0, (x: int) => x + 1).f(2) == 3;` | ✓ known |
| probe `assert r.f(a + 1) == r.f(1 + a);` | ✓ known |
| probe `assert r.f(a) == a;` | ✗ unknown |

In the exercise this is why the two runs agree once their *views* agree: `prog` gets equal
arguments, so it returns the same write set.

### Maps: restriction and merge

**R2 · `m + w`, `Window(m, s)` and `w.Keys !! s`** change the **context**. `m + w` is `m` with
`w`'s keys overwritten by `w`'s values (the exercise's commit); `w.Keys` is the set of keys;
`A !! B` says two sets are disjoint. A map comprehension `map x | x in m && x in s :: m[x]`
restricts `m` to `s`: the guide calls it `Window(m, s)`, the exercise `Restrict`. Two maps are proved equal key by key with no
step, so "a merge that misses `s` leaves the restriction to `s` unchanged" is known as soon as the
disjointness is. Placeholders: `m w: map<nat, int>`, `s: set<nat>`.

| Experiment | Verifier |
|---|---|
| off R2 `requires w.Keys !! s` | ✗ postcondition `ensures Window(m + w, s) == Window(m, s)` |
| probe `assert (m + w).Keys == m.Keys + w.Keys;` | ✓ known |
| probe `assert forall x :: x in w ==> (m + w)[x] == w[x];` | ✓ known |

This is the frame fact of the whole problem: a commit whose write set misses `p`'s read set does
not change `p`'s view.

### Keeping every snapshot and every write set

**R3 · a sequence built at the back, `b := b + [x]`, with "every entry is right"** changes the
**goal list**: the verifier proves the invariants before the loop and after one append. Two
invariants carry it: the length (so `b[k]` is in range) and the `forall` over the entries already
there. Appending keeps the old entries; the verifier knows `(b + [x])[k] == b[k]` for `k < |b|`
by itself. Placeholders: `n: nat`, the rule `b[k] == k * k`. In the exercise there are two such
sequences, `snaps` (one entry more than commits so far) and `ws`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant \|b\| == i` | ✗ postcondition `ensures \|b\| == n` · ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> b[k] == k * k` · ✗ index `invariant forall k :: 0 <= k < i ==> b[k] == k * k` |
| off R3 `invariant forall k :: 0 <= k < i ==> b[k] == k * k` | ✗ postcondition `ensures forall k :: 0 <= k < n ==> b[k] == k * k` |
| probe `assert b[i] == i * i;` | ✓ known |

**R4 · `{:trigger lv[i]}` on a `forall`** changes the **context**: it tells the verifier when it may
use that fact, here only for terms `lv[…]` that already occur in the proof. Without it, Dafny
also picks `Level(x0, g, i)` as a trigger. Then every `Level` term that unfolding `Level` and
`Gain` creates fires the fact again, which creates more terms, and the verifier runs out of
resources (a *matching loop*). The guide's loop keeps every level and every gain, as RunOcc keeps
every snapshot and every write set, with `Level`/`Gain` in place of `OccState`/`Writes`. The step
is on a line of its own, so commenting it out removes only the trigger. Placeholders:
`x0: int`, `g: seq<Rule>` with `Backward(g)`.

| Experiment | Verifier |
|---|---|
| off R4 `{:trigger lv[i]}` | ✗ out of resource `method R4_levels(x0: int, g: seq<Rule>) returns (top: int)` |

In the exercise write it on one line: `invariant forall i {:trigger snaps[i]} :: 0 <= i <= p ==> …`.

### Validation: a flag through two loops

**R5 · a bool flag through two loops** changes the **goal list**. The outer invariant says what
`ok` means for the part already scanned: a ghost predicate with a bound `n` in place of `|s|`
(in the exercise, the milestone `ValidUpTo(d0, h, n)`, `Validated` with `p < n`). The inner loop
assigns `ok`, so the verifier forgets what the outer invariant said about it: the inner invariant
must restate the outer part *and* say what the inner scan has checked. At the end of the inner
loop that is the outer invariant one step on, known with no step. Placeholders: `s: seq<int>`,
`Rising(s, n)` = every pair of positions below `n` is in increasing order.

| Experiment | Verifier |
|---|---|
| off R5 `invariant ok == Rising(s, q)` | ✗ postcondition `ensures ok == Rising(s, \|s\|)` · ✗ invariant on entry `invariant ok == (Rising(s, q) && forall t :: 0 <= t < v ==> s[t] < s[q])` |
| off R5 `invariant ok == (Rising(s, q) && forall t :: 0 <= t < v ==> s[t] < s[q])` | ✗ invariant maintained `invariant ok == Rising(s, q)` |
| probe `assert ok == Rising(s, q + 1);` | ✓ known |

The probe is the seam: right after the inner loop the verifier already knows the outer invariant
at `q + 1`. In the exercise the inner loop runs from `h[p].start`, not 0, and tests
`ws[u].Keys !! h[p].rs`.

## Part 2 · `OccSerializable`

Statement: if every transaction passes backward validation, the OCC run ends in the same state as
the serial run, in which each transaction reads the current state. The proof is the argument
behind OCC's correctness. Between `p`'s snapshot and `p`'s commit, every commit wrote keys outside
`p`'s read set, so `p`'s view of its snapshot *is* its view of the current state (Frame). Then the
two runs agree after every prefix (Prefix). The given `SkewRejected` shows the condition is needed:
E119's two doctors read both keys from the same snapshot and write disjoint keys, so
first-committer-wins (which compares write sets only) lets both commit, but backward validation
(which compares write sets with read sets) rejects the second, and their unvalidated OCC run ends
with nobody on call. Neither serial order produces that: the given lemma compares it with the
serial run of `Doctors()` and of `Swapped()`, the same two in the other order.

### Induction lemmas

**R6 · `{:induction false}` with a recursive call** changes the **context**: the call
`R6_flat(xs, lo, n - 1)` adds its `ensures` at `n - 1`, which is the induction hypothesis. The
induction starts at `lo`, not 0: the base case `n == lo` needs no step, and `decreases n` with the
guard `n > lo` makes the call terminate. Without the attribute Dafny tries such an induction by
itself and here succeeds, so the step would teach nothing. The milestones Frame and Prefix carry
the attribute for the same reason. Placeholders: `xs: seq<int>`, `Acc(xs, n)` = the sum of the
first `n` numbers, zeros between `lo` and `n`.

| Experiment | Verifier |
|---|---|
| off R6 `R6_flat(xs, lo, n - 1);` | ✗ postcondition `ensures Acc(xs, n) == Acc(xs, lo)` |
| probe `assert Acc(xs, n) == Acc(xs, n - 1);` | ✓ known |

**R7 · a lemma call at arguments you choose** changes the **context**: `R6_flat(xs, 1, |xs|)` adds
that lemma's `ensures` with `lo := 1` and `n := |xs|`, here `Acc(xs, |xs|) == Acc(xs, 1)`. You pick
the instance; the verifier checks the lemma's `requires` there. Placeholders: `xs: seq<int>`
with zeros after position 0.

| Experiment | Verifier |
|---|---|
| off R7 `R6_flat(xs, 1, \|xs\|);` | ✗ postcondition `ensures Acc(xs, \|xs\|) == xs[0]` |
| probe `assert Acc(xs, 1) == xs[0];` | ✓ known |
| probe `R6_flat(xs, 0, \|xs\|);` | ✗ precondition `R6_flat(xs, 0, \|xs\|);` · ✗ precondition `requires forall v :: lo <= v < n ==> xs[v] == 0` |

In the exercise you choose the instance of Frame: the transaction that commits at step `n`,
viewed from the state just before it.

### Worked combinations

**W1 · R6 + R1:** two growths agree when every step reads the level it is at (`back == u`). The
call at `n - 1` makes the arguments of `g[n - 1].f` equal in the two functions, and then the
results are equal (R1). Prefix has this shape, except that `p`'s argument in the OCC run is its
*snapshot* view: one more call, Frame at one instance (R7), makes it the current view.

| Experiment | Verifier |
|---|---|
| off W1 `W1_fresh(x0, g, n - 1);` | ✗ postcondition `ensures Level(x0, g, n) == Now(x0, g, n)` |

**W2 · R2 + R6:** strokes that miss the window `w` leave it as it was. An induction from `lo`
(R6); the step from `n - 1` to `n` is R2's frame fact for the stroke `st[n - 1]`, which the
verifier finds with no call. Frame has this shape: the strokes are the write sets
`Writes(d0, h, u)`, the window is `p`'s read set, and `Validated` gives the disjointness.

| Experiment | Verifier |
|---|---|
| off W2 `W2_untouched(m0, st, w, lo, n - 1);` | ✗ postcondition `ensures Window(Paint(m0, st, n), w) == Window(Paint(m0, st, lo), w)` |
| probe `assert Window(Paint(m0, st, n), w) == Window(Paint(m0, st, n - 1), w);` | ✓ known |

## Traps

- **The snapshot invariant needs its trigger.** Without `{:trigger snaps[i]}` RunOcc gives
  "Verification out of resource (RunOcc)", not an error on an invariant. Nothing in the proof is
  wrong; the verifier is lost in a matching loop (R4).
- **A transaction reads its snapshot, not the latest state.** `snaps[p]` in place of
  `snaps[h[p].start]` is the serial run, not OCC: "maintained" fails on the snapshot and the
  write-set invariants.
- **The inner invariant must contain the outer part.** Without `ValidUpTo(d0, h, p)` in it, it is
  false on entry whenever an earlier transaction failed. Without the inner invariant at all, the
  outer `ok` invariant is "not maintained".
- **`OccState`, `Writes` and `Validated` are ghost.** `var w := Writes(d0, h, p);` makes `w` ghost,
  and storing it is rejected ("ghost variables such as w are allowed only in specification
  contexts"). Call `h[p].prog` on the stored snapshot.
- **Frame starts at the snapshot.** Its induction runs from `n = h[p].start`, where the two sides
  are the same, up to `p`. Calling Frame at `n = 0` breaks its `requires` ("a precondition for
  this call could not be proved") unless `p`'s snapshot is the empty prefix.
- **`{:induction false}` on the milestones is yours to delete.** Without it, Dafny proves Frame
  with an empty body and Prefix from the single Frame call. The attribute is there so you see the
  induction; the spec lemma `OccSerializable` is not recursive and always needs the Prefix call.
- **Compiled copies skip the exercise.** Compiled versions of `OccState` and `Writes` with the
  same bodies, proved equal to the ghost ones by a short induction, let RunOcc be three lines
  (the lemma call, a compiled `forall` for `ok`, and the copy for `db`), with no snapshots kept. That recomputes every snapshot from `d0`
  and is not the OCC engine; the GOAL's REVIEW RULE says it is not a solution.
- **Validation compares write sets with read sets.** First-committer-wins (M168, E119) compares
  write sets with write sets and accepts the doctors; backward validation rejects them. That is
  the given `SkewRejected`, which the verifier proves with no steps. It compares the OCC run with
  both serial orders (`Doctors()` and `Swapped()`): one order alone would not show that the run
  is not serializable.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier one was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| store a program in a datatype | `datatype T = T(…, prog: DB -> DB)`; build with `(v: DB) => …` | R1 |
| run a stored program | `h[p].prog(view)` (compiled) | R1 |
| restrict a map to a key set | `map k \| k in m && k in s :: m[k]` | R2 |
| install writes / write keys / disjoint | `m + w` / `w.Keys` / `A !! B` | R2 |
| keep every snapshot | `snaps := snaps + [x];` with `invariant \|snaps\| == p + 1` and a `forall` over the entries | R3 |
| stop a matching loop | `forall i {:trigger snaps[i]} :: …` | R4 |
| a flag through nested loops | outer `invariant ok == P(p)`, inner `invariant ok == (P(p) && forall v :: lo <= v < u ==> C(v))` | R5 |
| induction from a lower bound | `lemma {:induction false} L(…, n) decreases n { if n > lo { L(…, n - 1); } }` | R6 |
| a lemma's fact at chosen arguments | `L(xs, 1, \|xs\|);` | R7 |
| two runs agree after every prefix | the call at `n - 1`, plus the frame lemma at `n - 1` | W1, R7 |
| writes that miss a key set leave it alone | induction from the snapshot with R2's frame fact | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
