# H106 · Crash-safe patch rollback: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or function **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive ghost functions, sequences and
slices `s[..k]`, `s[k..]`, datatypes and `match`, sets and maps; M177's model and proof: map
update and removal, a cons lemma (`RollbackCons`) that bridges a front-first log and a
back-first rollback, induction on a front-recursive function that returns a pair, and
`decreases` on a lemma whose state argument changes, all under `{:induction false}`. **New
here:** a crash model with restarts, a map comprehension whose keys come from finite sets,
a set comprehension over the members of a log, an induction generalized over the tree being
rolled back, a fact kept along a fold over arbitrary crash points, naming the witness of an
`exists` with `:|`, and a lemma with an empty body used to keep a map equality out of a large
context.

**Crash recovery with an undo log.** Before each op of the agent, the sandbox appends the op's
undo record to the log on disk, and only then applies the op (write-ahead: the record is durable
before the change it undoes). After a crash, recovery applies the whole log newest first and then
truncates it. Each of these is one atomic durable step, and a crash can fall between any two of
them, also in the middle of recovery, any number of times. So recovery itself must be safe to
crash and restart: here it restarts from the full log on whatever tree the last crash left. With
**before-image** (physical) records that is harmless: a full undo writes, on every path the log
touches, the oldest before-image of that path ("path p had contents d"), whatever the tree holds
there, and leaves every other path alone. So no record of the undo's own progress is needed.
Topic 14's H102 (ARIES-style) is different: its recovery first **redoes** the log from the page's
LSN (log sequence number) and then undoes only the unfinished transactions, so each undo step is
itself logged as a compensation log record (CLR). Redo replays the CLRs, and a CLR marks its
update as already undone, so a restarted recovery does not undo it again.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H106` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that point (the body's `{`, or the `if`/`else` whose branch ends there) the context does not imply that `ensures` | the lemma call that supplies the missing fact: the induction hypothesis, a milestone, or a helper |
| a precondition for this call could not be proved (+ related locations: the `requires`, and `this proposition could not be proved` inside `AgreeOutside`) | a lemma is called where its `requires` is not known | call first the lemma that gives it (`RunAgrees` before `PartialAgrees`, the helper before the recursive call) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| Verification out of resource (Recovery) | the verifier gave up within the limit: here a map equality (`Overlay(…) == fs0`) among the many facts of `Recovery`'s context | prove the equality in a lemma of its own and call it: `OverlayAgree` |
| cannot establish the existence of LHS values that satisfy the such-that predicate | the `exists` that `var k :\| P(k)` needs is not known: `P` is not the predicate's body as written (a different bound, a missing case) | copy the body of the predicate in the `requires` exactly (R3) |
| upper bound below lower bound or above length of sequence | a slice `ops[..k]` in the `:\|` predicate where `0 <= k <= \|ops\|` is not yet known | put the bound check first in the predicate (R3) |
| the result of a map comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'p' (before verification) | the keys of `map p \| R(p) :: …` are not drawn from a set Dafny sees is finite | write `R` as `p in A` with `A` built from `.Keys` and other finite sets by `+`, `*`, `-` (R1) |

---

## Part 1 · `Recovery`

Statement: for every starting tree `fs0`, every sequence of agent ops, every crash state `(S, L)`
of the forward phase, and every sequence `js` of crash points during recovery (each at most
`|L|`), one complete recovery from the tree the crashed recoveries left gives back `fs0`
exactly.

**The model.** As in M177: `Run(fs0, ops)` applies the ops oldest first and returns the final
tree and the log, with the record for `ops[0]` in front; `Rollback(s, log)` applies the records
newest first. `CrashState(fs0, ops, S, L)` holds when, for some `k`, the disk is the tree after
the first `k` ops and the log is their log, or that log with op `k`'s record appended (the record
is durable, the op not yet applied). A crash during a recovery that started from tree `s`, after
the newest `j` records were undone, leaves `Rollback(s, L[|L| - j..])`, and the log is still `L`;
`Partial(S, L, js)` repeats that for each `j` in `js`, each recovery starting from the tree the
previous crash left. Every durable step is atomic, so a crash itself changes nothing on disk:
there is no `Crash(s)` function, and the reachable crash states are exactly those that
`CrashState` and `Partial` list. The milestones split the proof:

- **`Touched`, `AgreeOutside`, `Overlay`** (given except `Overlay`'s body) and **`OverlayAgree`**:
  the paths a log touches; "two trees agree outside a set of paths"; "fs0 on those paths, s on the
  rest". `OverlayAgree` (empty body) is the check that `Overlay` is right.
- **`RollbackCons`**: M177's helper.
- **`Key`**: a full rollback of `Run`'s log from **any** tree `s` is `Overlay(s, fs0, touched)`.
- **`RunAgrees`**: the ops change nothing outside the paths their log touches.
- **`PartialAgrees`**: crashed recoveries keep "agrees with fs0 outside the paths `L` touches".

From those, `Recovery` needs only the case split on the kind of crash state.

### A map built from finite key sets

**R1 · `map k | k in A :: e`** changes the **context**: `k` is a key of the result exactly when
`k` is in `A`, and its value is `e`. Dafny accepts the comprehension only when it can see that
the keys range over a finite set, so build `A` from finite sets you have (`m.Keys`, `K`) with
`+` (union), `*` (intersection) and `-` (difference). A condition such as
`(k in m && k !in K) || …` is not enough: Dafny rejects it before verification. Equality of two
maps is checked key by key with no step. Placeholders: `m: map<int, int>`, `K: set<int>`,
`Keep(m, K)` = the part of `m` on the keys in `K`, `r = Keep(m, K)`.

| Experiment | Verifier |
|---|---|
| off R1 `requires m.Keys <= K` | ✗ postcondition `ensures Keep(m, K) == m` |
| probe `assert forall k :: k in r <==> k in m && k in K;` | ✓ known |
| probe `assert forall k :: k in r ==> r[k] == m[k];` | ✓ known |
| probe `assert r == m;` | ✗ unknown |

`Overlay`'s keys are a union of two such sets: the keys of `s` outside `T`, and the keys of `fs0`
inside `T`. Its value picks `fs0` or `s` by whether the key is in `T`.

### Which paths a log touches

**R2 · `set w | w in log :: w.k`** changes the **context** with no step. The set is defined by the
**members** of `log`, and Dafny knows how `in` behaves on `[w] + log`, `log + [w]`, `log[..n]` and
`log[n..]`. So the touched set of a log with one record added, and the fact that a part of a log
touches no more than the log, are known by themselves. Written over **indices**
(`set i | 0 <= i < |log| :: log[i].k`, `KeysAt`), the same set needs a witness index for every
member of `[w] + log` (as in E121). Placeholders: `w: Was`, `log: seq<Was>`, `n <= |log|`,
`Keys(log)` = the flags that `log` has a record for.

| Experiment | Verifier |
|---|---|
| probe `assert Keys([w] + log) == {w.k} + Keys(log);` | ✓ known |
| probe `assert Keys(log + [w]) == Keys(log) + {w.k};` | ✓ known |
| probe `assert Keys(log[n..]) <= Keys(log);` | ✓ known |
| probe `assert Keys(log[..n]) <= Keys(log);` | ✓ known |
| probe `assert KeysAt([w] + log) == {w.k} + KeysAt(log);` | ✗ unknown |

The exercise's `Touched` is written this way, so `Key`, `RunAgrees` and `PartialAgrees` need no
step about touched sets, and in `Recovery` "L touches at least what the log of the `k` ops
touches" is known.

### Naming the crash point

**R3 · `var n :| P(n);`** changes the **context**: it picks a value with `P` and names it, and
afterwards `P(n)` is known. A predicate in the `requires` whose body is `exists n :: P(n)` is
useless until its witness has a name. Copy the body after `:|`, with the bound check first: the
predicate's slice `fs[..n]` is checked in the order written, so the bound must come before it.
Then call a lemma at the named value. Placeholders: `fs: seq<Flip>`, `log: seq<Was>`,
`Logged(fs, log)` = `log` is the log of some prefix of `fs`, `PlayLen` = the log has one record per
flip.

| Experiment | Verifier |
|---|---|
| probe `assert log == Play({}, fs[..n]).1;` | ✓ known |
| probe `assert \|log\| <= \|fs\|;` | ✗ unknown |
| off R3 `PlayLen({}, fs[..n]);` | ✗ postcondition `ensures \|log\| <= \|fs\|` |

In the exercise the witness is the number `k` of finished ops, and `CrashState`'s body is a
conjunction ending in a disjunction (the two kinds of crash state). After the `:|`, an `if` on
one disjunct leaves the other known in the `else`.

### The newest record

**R4 · a record appended at the end is undone first.** A rollback that peels off the last record
unfolds `Unplay(s, log + [w])` to `Unplay(Back(s, w), log)` with no step: that is already in the
**context**. A record put in front is undone last instead (M177's cons lemma). Placeholders:
`s: set<int>`, `w: Was`, `Back(s, w)` = undo one record.

| Experiment | Verifier |
|---|---|
| probe `assert Unplay(s, log + [w]) == Unplay(Back(s, w), log);` | ✓ known |
| probe `assert Unplay(s, [w] + log) == Unplay(Back(s, w), log);` | ✗ unknown |

In the exercise, the second kind of crash state has op `k`'s record appended to the log of the
first `k` ops. A full rollback undoes that record first and then the shorter log, so `Key` about
the shorter log applies at the tree after that one record. (The same log is also `Run`'s log of
the first `k + 1` ops, but Dafny knows that only from a lemma you would have to prove.)

### Worked combinations

The guide's objects for Part W: a set of enabled flags in place of a file tree. A `Flip` turns a
flag on or off, its record `Was(k, on)` is the before-image, `Play` and `Unplay` are `Run` and
`Rollback` for flags, `UnplayCons` is M177's cons lemma for them, and `SameOff(a, b, K)` says `a`
and `b` agree on every flag outside `K`.

**W1 · R2 + M177:** undoing `Play`'s log from **any** set `s` gives `s0`'s values on the flags the
log touches and `s`'s on the rest. Induction on the flips: `UnplayCons` at the recursive `Play`
result, then the induction hypothesis at the **same** `s`; only the start `s0` moves on.

| Experiment | Verifier |
|---|---|
| off W1 `UnplayCons(s, Before(s0, fs[0]), rest.1);` | ✗ postcondition `ensures Unplay(s, Play(s0, fs).1) == (s - Keys(Play(s0, fs).1)) + (s0 * Keys(Play(s0, fs).1))` |
| off W1 `W1_unplay_any(Do(s0, fs[0]), fs[1..], s);` | ✗ postcondition `ensures Unplay(s, Play(s0, fs).1) == (s - Keys(Play(s0, fs).1)) + (s0 * Keys(Play(s0, fs).1))` |

The exercise's `Key` is W1 with a file tree for the set: `Overlay(s, fs0, T)` in place of
`(s - T) + (s0 * T)`, and `RollbackCons` for `UnplayCons`. Why from any `s`: in the induction
step the rollback of the rest of the log starts from `s`, but `Run` on the rest starts from the
tree after `ops[0]`, so a statement tied to "the tree `Run` produced" has no hypothesis to use.
`RunAgrees` is the same induction without the cons lemma.

**W2 · R2 + an induction from the back:** an `Unplay` changes no flag outside the keys of its log.
`Unplay` peels off the last record, so the recursive call is at the state after that record and
the log without it.

| Experiment | Verifier |
|---|---|
| off W2 `W2_unplay_off(Back(s, log[\|log\| - 1]), log[..\|log\| - 1]);` | ✗ postcondition `ensures SameOff(Unplay(s, log), s, Keys(log))` |

The helper that `PartialAgrees` needs is W2 with a file tree: "`Rollback(s, log)` agrees with
`s` outside `Touched(log)`".

**W3 · W2 + R2:** a fold over arbitrary restart points keeps "agrees with `s0` outside the keys of
`log`". `Retry(s, log, cs)` undoes the newest `c` records of `log` for each `c` in `cs`, one after
another. Induction on `cs`: W2 at the part of `log` that was undone, then the induction hypothesis
at the state it left; the part's keys are among `log`'s (R2).

| Experiment | Verifier |
|---|---|
| off W3 `W2_unplay_off(s, log[\|log\| - cs[0]..]);` | ✗ precondition `requires SameOff(s, s0, Keys(log))` |
| off W3 `W3_retry_keeps(s0, log, Unplay(s, log[\|log\| - cs[0]..]), cs[1..]);` | ✗ postcondition `ensures SameOff(Retry(s, log, cs), s0, Keys(log))` |

The exercise's `PartialAgrees` is W3 with `Rollback`, `Touched` and `AgreeOutside` for `Unplay`,
`Keys` and `SameOff`. Then `Recovery` is R3 (name `k`), `RunAgrees` and `PartialAgrees` (the
tree left by the crashes agrees with `fs0` outside what `L` touches), and in each kind of crash
state `Key` followed by `OverlayAgree`, after R4's peel in the second kind.

## Traps

- **Stating Key only for the tree Run produced.** "If `s` agrees with `fs0` outside the touched
  paths, then `Rollback(s, log) == fs0`" is true but is not inductive: proved by induction on
  `ops`, its recursive call fails with "a precondition for this call could not be proved",
  because `s` need not agree with the tree after `ops[0]`. Prove the `Overlay` form for any `s`
  (W1), and get the agreement version from it with `OverlayAgree`.
- **The induction hypothesis of `Key` keeps the same `s`.** Calling it at another tree (say `s`
  after one undo) leaves the postcondition error at `if |ops| > 0`.
- **An unbounded map comprehension.** `map p | (p in s && p !in T) || (p in fs0 && p in T) :: …`
  is rejected before verification: "the result of a map comprehension must be finite …". Draw
  the keys from a set expression (R1).
- **A map equality in a large context runs out of resources.** In `Recovery`'s second case,
  without the `OverlayAgree` call (or with `Key` at the wrong tree) the result is "Verification
  out of resource (Recovery)", not a postcondition error. The same equality verifies with an
  empty body inside `OverlayAgree`, whose context holds only its `requires`. In the first case the
  verifier happens to manage without the call; calling it in both cases is safer.
- **Dafny does not see that the second kind of log is `Run`'s log of `k + 1` ops.** It is (the
  `k + 1`-st record is op `k`'s, taken at the tree after `k` ops), but `Run` builds logs
  front-first, so the equality is a lemma by induction (a "snoc" lemma: one record added at the
  back), not a known fact. `Key` on `ops[..k + 1]` without that lemma gives the postcondition
  error at `else`. Either prove that lemma first, or peel the appended record (R4) and use `Key`
  on the `k` ops, which needs no extra lemma.
- **A recovery crash is a rollback by a suffix, not by `L`.** `PartialAgrees` needs a fact about
  `Rollback(s, L[|L| - j..])` for every `j`, so the helper must be about an arbitrary log (W2).
  Without the helper call, the recursive call fails with the precondition error.
- **The `:|` predicate.** With the bound check after the slice, Dafny reports "upper bound below
  lower bound or above length of sequence" at `ops[..k]`. With a different bound
  (`0 <= k < |ops|`), it reports "cannot establish the existence of LHS values that satisfy the
  such-that predicate": the predicate must follow from `CrashState`'s body.
- **`{:induction false}` is on the milestones** so that their stubs fail and each induction
  hypothesis is a call you write. Removing it from `RunAgrees`, or leaving it off your own helper
  of W2's shape, lets Dafny's automatic induction prove the empty body. That is allowed (the
  milestones are yours to change), but then the induction is hidden.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a map from finite key sets | `map k \| k in A + B :: e`, with `A`, `B` made of `.Keys`, `+`, `*`, `-` | R1 |
| map equality | nothing: checked key by key, or a lemma with an empty body when the context is large | R1 |
| the keys a log touches | `set w \| w in log :: w.k` (members, not indices) | R2 |
| touched set of `[w] + log`, `log + [w]`, a slice | nothing: known | R2 |
| use an `exists` in a predicate | `var n :\| <the predicate's body>;` with the bound check first | R3 |
| undo the newest (appended) record | nothing: `Rollback(s, log + [u])` unfolds to `Rollback(ApplyUndo(s, u), log)` | R4 |
| rollback from any tree | induction on `ops`: cons lemma at the recursive result, hypothesis at the same tree | W1 |
| a rollback changes nothing outside its log's paths | induction from the back: recursive call at the state after the last record | W2 |
| a fact kept by arbitrary crash points | induction on the crash points: W2 at the suffix, then the hypothesis | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
