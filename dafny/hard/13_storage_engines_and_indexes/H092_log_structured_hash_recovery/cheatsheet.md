# H092 · Log-structured hash store: keydir, recovery, compaction: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, loops with invariants,
datatypes with discriminators (`e.Put?`), sequences and slices, maps (`m[k := v]`, `m - {k}`,
`m.Keys`) and sets. **New here:** a log-structured store whose index is derived state, a left
fold with an accumulator and the induction it needs (generalize the start value), turning a
fact about `s[..i] + [s[i]]` into one about `s[..i + 1]`, map equality key by key, a `forall`
statement for a quantified postcondition, and draining a set with `:|` and a ghost set.

**The log-structured hash store.** Bitcask, the storage engine of the Riak database, keeps all
data in an append-only log. Every write appends one record `Rec(key, e)`: `Put(v)` gives the key
the value `v`, and `Del` is a *tombstone*, a record that says the key is deleted (nothing is
erased in place). The map the store means, `LogMap(log)`, is the log replayed from the oldest
record to the newest: `Fold` starts from `map[]` and applies each record with `Apply`. Reading a
key by scanning the log would be slow, so the store keeps a hash map in memory, the **keydir**,
from every live key to the position of its latest record (Bitcask stores a file id, an offset
and a size; here a position in the one log). A read is one keydir lookup plus one log read.
`KeydirOk(log, kd)` says the keydir is right: its keys are `LogMap(log)`'s, `kd[k]` is
`LastIndex(log, k)` (the position of `k`'s last record), and that record is a `Put` of `k`'s
current value. The log is **durable** (on disk, it survives a crash; each append is atomic, so a
crash never leaves half a record) and the keydir is **volatile** (in memory). `Crash(s)` keeps the
log and empties the keydir. On restart Bitcask rebuilds the keydir by scanning the log, and since
`KeydirOk` fixes the keydir completely, it gets back exactly the keydir it lost. The log only
grows, so Bitcask's *merge* (compaction) rewrites it with one `Put` per live key: no overwritten
values and no tombstones. In the model there is one log file and no hint files.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H092` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, then the part of `KeydirOk` that fails) | what the verifier knows at that return does not imply that `ensures` | the lemma call, invariant or `assert` that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a step in the body (R3, a `LogMapSnoc` call), or a stronger invariant (R7) |
| a precondition for this call could not be proved (+ related location: the lemma's `requires`) | at a lemma call, its `requires` is not known | the invariant or step that would give it |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| element might not be in domain | a map lookup `m[k]` where `k in m` is not known (in code, or inside an invariant) | test `k in m` first, or an invariant that keeps `k` among the keys (R7) |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | code branches on a ghost function (`if k in Abs(s)`) | branch on compiled values: `s.kd`, `s.log` |
| ghost variables such as v are allowed only in specification contexts | a local computed from a ghost function (`var v := Abs(s)[k];`) is ghost, and code then uses it | read the value through the keydir |

---

## Part 1 · `Write`

Statement: append `Rec(k, e)` to the log (frozen: `s'.log == s.log + [Rec(k, e)]`) and update the
keydir so `Ok(s')` holds: a `Put` points `k` at the new record, a `Del` removes `k`. The map changes
as the entry says. All of it rests on the milestone `LogMapSnoc`: the map of `log + [r]` is the map
of `log` with `r` applied. `Fold` applies records from the **front** with an accumulator, so that
lemma needs an induction whose hypothesis is at a different start map.

### Unfolding a front fold on an append

**R1 · `assert (s + [x])[1..] == s[1..] + [x];`** changes the **context**. `Tally` (in the
exercise: `Fold`) peels off the first element, so on `s + [x]` it unfolds to
`Tally(a + s[0], (s + [x])[1..])`. That tail is not *written* `s[1..] + [x]`, and the verifier
does not equate the two until the assert compares them element by element. A function that peels
off the **last** element (`Latest`, in the exercise `LastIndex`) unfolds on an append with no
step, because `(s + [x])[..|s|] == s` is known by itself: the `Latest` probe below takes the
recursive branch (`y != x`) and passes. Placeholders: `a x: int`, `s: seq<int>`
with `|s| > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert Tally(a, s + [x]) == Tally(a + s[0], (s + [x])[1..]);` | ✓ known |
| probe `assert forall y :: y != x ==> Latest(s + [x], y) == Latest(s, y);` | ✓ known |
| off R1 `assert (s + [x])[1..] == s[1..] + [x];` | ✗ postcondition `ensures Tally(a, s + [x]) == Tally(a + s[0], s[1..] + [x])` |

### The induction hypothesis at a moved start

**R2 · a recursive call at a moved accumulator** changes the **context**: `R2_snoc(a + s[0],
s[1..], x)` is the induction hypothesis at the start value the recursion really reaches. That is
why the lemma is stated for **every** start `a`. Stated only for start 0 (as `Stock`, or the
exercise's `LogMap` with `map[]`), its own hypothesis is again at 0, which `Tally` never revisits,
and the lemma cannot be proved by itself: state the general one and call it at 0 (W1).
`{:induction false}` turns off Dafny's automatic induction, so the hypothesis is exactly the call
you write. Placeholders: `a x: int`, `s: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R2 `R2_snoc(a + s[0], s[1..], x);` | ✗ postcondition `ensures Tally(a, s + [x]) == Tally(a, s) + x` |
| probe `assert Tally(a + s[0], s[1..] + [x]) == Tally(a + s[0], s[1..]) + x;` | ✓ known |

### Worked combination

**W1 · R2 at start 0:** the fact for `Stock` (start 0) is one call of the general lemma. In the
exercise: `LogMapSnoc` is one call of your helper about `Fold(m, …)` at `m = map[]`, and the helper
is R2 with R1's step before the recursive call.

| Experiment | Verifier |
|---|---|
| off W1 `R2_snoc(0, s, x);` | ✗ postcondition `ensures Stock(s + [x]) == Stock(s) + x` |

With `LogMapSnoc` called at `s.log` and the new record, `Write` needs nothing else: `LastIndex`
unfolds on the appended log by itself (the R1 probe on `Latest`), and the three conjuncts of
`KeydirOk` follow for the updated keydir.

## Part 2 · `Get`

Statement: return `Some` of `k`'s value when `k` is live, `None` otherwise. `Abs` and `LogMap` are
ghost, so the code reads through the keydir, as Bitcask does: if `k in s.kd`, the record at
position `s.kd[k]` is `k`'s latest, and `Ok(s)` says it is `Rec(k, Put(…))` with the current value,
so its `.e.v` is the answer. No proof step is needed. Testing `k in s.kd` first is what makes
`s.kd[k]` defined (else "element might not be in domain"), and `Ok(s)` is what makes `.e.v` defined
(the record is a `Put`). The spec cannot say "one log read"; a scan of the log would also satisfy
it.

## Part 3 · `Recover`

Statement: given a store `c` (after a crash its keydir is empty and only its log counts), rebuild
the keydir from the log: `r.log == c.log && Ok(r)`. The second `ensures` is the crash theorem:
for every `Ok` store `s` with `Crash(s) == c`, `r == s`, so the recovered store is exactly the one
that crashed. It follows from the milestone `KeydirUnique`: two keydirs that are both right for one
log are equal.

### Replaying a log in a loop

**R3 · `assert s[..i + 1] == s[..i] + [s[i]];`** changes the **context**. The loop invariant
speaks of the prefix `s[..i]`; after a pass it is needed for `s[..i + 1]`. An append lemma (R2,
in the exercise `LogMapSnoc`) speaks of `s[..i] + [s[i]]`. The assert makes the two the same term,
so the lemma's fact becomes a fact about the next prefix. Placeholders: `s: seq<int>`, the running
stock `t`.

| Experiment | Verifier |
|---|---|
| probe `assert Tally(0, s[..i + 1]) == Tally(0, s[..i]) + s[i];` | ✗ unknown |
| off R3 `assert s[..i + 1] == s[..i] + [s[i]];` | ✗ invariant maintained `invariant t == Tally(0, s[..i])` |

The probe sits before the step: the lemma's fact is there, but about `s[..i] + [s[i]]`.

**R4 · `assert s[..|s|] == s;`** changes the **context**. After a loop up to `|s|` the invariant
speaks of `s[..|s|]`; the `ensures` speaks of `s`. Equal sequences, but `Tally(0, s[..|s|])` and
`Tally(0, s)` (in the exercise `KeydirOk(c.log[..|c.log|], kd)` and `KeydirOk(c.log, kd)`) are
different terms until the assert says so. Placeholders: `s: seq<int>`, `t: int`.

| Experiment | Verifier |
|---|---|
| probe `assert t == Tally(0, s);` | ✗ unknown |
| off R4 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures t == Tally(0, s)` |

### Worked combination

**W2 · R3 + R4 + W1:** replay the shelf's movements in one loop. Invariant: `t` is the stock of the
part already scanned. Body: W1 at the prefix and the next movement, then R3's step. After the
loop: R4's step. `Recover` has this shape: the invariant says the keydir is right for the part
already scanned, `LogMapSnoc` is the lemma, and a keydir update (as in `Write`, with position `i`)
replaces `t + s[i]`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant t == Stock(s[..i])` | ✗ postcondition `ensures t == Stock(s)` |
| off W2 `assert s[..i + 1] == s[..i] + [s[i]];` | ✗ invariant maintained `invariant t == Stock(s[..i])` |
| off W2 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures t == Stock(s)` |

### The recovered keydir is the lost one

**R5 · `assert forall x :: x in m1 ==> m1[x] == m2[x];`** changes the **context**. Two maps are
equal when they have the same keys and the same value at every key. Here the keys follow with no
step (both are the badges that swiped), but the verifier does not compare the values until the
assert asks for them key by key; each is `Latest(s, x)` (in the exercise `LastIndex(log, k)`).
Placeholders: `m1 m2: map<int, int>`, the badge log `s: seq<int>`, `Indexed(m, s)`: `m`'s keys are
the badges in `s`, each mapped to its latest swipe.

| Experiment | Verifier |
|---|---|
| probe `assert m1.Keys == m2.Keys;` | ✓ known |
| off R5 `assert forall x :: x in m1 ==> m1[x] == m2[x];` | ✗ postcondition `ensures m1 == m2` |

**R6 · `forall y | P(y) { L(y); }`** changes the **context**: it proves `L`'s `ensures` for every
`y` with `P(y)` at once. Dafny checks the body for an arbitrary such `y`, and when the body is a
single lemma call it takes that lemma's `ensures` as the conclusion, so no `ensures` clause is
needed on the statement. This is how a quantified `ensures` (`forall y :: P(y) ==> Q(y)`) is
proved when each instance needs a lemma. In the exercise `y` is a whole store `s` with
`Ok(s) && Crash(s) == c`, and the lemma is `KeydirUnique` at `c.log`, the rebuilt keydir and
`s.kd`. Placeholders: `m: map<int, int>` with `Indexed(m, s)`.

| Experiment | Verifier |
|---|---|
| off R6 `forall m2 \| Indexed(m2, s) { R5_same(m, m2, s); }` | ✗ postcondition `ensures forall m2 :: Indexed(m2, s) ==> m2 == m` |

## Part 4 · `Compact`

Statement: rewrite the log as one `Put` per live key, with a keydir for the new log: `Ok(s')`, the
same map (`Abs(s') == Abs(s)`), and `|s'.log| == |Abs(s)|` records (`|m|` is a map's number of
keys). The record count rules out tombstones and overwritten values: with as many records as live
keys, each key has exactly one record, a `Put`. The values come from the old keydir, as in `Get`.

### Draining a set

**R7 · `var k :| k in rest;` with a ghost set `done`** changes the **goal list**. `var k :| k in
rest` needs `rest != {}`, which the loop guard gives; afterwards `k` is some element of `rest` and
nothing else is known about it. A ghost set `done` of the elements already handled, with the
invariant that `rest` and `done` split the whole set (`rest !! done`: no common element), lets the
verifier count: `k` is not in `done`, so `|done + {k}| == |done| + 1`. Without the split, `done`
might already hold `k` and not grow. Each pass removes `k` from `rest`, which ends the loop: Dafny
guesses the measure `rest` (a set that shrinks) by itself. Placeholders: `lockers: set<int>`, the
output `out: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R7 `invariant rest !! done && rest + done == lockers` | ✗ postcondition `ensures \|out\| == \|lockers\|` · ✗ invariant maintained `invariant \|out\| == \|done\|` |
| off R7 `invariant \|out\| == \|done\|` | ✗ postcondition `ensures \|out\| == \|lockers\|` |
| probe `assert k !in done;` | ✓ known |

### Worked combination

**W3 · R7 + a map comprehension:** copy a locker map key by key. Invariant: the copy so far is `m`
restricted to the keys done, `map q | q in done :: m[q]`. R7's split keeps `done` inside `m`'s keys,
so `m[q]` is defined (without it: "element might not be in domain" at this invariant), and after
the loop it makes `done` all of `m`'s keys: the map equation then needs no step. `Compact` keeps
the same invariant with `LogMap(log)` for the copy and `Abs(s)` for `m`, next to `KeydirOk` of the
new log and keydir and R7's count; `LogMapSnoc` maintains the first two.

| Experiment | Verifier |
|---|---|
| off W3 `invariant n == map q \| q in done :: m[q]` | ✗ postcondition `ensures n == m` |
| probe `assert done == m.Keys;` | ✓ known |

## Traps

- **`LogMap` cannot be proved about by its own induction.** `LogMapSnoc` with the body "R1's step,
  then `LogMapSnoc(log[1..], r)`" fails with the postcondition error at `if |log| > 0`: `Fold`'s
  recursion starts from `Apply(map[], log[0])`, not from `map[]`. Prove the helper about
  `Fold(m, …)` for every `m` (R2, W1). Without `{:induction false}` on the helper, Dafny's
  automatic induction supplies the recursive call, and R1's step alone proves it.
- **`Abs`, `LogMap` and `KeydirOk` are ghost.** `if k in Abs(s) { r := Some(Abs(s)[k]); }` is
  rejected before verification ("assignment to non-ghost variable is not allowed in this context,
  because the statement is in a ghost context"), and `var v := Abs(s)[k];` makes `v` ghost, so
  appending a record built from it is rejected too ("ghost variables such as v are allowed only in
  specification contexts"). Read values through the keydir: `s.log[s.kd[k]].e.v`.
- **Test `k in s.kd` before `s.kd[k]`.** Otherwise "element might not be in domain".
- **The keydir points at the new record's position.** That is `|s.log|` *before* the append (the
  new log's last index). `|s.log| + 1`, or in `Compact` updating the keydir with `|log|` after
  `log := log + […]`, breaks `KeydirOk`'s forall.
- **A `Del` removes the key from the keydir.** Keeping it fails `KeydirOk`'s first conjunct: the
  keydir holds only live keys.
- **Map equality needs the values.** Equal key sets are not enough: `KeydirUnique` needs R5's assert.
- **The split invariant needs both halves.** With only `rest + done == …`, the count invariant is
  not maintained (`k` might already be in `done`); with only `rest !! done`, `Abs(s)[q]` is not
  known to be defined and the loop's end does not give all the keys.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a front-recursive function on `s + [x]` | `assert (s + [x])[1..] == s[1..] + [x];` | R1 |
| an append lemma for a fold with an accumulator | state it for every start `m`; recursive call at `Apply(m, s[0])` | R2 |
| the same lemma from the fixed start | one call of the general lemma at `map[]` | W1 |
| own induction only | `lemma {:induction false} L(…) decreases \|log\|` | R2 |
| a lemma's fact about `s[..i] + [s[i]]` for the invariant at `i + 1` | `assert s[..i + 1] == s[..i] + [s[i]];` | R3 |
| turn `s[..\|s\|]` into `s` after the loop | `assert s[..\|s\|] == s;` | R4 |
| replay a sequence into a running result | `for i := 0 to \|s\| invariant t == F(s[..i])` + R3 + R4 | W2 |
| two maps are equal | same keys (often automatic) + `assert forall k :: k in m1 ==> m1[k] == m2[k];` | R5 |
| prove `ensures forall y :: P(y) ==> Q(y)` with a lemma | `forall y \| P(y) { L(y); }` | R6 |
| visit every element of a set | `while rest != {} { var k :\| k in rest; … rest := rest - {k}; }` | R7 |
| count what was visited | `ghost var done`, `invariant rest !! done && rest + done == S`, `invariant \|out\| == \|done\|` | R7 |
| "the map so far" | `invariant n == map q \| q in done :: m[q]` | W3 |
| read a live key's value in code | `if k in s.kd { … s.log[s.kd[k]].e.v … }` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
