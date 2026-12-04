# E116 · Losers at a crash: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function, lemma or method **Rn**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with `requires`/`ensures`, datatypes and their fields,
sequences, set literals and `x in s`. **New here:** a set comprehension over the positions of a
sequence, built in compiled code; a named function result in an `ensures`; an `ensures` that is
an iff (`<==>`), and its two directions; a `ghost predicate` with `exists` in the spec of a
compiled function; and the transaction-history model that every problem of this topic shares.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the error it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E116` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the set built on that line breaks the `ensures`: it has a member it should not have (a filter is missing), or misses one it should have (a part is missing) | the missing filter condition (R1) or the missing part of the set (R2) |
| the result of a set comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'x' | the comprehension ranges over a type with infinitely many values (`int`, `nat`) and nothing in its range bounds the variable | range over the positions of a sequence (`0 <= i < \|s\|`) or its members (`x in s`), and collect `F(i)` (R1, R3) |
| a call to a ghost predicate is allowed only in specification contexts | compiled code (here: a compiled function's body) calls a `ghost predicate` | test the facts it stands for directly, or let the range make it true (R3) |
| assertion might not hold | the asserted fact is not known there (or is false) | the step that would supply it |

---

## Part 1 · `Losers`

Statement: a database runs **transactions** (txns), each named by a `TxId` `t: nat`, on keys
`k: nat` holding `int` values. Its **history** `h: seq<Op>` lists the operations in the order
they ran, so `h[i]` ran at time `i`: `Read(t, k)`, `Write(t, k, v)` (txn `t` wrote value `v` to
key `k`), `Commit(t)` (`t` finished, and its writes must survive) and `Abort(t)` (`t` finished
and was rolled back). The field `.t` belongs to every constructor, so `h[i].t` is always legal:
it is the txn that ran operation `i`. `Started(h, t)` says some operation of `h` belongs to `t`.
The system then **crashes**. When it restarts, ARIES-style recovery first runs an **analysis**
pass over the log, which finds the txns that were still running at the crash: they started and
neither committed nor aborted. These are the **losers**, and recovery must undo their writes.
`Losers(h)` is that set. It is a compiled `function` (code that can run), its result is named `L`
in the signature, and its one `ensures` pins it completely: `t in L` exactly when `t` started
and `Commit(t)` and `Abort(t)` are not in `h`. Later problems of this topic declare the same
`Op` again, byte for byte, and add the log, the disk and the crash itself.

### Building a set from a sequence

**R1 · `set i | 0 <= i < |s| && C(i) :: F(i)`** (a set comprehension over the positions of a
sequence) changes the **context**: `y` is a member exactly when `y == F(i)` for some `i` with
`0 <= i < |s|` and `C(i)`. The bound on `i` makes the set finite, so compiled code may build it;
an unbounded range (`set x: int | x > 0`) is rejected before verification. Each filter condition
`C(i)` is all the verifier knows about the members it picked, so a property of every member
needs its filter. A member needs a position that picks it, and the verifier tries only terms
already in the proof: on a literal sequence, name the position first. Ranging over the members
of a sequence (`set x | x in s && …`) is bounded too. Placeholders: `s: seq<int>`,
`R1_Positives(s)` (the positive elements of `s`), the lemma `R1_member()` and the method
`R1_ranges(s)` for the probes.

| Experiment | Verifier |
|---|---|
| off R1 `&& s[i] > 0` | ✗ postcondition `ensures forall x :: x in R1_Positives(s) ==> x > 0` |
| off R1 `assert [3, 7][1] == 7;` | ✗ postcondition `ensures 7 in R1_Positives([3, 7])` |
| probe `var bad := set x: int \| x > 0;` | ✗ "the result of a set comprehension must be finite" |
| probe `var ok := set x \| x in s && x > 0;` | ✓ known |

Without the filter, `R1_Positives` collects every element, and the error points at the set.
Without the `assert` in `R1_member`, `7` is a member, but nothing in the proof mentions
`[3, 7][1]`, the term that shows it.

### Saying exactly which elements

**R2 · a named result `function F(..): (r: T)` with `ensures forall x :: x in r <==> P(x)`**
changes the **goal list**. In the `ensures`, `r` stands for the function's value; a caller sees
`F(..)` in its place. `<==>` binds more weakly than `&&`, `||` and `==>`, so the right side is
all of `P(x)`. An iff is two goals: every member satisfies `P` (`==>`: the set is not too big)
and every `x` with `P(x)` is a member (`<==`: the set is not too small). A missing filter breaks
the first (R1); a missing part of the set breaks the second. Placeholders: `a b: seq<int>`,
`R2_Both(a, b)` (the elements of either), the lemma `R2_callers(a, b)` for the probe.

| Experiment | Verifier |
|---|---|
| off R2 `+ (set j \| 0 <= j < \|b\| :: b[j])` | ✗ postcondition `ensures forall x :: x in r <==> x in a \|\| x in b` |
| probe `assert forall x :: x in b ==> x in R2_Both(a, b);` | ✓ known |

Without the step the set holds only `a`'s elements: the `<==` direction fails for an element of
`b`. The probe is a caller's view: the `ensures` with `R2_Both(a, b)` for `r`.

### A ghost predicate in the spec

**R3 · a `ghost predicate` with `exists` in a compiled function's `ensures`** changes the
**context** and the **goal**. Where it is assumed (the `<==` direction starts from
`Mentioned(log, n)`), the `exists` hands the verifier a position `i` with `log[i].id == n`: the
witness that `R1_member` had to write by hand. Where it is a goal (the `==>` direction), the
member's own position is the witness. So `R3_Ids` needs no step. Code may not call a ghost
predicate, and a comprehension may not range over every `n: nat` that satisfies it, so the
positions of the sequence are the range. Placeholders: the guide's
`datatype Ev = Ping(id: nat) | Ack(id: nat)`, `log: seq<Ev>`, `R3_Ids(log)` (every id in the
log), the lemma `R3_witness(log, n)`, the compiled `R3_HasThree(log)` and the method
`R3_ranges(log)` for the probes.

| Experiment | Verifier |
|---|---|
| probe `assert n in (set i \| 0 <= i < \|log\| :: log[i].id);` | ✓ known |
| probe `Mentioned(log, 3) \|\|` | ✗ "a call to a ghost predicate is allowed only in specification contexts" |
| probe `var bad := set n: nat \| Mentioned(log, n);` | ✗ "the result of a set comprehension must be finite" |

The first probe runs under `requires Mentioned(log, n)`: the witness comes from the `exists`,
with no step. The second puts a ghost call into a compiled body; the third is the comprehension
over ids that is the natural first try, rejected before verification.

### Worked combination

**W1 · R1 + R2 + R3:** the requests still unanswered, the ids pinged and never acked. Range over
the positions of `log` (R1, R3), filter on the conditions of the `ensures` at `log[i].id` (R1),
and the iff (R2) needs no further step.

| Experiment | Verifier |
|---|---|
| off W1 `&& Ack(log[i].id) !in log` | ✗ postcondition `ensures forall n :: n in r <==> Pinged(log, n) && Ack(n) !in log` |

`Losers` is W1 with every operation counting as a start (no `Ping?` test: `Started` asks only
for some operation of `t`), and with two ways to finish instead of one.

## Traps

- **Range over positions, not ids.** `set t: nat | Started(h, t) && …` reads like the
  `ensures`, but it is rejected before verification: "the result of a set comprehension must be
  finite". Range over `i` with `0 <= i < |h|` and collect `h[i].t`.
- **`Started` is ghost.** Testing `Started(h, h[i].t)` in the filter is rejected: "a call to a
  ghost predicate is allowed only in specification contexts". It is not needed either: position
  `i` is an operation of `h[i].t`.
- **Both finishes count.** With only the `Commit` test, or only the `Abort` test, an ended txn
  stays in the set: "a postcondition could not be proved on this return path" at the set,
  related location the `ensures`. ARIES undoes only the txns still running at the crash.
- **Members work too.** `set op | op in h && Commit(op.t) !in h && Abort(op.t) !in h :: op.t`
  also verifies: `op in h` bounds `op` just as `0 <= i < |h|` bounds `i`.
- **`<==>` binds weakest.** `t in L <==> Started(h, t) && Commit(t) !in h && Abort(t) !in h`
  compares `t in L` with the whole conjunction, so it fixes `L` exactly: the stub `{}` fails it
  as soon as one txn is still running.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a set built from a sequence, in compiled code | `set i \| 0 <= i < \|s\| && C(i) :: F(i)` | R1 |
| the same, ranging over members | `set x \| x in s && C(x) :: F(x)` | R1 |
| every member has property `P` | put `P` (at `F(i)`) in the filter | R1 |
| show a value is a member | mention the position: `assert s[1] == 7;` before `7 in …` | R1 |
| name the result in the spec | `function F(..): (r: set<T>) ensures … r …` | R2 |
| "exactly these elements" | `ensures forall x :: x in r <==> P(x)`: not too big (`==>`), not too small (`<==`) | R2 |
| a property for specs only | `ghost predicate P(..) { exists i :: … }`; never called by code | R3 |
| the txns still running at a crash | started, and neither `Commit(t)` nor `Abort(t)` in `h` | W1 |
| the error for an unbounded range | "the result of a set comprehension must be finite" | R1, R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
