# M182 · Oblivious table lookup: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sequences
and slices, ghost functions (M020), classes with fields and `modifies`. **New here:** a ghost trace
as the specification of what an attacker observes, calls to a method that `modifies` an object and
what is known after them, `old(...)` in a loop invariant, an invariant that holds only from some
pass on, a boolean accumulator stated as an `<==>` with no early exit, and a lemma that returns
witnesses.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M182` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that return does not imply that `ensures`; at a `return` inside the loop, the trace is too short | an invariant that carries the missing fact through the loop (R2, R3, R4); no early exit |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | an invariant about the start trace (`old`, R2), or one that holds only after some pass (R3) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | reads in the order the trace function lists them; an `<==>` stated pointwise (R4) |
| variable 'v', which is subject to definite-assignment rules, might be uninitialized here | an invariant mentions an out-parameter that is not assigned before the loop | give it a start value before the loop |
| out-parameter 'v', which is subject to definite-assignment rules, might be uninitialized at this return point | at the method's end (the closing brace) some path has not assigned the out-parameter; it comes together with the row above when the start value is missing | the same: a start value before the loop |
| out-parameter 's', which is subject to definite-assignment rules, … in a lemma with `returns` | the lemma has not chosen its witness | assign every out-parameter (R5) |
| a call to a ghost function is allowed only in specification contexts | compiled code calls `Cells()` or `Trace()` | get values with `Read`; the ghost functions belong in the specs |

---

## Part 1 · `Lookup`

Statement: the table is public (the attacker may choose it) and the index `secret` is the secret.
Return cell `secret` of the table, `v == m.Cells()[secret]`, and leave the trace
`old(m.Trace()) + Scan(m.Len())`: one read of every address, in order, whatever `secret` is.

**The leakage model** (address trace only): the attacker sees which addresses are read and in
what order, nothing else. `Read` is the only way compiled code gets a value, and the only thing
that appends to the trace. The fields that hold the cells and the trace are on the `BANNED` line,
so the only view of them outside the frozen class is through `Read` and the ghost functions
`Cells()` and `Trace()`. Branches and time are not observed, so `if i == secret { v := x; }`
leaks nothing in this model (on real hardware a branch can leak through timing and the branch
predictor; then the keep step would be an arithmetic mask).

### Calling the primitive

**R1 · a call `a := s.Poll(c);` to a method with `modifies this`** changes the **context**:
`Poll`'s `ensures` become known, with `old` meaning the state just before the call, and every
other fact about the object's mutable fields is forgotten. A ghost function of a `const` field
(`Readings()` in the guide, `Cells()` in the exercise) cannot change, so what was known about it
stays known. `old(e)` in the calling method means `e` at that method's start, so the log is
described from there, not from `[]`. Placeholders: a `Sensor s` with fixed readings
`s.Readings()`, a ghost log of polled channels `s.Polls()`, and `Poll(c)` returning channel `c`'s
reading and appending `c` to the log.

| Experiment | Verifier |
|---|---|
| probe `assert a == s.Readings()[0];` | ✓ known |
| probe `assert s.Polls() == old(s.Polls()) + [0, 1];` | ✓ known |
| probe `assert a == s.Readings()[0] && b == s.Readings()[1];` | ✓ known |
| probe `assert s.Polls() == [0, 1];` | ✗ unknown |

The first probe sits after the first poll, the others after the second. The third is the point
of `const`: the second `Poll` modified `s`, and the first reading is still known. The last is
the point of `old`: nothing says the log was empty when the method started.

### The trace invariant

**R2 · a log invariant `invariant s.Polls() == old(s.Polls()) + From(0, i)`** changes the **goal
list**. A loop whose body calls a `modifies s` method forgets `s`'s ghost log at the loop head, so
the log needs its own invariant: "the log is what it was at the method's start, plus the entries
of the passes done so far". The `old(...)` matters: the log need not be empty when the method
starts. One pass appends one entry, and the verifier extends a comprehension (`From(0, i)` here,
`Scan(i)` in the exercise) or a function that adds at the end (`Pairs(n, i)`) to `i + 1` by
itself. Placeholders: `From(m, n)` = `[m, m + 1, …, m + n - 1]`; `n <= s.Count()`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant s.Polls() == old(s.Polls()) + From(0, i)` | ✗ postcondition `ensures s.Polls() == old(s.Polls()) + From(0, n)` |
| probe `invariant s.Polls() == From(0, i)` | ✗ invariant on entry `invariant s.Polls() == From(0, i)` |

### Keeping one value from a full scan

**R3 · a value-capture invariant `invariant i > k ==> r == s[k]`** changes the **goal list**. The
loop visits every index and keeps the one at `k`. Before the pass at `k`, `r` still holds its
start value, so `r == s[k]` on its own is false on entry; the implication says it holds from the
pass after `k` on, and at the end (`i = |s| > k`) it is the postcondition. Placeholders:
`s: seq<int>`, `k < |s|`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant i > k ==> r == s[k]` | ✗ postcondition `ensures r == s[k]` |
| probe `invariant r == s[k]` | ✗ invariant on entry `invariant r == s[k]` |

### Worked combination

**W1 · R1 + R2 + R3:** return the reading of channel `k` while polling channels `0 .. n - 1` in
order, so the log does not depend on `k`. Invariants: the log is the start log plus the channels
polled so far (R2); once the pass at `k` is done, `r` holds its reading (R3). Body: poll channel
`i`, and keep the result when `i == k`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant s.Polls() == old(s.Polls()) + From(0, i)` | ✗ postcondition `ensures s.Polls() == old(s.Polls()) + From(0, n)` |
| off W1 `invariant i > k ==> r == s.Readings()[k]` | ✗ postcondition `ensures r == s.Readings()[k]` |

The exercise is W1 with every address read (`n` is `m.Len()`) and `Scan` for the log.

## Part 2 · `CtEqual`

Statement: the first `n` cells are secret (a MAC tag, say) and the attacker supplies at most the
next `n` (its guess). Say whether the first `n` cells equal the next `n`,
`eq <==> m.Cells()[..n] == m.Cells()[n..2 * n]`, and leave the trace `old(m.Trace()) + Pairs(n, n)`:
for each `i` in order, a read of `i` then a read of `n + i`. The trace is fixed by `n`, so the
comparison cannot stop at the first mismatch. In this model the attacker learns exactly how far an
early-exit `memcmp` got, that is, how long a prefix of the secret its guess got right.

### A flag over all pairs

**R4 · an "iff" accumulator `invariant eq <==> forall j :: 0 <= j < i ==> s[j] == t[m + j]`**
changes the **goal list**. A flag updated by `eq := eq && test;` on every pass is true exactly when
every test so far passed. Both directions are needed: the postcondition is an `<==>`, and
`eq ==> …` alone also allows a flag that is always false. State it pointwise, one pair of elements
per index: a postcondition that compares slices (`s == t[m..m + |s|]`) then follows element by
element with no step. When nothing is logged, leaving the loop at the first mismatch is still
correct (the probe, which leaves with `break`): the flag is already false. Placeholders: `s t: seq<int>`, an offset `m` with
`m + |s| <= |t|`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant eq <==> forall j :: 0 <= j < i ==> s[j] == t[m + j]` | ✗ postcondition `ensures eq <==> s == t[m..m + \|s\|]` |
| probe `if !eq { break; }` | ✓ known |

### Worked combination

**W2 · R1 + R2 + R4:** do the readings of channels `m .. m + n - 1` equal the public pattern `t`?
Poll every one of those channels, mismatch or not, so the log depends on `m` and `n` only.
Invariants: the log is the start log plus the channels polled so far (R2); `eq` says whether
every pair compared so far matched, pointwise (R4). Body: poll channel `m + i`, then fold the test
into `eq`. Here an early exit (the probe, with `return`) breaks the log.

| Experiment | Verifier |
|---|---|
| off W2 `invariant s.Polls() == old(s.Polls()) + From(m, i)` | ✗ postcondition `ensures s.Polls() == old(s.Polls()) + From(m, n)` |
| off W2 `invariant eq <==> forall j :: 0 <= j < i ==> t[j] == s.Readings()[m + j]` | ✗ postcondition `ensures eq <==> t == s.Readings()[m..m + n]` |
| probe `if !eq { return; }` | ✗ postcondition `ensures s.Polls() == old(s.Polls()) + From(m, n)` |

The exercise is W2 with the pattern replaced by the second half of the table: two reads per pass
(address `i`, then `n + i`) and `Pairs` for the log.

## Part 3 · `EarlyExitLeaks`

Statement: the early-exit compare leaks. `EarlyExit(s, n, i)` models it on a table with cells `s`,
from pair `i` on: a pair is its answer (`.0`) and the trace of its reads (`.1`), and it stops at the
first mismatch. Return a length `n` and two tables `s` and `t` of `2 * n` cells with the same guess
(`s[n..] == t[n..]`), the same answer and different traces. Everything the attacker knows or is
told is the same, so only the secret can explain the difference. `CtEqual`'s trace, `Pairs(n, n)`,
allows no such pair.

### Giving witnesses

**R5 · witnesses `t := [0, 7];` in a lemma with `returns`** change the **goal**. "There are inputs
with …" is written as a lemma that returns the inputs, and its `ensures` say what they must satisfy.
Once the out-parameters are concrete sequences, each `ensures` is about concrete values, and the
verifier evaluates the recursive function on short ones by itself. Placeholders: `Find(s, k, i)`
searches `s` for `k` from index `i` on, stops at the first hit, and returns whether it found `k` and
the log of the indices it looked at. Before the step `s` and `t` are both `[7, 0]`.

| Experiment | Verifier |
|---|---|
| off R5 `t := [0, 7];` | ✗ postcondition `ensures Find(s, 7, 0).1 != Find(t, 7, 0).1` |
| probe `assert Find(s, 7, 0).1 == [0];` | ✓ known |
| probe `assert Find(t, 7, 0).1 == [0, 1];` | ✓ known |
| probe `t := [0, 0];` | ✗ postcondition `ensures Find(s, 7, 0).0 == Find(t, 7, 0).0` |

The exercise is R5 with a compare in place of a search: it runs longest when the mismatch is last.

## Traps

- **The ghost functions stay in the specs.** `v := m.Cells()[secret];` is rejected before
  verification ("a call to a ghost function is allowed only in specification contexts"), and
  `v :| v == m.Cells()[secret];` too ("non-ghost variable cannot be assigned a value that depends
  on a ghost"). Values come from `Read`.
- **Reading only the secret address leaks it.** `v := m.Read(secret);` with no loop returns the
  right value, but the trace is `[Rd(secret)]`, and the trace postcondition fails. So does
  leaving the scan right after the pass at `secret`, at that `return`. Keeping the loop but
  calling `Read` only when `i == secret` breaks the trace invariant instead ("not maintained").
- **Early exit leaks.** In `CtEqual`, leaving the loop at the first mismatch gives a trace whose
  length tells the attacker where the mismatch is: "a postcondition could not be proved on this
  return path" at the `return`, on the trace postcondition. Fold every comparison into `eq`.
- **Witnesses that do not separate the traces.** With one pair (`n = 1`) the early-exit compare always
  reads both cells, so `EarlyExitLeaks` fails on the `.1` clause. A right secret and a wrong one
  fail on the `.0` clause: the answers differ, and the answer is not the leak.
- **The read order is part of the trace.** Reading `n + i` before `i` gives the same answer, but
  the trace invariant is "not maintained": the trace function lists `Rd(i)` first.
- **The trace at the start need not be empty.** An invariant that describes the trace from `[]`
  fails "on entry". Describe it from `old(m.Trace())`, or from a snapshot
  `ghost var t0 := m.Trace();` taken before the loop.
- **The value is not there before the pass at `secret`.** An unconditional value invariant fails
  "on entry" (R3).
- **Comparing slices in the flag invariant.** Taking the postcondition and replacing `n` by `i`
  gives an invariant that compares two slices of the table; one pass does not keep it ("this
  invariant could not be proved to be maintained by the loop"): the verifier does not split the
  slice that starts at `n` into the old slice plus one element. The pointwise form (R4) needs no
  step.
- **`<==>`, not `==>`.** A flag invariant with only one direction lets the postcondition fail on
  its "if" side.
- **Start values.** An out-parameter mentioned in an invariant must be assigned before the loop.
  Without it you get two errors: "might be uninitialized here" on the invariant and "might be
  uninitialized at this return point" at the closing brace.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| get a value in code | `var x := m.Read(i);` (needs `i < m.Len()`; appends `Rd(i)`) | R1 |
| the trace after a loop of reads | `invariant m.Trace() == old(m.Trace()) + F(i)` with `F` the trace function | R2 |
| the trace at the method's start | `old(m.Trace())`, or `ghost var t0 := m.Trace();` before the loop | R2 |
| keep the value at index `k` from a full scan | `if i == k { r := x; }` and `invariant i > k ==> r == …` | R3 |
| a flag that says "every pair so far matched" | `eq := eq && x == y;` and `invariant eq <==> forall j :: 0 <= j < i ==> …` | R4 |
| a slice-equality postcondition from a pointwise invariant | nothing: sequence equality is proved element by element | R4 |
| no early exit | no `return` or `break` in the loop: the trace must not depend on the data | W2 |
| show that inputs with a property exist | a lemma with `returns`, and one assignment of concrete values | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
