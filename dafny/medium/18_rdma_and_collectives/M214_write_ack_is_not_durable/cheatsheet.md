# M214 · WRITE completion is not durability: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes, update syntax `s.(f := v)` and
`match`, sequences, slices `s[k..]` and `s + [v]`, `exists`, and a recursive lemma call as an
induction hypothesis (M209). **New here:** a fold that peels off the FIRST element and passes an
accumulator on (so the induction hypothesis is at a changed argument), sequence extensionality on
the tail of an append, rewriting one sequence term into an equal one, a state machine
`Init`/`NextStep`/`Next` with a step datatype, naming the step label with `:|` and splitting on it
with `match`, shifting an existential witness by one position, and a witness state for an `exists`
over states.

**The domain in one paragraph.** An RDMA WRITE copies bytes from the client into a memory region of
the server without involving the server's CPU. On an RC (reliable connected) queue pair, the WRITE's
completion at the client means the server's NIC acknowledged it: the data is *placed* (in this
model, visible to every later read; real IBTA 1.5 FLUSH also has a "global visibility" type, because
an ACK alone does not promise the server's CPU sees the bytes), but it may still sit in the NIC or
in a volatile cache in front of persistent memory (PM). If the power fails, it can be lost. IBTA 1.5
added a FLUSH verb (persistence placement): when the FLUSH completes, every earlier WRITE on that QP
is in PM. The exercise models one RC QP in RTS (the other QP states RESET, INIT, RTR, ERR and the
seven ModifyQP edges are listed in the GOAL and are not used), RDMA WRITE and FLUSH only, 8-byte
cells written atomically, and a crash as "an arbitrary subset of the pending writes reached PM, in
issue order", written as a mask. Not modeled: READ, SEND, atomics, work requests completed with
flush error in ERR, memory windows, zero-length requests. The channel is abstracted away (RC
delivers in order, exactly once), so a WRITE executes and completes in one step.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M214` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on this path the verifier lacks a fact: the induction hypothesis, a rewritten tail, or a witness for an `exists` | the recursive call (R1), the extensionality asserts (R2, R3), or a witness assert (R5, R6) |
| Related location: this proposition could not be proved | points into the body of a predicate (`Inv`, `KeptWrite`) at the part that does not hold | the fact that part needs |
| assertion might not hold | the asserted fact is not known there | the step that would supply it; for a witness assert, check the position (R5) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `var j :\| P(j);` where `exists j :: P(j)` is not known | the call that gives the `exists` (the induction hypothesis, R1); not a trigger |
| unresolved identifier: st | a `match st` with no `st` declared | `var st :\| NextStep(s, s', st);` first (R4) |

---

## Part 1 · `ApplyWSnoc`

Statement: applying one more write `w` at the END of the list, with one more mask bit `keep`, is
one more `ApplyOne` after the whole fold. `ApplyW` peels off the FIRST write and passes the updated
memory on, so this needs an induction. The lemma carries `{:induction false}`: Dafny assumes no
induction hypothesis for you.

### Induction with an accumulator

**R1 · a recursive call at a changed first argument** changes the **context**. A fold such as
`HiScore` (or `ApplyW`) that peels off the first element hands the shorter list a *new* starting
value: `HiScore(b, xs, c)` is `HiScore(Bump(b, xs[0], c[0]), xs[1..], c[1..])`. With
`{:induction false}`, the call `L(Bump(b, xs[0], c[0]), xs[1..], c[1..])` is the induction
hypothesis at exactly that starting value; a call at `b` would be about a fold that never happens.
That is why the lemma is stated for every starting value. Placeholders: `b: int`,
`xs: seq<int>`, `c: seq<bool>` with `|c| == |xs|`.

| Experiment | Verifier |
|---|---|
| probe `assert Bump(b, xs[0], c[0]) <= HiScore(Bump(b, xs[0], c[0]), xs[1..], c[1..]);` | ✗ unknown |
| off R1 `R1_at_least(Bump(b, xs[0], c[0]), xs[1..], c[1..]);` | ✗ postcondition `ensures b <= HiScore(b, xs, c)` |

The probe sits before the call: nothing is known about the shorter fold until the call.

### The tail of an append

**R2 · `assert (xs + [x])[1..] == xs[1..] + [x];`** changes the **context**. Unfolding
`HiScore(b, xs + [x], c + [k])` one level gives a call on `(xs + [x])[1..]` and `(c + [k])[1..]`.
The hypothesis (the R1 call) is about `xs[1..] + [x]` and `c[1..] + [k]`. The verifier does not see
by itself that these are the same sequences. Each assert makes it compare them element by element
(extensionality); afterwards the unfolded call and the hypothesis are about the same terms. The
list and the mask each need their own assert. The first element `(xs + [x])[0] == xs[0]` is known
without a step. Placeholders: as R1, plus `x: int`, `k: bool`.

| Experiment | Verifier |
|---|---|
| probe `assert (xs + [x])[0] == xs[0];` | ✓ known |
| off R2 `assert (xs + [x])[1..] == xs[1..] + [x];` | ✗ postcondition `ensures HiScore(b, xs + [x], c + [k]) == Bump(HiScore(b, xs, c), x, k)` |
| off R2 `assert (c + [k])[1..] == c[1..] + [k];` | ✗ postcondition `ensures HiScore(b, xs + [x], c + [k]) == Bump(HiScore(b, xs, c), x, k)` |

`R2_snoc` is `ApplyWSnoc`'s shape on the arcade: R2's two asserts, then R1's call.

## Part 2 · `InvStep`

Statement: if `Inv(s)` holds and `Next(s, s')`, then `Inv(s')`. `Inv(s)` says the visible memory is
the persistent memory with every pending write applied (the all-true mask). `Next` says only that
SOME step label works.

### Rewriting a term into an equal one

**R3 · `assert AllYes(n + 1) == AllYes(n) + [true];`** changes the **context**. Two sequence terms
built differently are different terms to the verifier, even when they are equal: a fact about
`HiScore(.., AllYes(n) + [true])` (what R2's lemma gives) says nothing about
`HiScore(.., AllYes(n + 1))` (what the invariant mentions). The assert is proved element by element
with no help, and afterwards the verifier rewrites one into the other inside any function.
`AllYes` is built like the exercise's `AllTrue`. Placeholders: `b: int`, `xs: seq<int>`, `x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert \|AllYes(\|xs\| + 1)\| == \|xs\| + 1;` | ✓ known |
| off R3 `assert AllYes(\|xs\| + 1) == AllYes(\|xs\|) + [true];` | ✗ postcondition `ensures HiScore(b, xs + [x], AllYes(\|xs\| + 1)) == HiScore(b, xs + [x], AllYes(\|xs\|) + [true])` |

### Which step was taken

**R4 · `var st :| NextStep(s, s', st);` then `match st`** changes the **context**. `Next(s, s')` is
`exists st :: NextStep(s, s', st)`. The such-that names one such label, and the `match` splits on
it: in `case Play(x) =>` the verifier knows `g'` is `g` after `Play(x)`, and `x` is a name you can
pass to a lemma. In the guide `st` is declared first (as `Save`) only so the file still resolves
with the step off; in your proof write `var st :| NextStep(s, s', st);`. Placeholders: the arcade
`g g': Arcade` with `GInv(g)` and `GNext(g, g')`.

| Experiment | Verifier |
|---|---|
| off R4 `st :\| GNextStep(g, g', st);` | ✗ postcondition `ensures GInv(g')` |

With the step off, `st` is `Save` and the `Save` case is checked against a `g'` the verifier knows
nothing about.

## Part 3 · `NoThinAir`

Statement: after applying the masked writes `ws` to `pm`, cell `a` holds `pm[a]`, or the value of
some write at a position `i` that went to `a` and that the mask kept (`KeptWrite(ws, mask, i, a, v)`).
With `pm = s.persistent` and `ws = s.pending` this is the crash memory `Crash(s, mask)`: a crash
never invents a value. `{:induction false}` again: the induction is yours.

### Moving a witness

**R5 · shifting a witness from the tail to the whole list** changes the **context**. A known
`exists j :: Counted(xs[1..], c[1..], j, v)` is about positions in the tail. Name `j` with `:|`.
Position `j` of `xs[1..]` is position `j + 1` of `xs`, so assert the predicate at `j + 1` in the
whole list: that is the term the new `exists` needs (the verifier never invents a witness).
Placeholders: `xs: seq<int>`, `c: seq<bool>`, nonempty, a value `v`.

| Experiment | Verifier |
|---|---|
| probe `assert Counted(xs, c, j, v);` | ✗ unknown |
| off R5 `assert Counted(xs, c, j + 1, v);` | ✗ postcondition `ensures exists i :: Counted(xs, c, i, v)` |

### Worked combination

**W1 · R1 + R5:** "the high score is the starting best, or the score of a counted game". Induction
with the call at the best the first game leaves, `b2 = Bump(b, xs[0], c[0])` (R1, unmarked here).
Then name the final value `v` and split, as two separate cases `if v != b2 { … } else if v != b
{ … }`: `v` differs from `b2`, so the hypothesis gives a counted game in the tail, shifted by one
(R5); `v` equals `b2` but not `b`, so the first game set it, and position 0 is the witness; `v`
equals `b`, and there is nothing to show. `NoThinAir` has exactly this shape, with `pm2` for `b2`.

| Experiment | Verifier |
|---|---|
| off W1 `assert Counted(xs, c, j + 1, v);` | ✗ postcondition `ensures HiScore(b, xs, c) == b \|\| exists i :: Counted(xs, c, i, HiScore(b, xs, c))` |
| off W1 `assert Counted(xs, c, 0, v);` | ✗ postcondition `ensures HiScore(b, xs, c) == b \|\| exists i :: Counted(xs, c, i, HiScore(b, xs, c))` |

The call is not a marked step here, because without it the `:|` line fails ("cannot establish the
existence of LHS values…") and its follow-on errors fill Dafny's five-error limit.

## Part 4 · `AckedWriteCanBeLost`

Statement: from a one-cell PM holding 0 (and nothing pending), there is a state `s1` reached by
`Write(0, 1)` whose visible memory is `[1]` (the WRITE completed, a read would see 1) and a crash
mask that leaves PM `[0]`: the acknowledged write is gone.

### A witness state

**R6 · a witness for an `exists` over states and masks** changes the **context**. Build the state
with its constructor (`var g1 := Arcade(5, 0, [5]);`), then assert the fact that mentions the
second witness. The verifier works out a step predicate on concrete values by itself, but it never
invents the mask `c`, and it does not evaluate `HiScore` at a `c` it was never shown. The assert
names `[false]` and makes it evaluate the fold there. Placeholders: `g0 == Arcade(0, 0, [])`, the
game `Play(5)`.

| Experiment | Verifier |
|---|---|
| probe `assert GNextStep(g0, g1, Play(5));` | ✓ known |
| off R6 `assert HiScore(g1.saved, g1.unsaved, [false]) == 0;` | ✗ postcondition `ensures exists g1, c :: GNextStep(g0, g1, Play(5)) && g1.screen == 5` |

## Traps

- **`{:induction false}` on `ApplyWSnoc` and `NoThinAir`.** Without it Dafny adds an induction
  hypothesis of its own: `ApplyWSnoc` would then verify with R2's two asserts and no call, and you
  would never see where the hypothesis comes from. With the attribute, the only induction
  hypothesis is your recursive call (R1).
- **The hypothesis is at the memory after the first write.** `ApplyW(pm, ws, mask)` continues from
  `ApplyOne(pm, ws[0], mask[0])`, not from `pm`. A call `ApplyWSnoc(pm, ws[1..], …)` verifies as a
  statement but is about a fold that never happens, and the postcondition still fails (R1).
- **One extensionality assert per sequence.** The list `ws + [w]` and the mask `mask + [keep]` are
  two sequences; with only one of the two asserts the postcondition fails (R2).
- **`AllTrue(n + 1)` is not textually `AllTrue(n) + [true]`.** `ApplyWSnoc` gives a fact about the
  second; `Inv(s')` mentions the first. Assert their equality (R3).
- **`Next` hides the step.** Without `var st :| NextStep(s, s', st);` you have no `a` and `v` to pass
  to `ApplyWSnoc`. `match st` with no `st` declared is rejected before verification (R4).
- **`FlushIsDurable` is given, and that is the point of the contrast.** After a completed FLUSH the
  pending list is empty, so every crash gives `visible`. After a completed WRITE it is not, and
  `AckedWriteCanBeLost` shows a crash that loses it: an ACK means placed, not durable.
- **The witness of `NoThinAir` moves by one.** Position `j` of `ws[1..]` is position `j + 1` of
  `ws`; asserting `KeptWrite` at `j` fails (R5).
- **The crash mask must have the pending list's length.** `|mask| == |s1.pending|` is part of the
  goal: with one pending write, the mask that keeps nothing is `[false]`, not `[]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a first-element fold with an accumulator | `if \|ws\| > 0 { L(ApplyOne(pm, ws[0], mask[0]), ws[1..], mask[1..], …); }` | R1 |
| unfold the fold on `ws + [w]` | `assert (ws + [w])[1..] == ws[1..] + [w];` and the same for the mask | R2 |
| make two equal sequence terms interchangeable | `assert AllTrue(n + 1) == AllTrue(n) + [true];` | R3 |
| name the step label behind `Next` | `var st :\| NextStep(s, s', st); match st case Write(a, v) => … case Flush =>` | R4 |
| move a tail witness to the whole list | `var j :\| P(ws[1..], j); assert P(ws, j + 1);` | R5 |
| three-way split on the final value | `if v != pm2[a] { … } else if v != pm[a] { … }` (separate cases) | W1 |
| prove an `exists` over states | `var s1 := State(…); assert F(s1, witness);` | R6 |
| try a step on the exercise | a copy of `problem.dfy`, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
