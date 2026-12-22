# M292 · Seqlock readers never accept a torn snapshot: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn_…** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and the update syntax `d.(f := v)`, ghost predicates, lemmas
with `requires`/`ensures`, recursive lemma calls, sequences and slices `s[..k]`.
**New here:** finding the one step of a state machine that breaks an invariant, the slice of a
whole sequence, a snapshot that is right only while its version number is current, induction along
a run with a step lemma, a `forall` statement that collects a per-index lemma, and a run written
out as the witness of an `exists`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M292` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a lemma call or `assert` that supplies the missing fact |
| … + Related location: this proposition could not be proved (inside a predicate's body) | the conjunct of the invariant that some step does not provably keep | find the step with one probe per step (R2), then the fact it needs (R1) |
| a precondition for this call could not be proved (+ related location: a `requires`) | the caller does not know what the called lemma requires, one error per conjunct | the recursive call that supplies it, before this call (R4) |
| assertion might not hold (+ related location: the `forall` of a trace predicate) | some link of the written run is not one step | fix the state that is wrong; probe `assert Step(a, b);` link by link (R6) |
| Warning: Could not find a trigger for this quantifier (on a `forall` statement) | the statement has an empty body and concludes nothing; warnings fail the checker | put the lemma call in its body (R5) |

---

## Part 1 · `InvNext`

Statement: if `Inv` holds in `s` and one of the six steps leads from `s` to `s'`, then `Inv` holds
in `s'`. `Inv` is given. Dafny tries every step by itself; one of them needs a fact from you.

**R1 · `assert u[..n] == u;` with `n == |u|`** changes the **context**. The slice of a whole
sequence is that sequence, but the verifier does not see it by itself. The assert makes it compare
the two element by element (extensionality), and this comparison succeeds with no further help.
Afterwards a fact about `u` (it is in a list) is also a fact about `u[..n]`. Placeholders:
`u: seq<int>`, `n: nat`, `list: seq<seq<int>>`.

| Experiment | Verifier |
|---|---|
| off R1 `assert u[..n] == u;` | ✗ postcondition `ensures u[..n] in list` |
| probe `assert \|u[..n]\| == \|u\|;` | ✓ known |
| probe `assert u[..n] == u;` | ✓ known |

The equality is "known" as soon as you ask for it, yet without the assert the proof fails: the
verifier never asks the question itself.

**R2 · `if Step(p, p') { … }`** changes the **context**: inside, `p'` is the result of that one
step. `PNext` is a disjunction of steps. To find the one that fails, ask
`assert Step(p, p') ==> PInv(p');` for each. Then put the missing fact under that step's `if`. The
`if` is for the reader of the proof: the assert alone would do as well. Placeholders: the packing
bench `P`, its steps `Take`, `Put`, `Ship`, the invariant `PInv`, the safety property `Honest`.

| Experiment | Verifier |
|---|---|
| probe `assert Take(p, p') ==> PInv(p');` | ✓ known |
| probe `assert Put(p, p') ==> PInv(p');` | ✓ known |
| probe `assert Ship(p, p') ==> PInv(p');` | ✗ unknown |
| probe `assert p.tray == p.want[..3];` | ✓ known |
| off R2 `assert p.want[..3] == p.want;` | ✗ postcondition `ensures PInv(p')` |

The chain at `Ship`: the box is the tray, the tray is `want[..3]`, that is `want` (R1), and `want`
is in the book. Dafny finds every link but the R1 one.

**R3 · a bound `stamp <= ver`** changes the **context** of a conditional fact. A snapshot (`note`)
taken together with a version number (`stamp`) is right as long as that number is current:
`stamp == ver ==> note == price`. A change of the price keeps this fact, although `note` is now
wrong, because the version moves on and the condition becomes false. That needs the bound: a stamp
of `ver + 1` would become current by the change. Placeholders: `ver`, `price` before and `ver'`,
`price'` after the change.

| Experiment | Verifier |
|---|---|
| off R3 `requires stamp <= ver` | ✗ postcondition `ensures stamp == ver' ==> note == price'` |
| probe `assert stamp != ver';` | ✓ known |
| probe `assert note == price;` | ✗ unknown |

The exercise's conjuncts 5 and 6 are this pair. You write no step for them; the entry is there so
that you can say why they are in `Inv`. A seqlock changes the words in several steps, not one, so
its condition also asks for an even counter: during a write no snapshot counts as current.

## Part 2 · `Safe`

Statement: every state of every run satisfies `Safety`. Prove it through `Inv`: a helper lemma gives
`Inv` at every index of the run, by induction on the index, and `Inv` contains `Safety`.

**R4 · a recursive call on `k - 1`, then the step lemma** changes the **context** twice. The
recursive call is the induction hypothesis, `PInv(t[k - 1])`. The step lemma `R2_step` carries it
over the last step to `t[k]`. Its `requires` are goals at the call: `PInv(t[k - 1])` comes from the
recursive call, so that call stands first, and `PNext` comes from `PTrace`. At `k == 0`, `PInit`
gives `PInv` with no step. Placeholders: `t: seq<P>`, `k: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert PNext(t[k - 1], t[k]);` | ✓ known |
| off R4 `R4_trace(t, k - 1);` | ✗ precondition `requires PInv(p) && PNext(p, p')` |
| off R4 `R2_step(t[k - 1], t[k]);` | ✗ postcondition `ensures PInv(t[k])` |

Without the recursive call there are five errors, all of the listed kind, for the conjuncts of
`PInv`. Without the step lemma there is a single error, on `Honest`: exactly the gap that R2's assert closed. Dafny
redoes the easy part of the step lemma here, but not the part that needed help.

**R5 · `forall k | R(k) { L(k); }`** changes the **context**: `L`'s `ensures` at every `k` with
`R(k)` becomes known. The body is a single lemma call, so the statement needs no `ensures` of its
own. Placeholders: `t: seq<P>`, the per-index lemma `R4_trace`.

| Experiment | Verifier |
|---|---|
| off R5 `R4_trace(t, k);` | ✗ postcondition `ensures forall k :: 0 <= k < \|t\| ==> Honest(t[k])` |

`PInv(t[k])` gives `Honest(t[k])` with no step: Dafny unfolds `PInv` by itself.

### Worked combination

**W1 · R4 + R5** for a property of two moments: an order that is in the book at moment `i` is in the
book at every later moment. The induction runs on the later index `k` and stops at `i`. No step
lemma is needed, because one step only appends to the book.

| Experiment | Verifier |
|---|---|
| off W1 `W1_stays(t, o, i, k - 1);` | ✗ postcondition `ensures o in t[k].book` |
| off W1 `W1_stays(t, o, i, k);` | ✗ postcondition `ensures forall k :: i <= k < \|t\| ==> o in t[k].book` |

## Part 3 · `TornRead`

Statement: with the careless reader, some run from `Init` ends in a torn accepted read. An `exists`
over runs: write the run down.

**R6 · `assert Q(t);` at a concrete `t`** changes the **context**: it puts a witness of
`exists t :: Q(t) && …` into the proof. Dafny never invents the run itself. With the states written
as datatype literals it checks each link by itself, and it evaluates the rest of the `exists` on the
last literal. Placeholders: the states `p0`, `p1`, `p2` and the hasty bench, whose `ShipEarly` does
not look whether the tray is full.

| Experiment | Verifier |
|---|---|
| probe `assert Put(p0, p1);` | ✓ known |
| probe `assert Ship(p1, p2);` | ✗ unknown |
| probe `assert !Honest(p2);` | ✓ known |
| probe `assert PTraceHasty([p0, p2]);` | ✗ unknown |
| off R6 `assert PTraceHasty([p0, p1, p2]);` | ✗ postcondition `ensures exists t: seq<P> :: PTraceHasty(t) && !Honest(t[\|t\| - 1])` |

The second probe shows why the run is a bug run: the careful `Ship` does not allow that link. To
plan such a run, start from the check that was dropped and ask in which state it would have said no.

## Traps

- **`seq` is a Dafny keyword** (the sequence type), so the counter is called `seqno`.
- **An empty `InvNext` fails at `Safety`, in one step only.** The related location names the
  conjunct (`s.got in s.hist`), not the step. Use one probe per step (R2).
- **`got == words[..K]` is not yet `got == words`** for the verifier, even with `|words| == K`
  known (R1).
- **Even and equal do different jobs.** Equal says that no write started or finished between the two
  reads of `seqno`; even says that none was going on. `TornRead` is a run in which the first holds
  and the second does not.
- **`InvNext` first, then `Safe`.** Without a call of `InvNext`, the trace induction fails at the
  same `Safety` conjunct as the empty `InvNext` did.
- **Order of the two calls.** The recursive call comes before `InvNext`: it supplies `InvNext`'s
  `requires Inv(s)`.
- **An empty `forall` statement** gives a trigger warning, and warnings fail the checker.
- **`Torn` asks for two things.** The copy must be neither in `hist` nor equal to `pend`. With equal
  old and new words, or a reader that copies both words before or after they are written, the run is
  legal but not torn.
- **Every field counts** (only `wi` and `pend` of the first state are free). `s1`, `wi`, `pend` and
  `hist` keep their values in steps that do not name them. A state that does not follow from the
  one before gives "assertion might not hold" at the assert. If the first state breaks `Init`, a
  further error there points to `Init`; if the last state is not `Torn`, the postcondition error
  comes as well.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the slice of a whole sequence is the sequence | `assert u[..n] == u;` with `n == \|u\|` | R1 |
| find the step that breaks the invariant | `assert Step(s, s') ==> Inv(s');`, one probe per step | R2 |
| help one step only | `if Step(s, s') { assert …; }` | R2 |
| "the copy is right while the version is current" | `stamp <= ver` and `stamp == ver ==> copy == value` | R3 |
| the invariant at every index of a run | `if k > 0 { L(t, k - 1); StepLemma(t[k - 1], t[k]); }` | R4 |
| a per-index lemma for every index | `forall k \| 0 <= k < \|t\| { L(t, k); }` | R5 |
| a run as the witness of `exists` | states as `var`s, then `assert Run([s0, s1, …]);` | R6 |
| check one link of a run | `assert Step(s1, s2);` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
