# M125 · Store buffering: SC forbids, TSO allows: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma **Rn** there (R1 and
W1 are predicates checked by the lemmas next to them). Toggle its step and watch the same errors
appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes, `match` and the
update `s.(f := v)`, sequences, ghost predicates (M020, M117); an inductive invariant checked by
frozen lemmas with empty bodies, and strengthening one that is true but too weak (M123, M124).
R1 recaps the strengthening on a one-thread program. **New here:** an invariant of an
interleaving semantics (a step lemma for every thread covers every schedule), a store-buffer
(TSO) semantics, proving an `exists` by a concrete witness trace, and sequence equations that the
verifier does not see inside a constructor.

**Symbols.** A *litmus test* is a tiny multi-threaded program plus one outcome, used to tell
memory models apart. In SB, T0 runs `x := 1; r0 := y` and T1 runs `y := 1; r1 := x`; the outcome
asked about is `r0 == 0 && r1 == 0` at the end. `pc0`, `pc1` count the instructions each thread
has run (2 = done; `SCDone`).

| Model | One step | Memory a load sees |
|---|---|---|
| SC (sequential consistency) | `SCStep(s, t)`: one whole instruction of thread `t`, directly on memory | memory, which every store has already reached |
| TSO (subset of x86-TSO: no fences, no read-modify-write) | `TSOStep(s, Exec(t))`: one instruction of `t`; `TSOStep(s, Drain(t))`: the oldest entry of `t`'s store buffer goes to memory | `Lookup(sb, a, m)`: the youngest pending write `W(a, v)` in the thread's OWN buffer `sb`, else the memory value `m` |

A *store buffer* (`sb0`, `sb1`: a `seq<W>`, oldest first) holds a thread's stores until they
drain; it is FIFO, so stores reach memory in program order. `TSORun(s, es)` applies the events
`es` in order and gives `None` as soon as one is disabled (an `Exec` of a done thread, a `Drain`
of an empty buffer). An *inductive invariant* `Inv` is a predicate that holds at the start
(`SCInitInv`), is kept by every step (`SCNextInv`), and implies the safety property
(`SCSafety`); then it holds after every schedule (`SCRunInv`, `SCForbids`, already proved).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

A step may be a conjunct of a predicate (R1, W1). Commenting it out changes the predicate, and
the error appears at the lemma that checks it, with the conjunct that broke as a related location.
Error kinds are the messages under *Reading the verifier output*. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M125` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, at `ensures Inv(SCStep(s, t))` (+ related location: a conjunct of `Inv`) | some state satisfying `Inv` steps to one where that conjunct fails; usually that state is unreachable | a conjunct that excludes the bad state (R1) |
| the same, at `ensures !(s.r0 == 0 && s.r1 == 0)` of `SCSafety` | `Inv` is too weak to give safety (the stub's `true`) | put the safety fact into `Inv` |
| the same, at `ensures Inv(SCInit)` | the start state breaks a conjunct (related location: which one) | weaken or correct that conjunct |
| the same, at `ensures exists es: seq<Ev> :: Ends00(es)` | no witness trace is in the proof | `assert Ends00([…]);` at your trace (R2) |
| assertion might not hold, at `assert TSOStep(s0, e) == Some(s1);` | the named state `s1` is not what that event gives, or a buffer sequence inside `Some(…)` is not matched | check the eight fields; assert the sequence equation first (R3) |
| assertion might not hold, at `assert Ends00(…)`, related location a conjunct of `Ends00` | the trace runs, but that conjunct fails at its end; `o.Some?` means an event was disabled | change the trace, or name the states (W2) to see where it goes wrong |

---

## Part 1 · `Inv`

Statement: write the body of `ghost predicate Inv(s: SC)` so that the three frozen lemmas
`SCInitInv`, `SCNextInv` and `SCSafety` verify with their empty bodies. `SCNextInv` is about
**every** state that satisfies `Inv` and every thread `t`, not only the states some schedule
reaches. That is why a true fact can still fail it.

### Strengthening an invariant

**R1 · a conjunct that ties data to the pc** changes the **goal list**: each conjunct is one more
fact the three lemmas may assume and must keep. The guide's one-thread program `a := 1; b := a`
has the safety fact `pc == 2 ==> b == 1`. It holds on every run, yet alone it is not inductive:
the state `P(0, 0, 1)` satisfies it, and its next step loads `a == 0` into `b`. No run reaches that
state, because `a := 1` ran before `pc` became 1. The conjunct `pc >= 1 ==> a == 1` says exactly
that, and with it `R1_step` verifies. Placeholders: the state `P(a, b, pc)`, `PStep`, `PInv`.

| Experiment | Verifier |
|---|---|
| off R1 `&& (s.pc >= 1 ==> s.a == 1)` | ✗ postcondition `ensures PInv(PStep(s))` |
| probe `assert !PInv(P(0, 0, 1));` | ✓ known |

The related location of the failure is the safety conjunct `s.pc == 2 ==> s.b == 1`: the
conjunct that broke, not the one that is missing. Finding the missing one is your part: which
state breaks it, and why can no run reach that state?

### Worked combination

**W1 · R1 on two threads: litmus test LB under SC.** LB (load buffering) mirrors SB: thread A
runs `r0 := x; y := 1` and thread B runs `r1 := y; x := 1`, loads first. The outcome
`r0 == 1 && r1 == 1` needs each load to see a store that comes after the other load, so SC
forbids it (and so does TSO, whose loads are never delayed past later stores). `LBStep(s, w)` runs
one instruction of thread `w`; `W1_step` for every `w` covers every interleaving. The first
conjunct of `LBInv` is the safety fact. The four `◀ W1` conjuncts say what memory holds at each
pc (an exact value: a load copies the value, so "not 1" would not be enough), what a load of 1
tells about the other thread, and what B's load read when A had not stored yet. Each is needed.

| Experiment | Verifier |
|---|---|
| off W1 `&& s.x == (if s.pcB == 2 then 1 else 0)` | ✗ postcondition `ensures LBInv(LBStep(s, w))` |
| off W1 `&& s.y == (if s.pcA == 2 then 1 else 0)` | ✗ postcondition `ensures LBInv(LBStep(s, w))` |
| off W1 `&& (s.r0 == 1 ==> s.pcB == 2 && s.r1 == 0)` | ✗ postcondition `ensures LBInv(LBStep(s, w))` |
| off W1 `&& (s.pcB >= 1 && s.pcA <= 1 ==> s.r1 == 0)` | ✗ postcondition `ensures LBInv(LBStep(s, w))` |

The way to find such conjuncts: make the safety fact the whole predicate, read the related
location of the `W1_step` error, and ask which step could break that conjunct and on which
state. SB needs fewer conjuncts than LB: its safety fact needs only one load to see a 1.

## Part 2 · `TSOAllows`

Statement: give an event trace `es` such that `TSORun(TSOInit, es)` is defined and ends with both
threads done, both buffers empty, `r0 == 0` and `r1 == 0` (`Ends00(es)`). That shows TSO allows
the outcome SC forbids.

### A witness for an exists

**R2 · `assert P(t);` before an `exists x :: P(x)` goal** changes the **context**. The verifier
never invents a witness; it tries only terms already in the proof. Asserting the property at one
concrete value puts that value in, and the `exists` follows. On literal arguments Dafny evaluates
`Apply` all the way, so the probe on `[Inc, Inc]` needs no help. That does not hold for every
recursive function: `TSORun` in the exercise builds buffer sequences, and on a literal trace it
needs R3's equations (Trap *Name the states*). Placeholders: `Apply(n, ops)`, `Op = Inc | Dbl`.

| Experiment | Verifier |
|---|---|
| probe `assert Apply(0, [Inc, Inc]) == 2;` | ✓ known |
| off R2 `assert Apply(0, [Inc, Dbl, Inc, Dbl]) == 6;` | ✗ postcondition `ensures exists ops: seq<Op> :: Apply(0, ops) == 6` |

### Sequences inside a constructor

**R3 · `assert [] + [7] == [7];`** changes the **context**. A sequence equation that is itself the
goal is proved element by element, as the probe shows. Inside a constructor it is not: in
`Some(Box([] + [7], 0)) == Some(Box([7], 0))` the verifier compares the arguments as terms, and
`[] + [7]` and `[7]` are different terms to it. Asserting the sequence equation first makes it
compare them element by element; after that they are interchangeable. The same holds for a slice
such as `[7][1..]` against `[]`. Placeholders: `Box(q, n)`, `Push`, `Pop`.

| Experiment | Verifier |
|---|---|
| probe `assert Push(Box([], 0), 7).value.q == [7];` | ✓ known |
| off R3 `assert [] + [7] == [7];` | ✗ postcondition `ensures Push(Box([], 0), 7) == Some(Box([7], 0))` |
| off R3 `assert [7][1..] == [];` | ✗ postcondition `ensures Pop(Box([7], 0)) == Some(Box([], 7))` |

In the exercise, a store into an empty buffer computes `[] + [w]` and a drain of a one-entry
buffer computes `[w][1..]`, and `TSOStep` wraps both in `Some(TSO(…))`.

### Worked combination

**W2 · R2 + R3: one thread with a store buffer.** The thread runs `m := 1; r := m` on one memory
location `m`. A store goes into the buffer `sb`; a load takes the youngest buffered value
(`Fwd`), else memory; `GDrain` moves the oldest buffered value to memory. The outcome shown: the
load reads 1 while memory still holds 0, because the store has not drained. The states after
each event are named (`g1`, `g2`) and each step is asserted, so an error points at one event.
The first step appends to an empty buffer, so it needs R3's equation; the witness is R2's assert.

| Experiment | Verifier |
|---|---|
| off W2 `assert [] + [1] == [1];` | ✗ assertion `assert GStep(G(0, 0, 0, []), GExec) == Some(g1);` |
| probe `assert Fwd([1], 0) == 1;` | ✓ known |
| probe `assert GStep(g2, GExec) == None;` | ✓ known |
| off W2 `assert ReadsOwn([GExec, GExec]);` | ✗ postcondition `ensures exists es: seq<GEv> :: ReadsOwn(es)` |

The exercise has two threads and two locations: work out which events let both loads miss the
other thread's store, then use W2's shape.

## Traps

- **A true safety property need not be inductive.** With `Inv` = only the safety conjunct,
  `SCNextInv` fails ("a postcondition could not be proved on this return path", related location
  that conjunct), although no SC schedule breaks safety. The failing state is unreachable; a new
  conjunct must say why.
- **`SCNextInv` ranges over every state that satisfies `Inv`.** Even `pc0 == 7` with any memory
  values, if `Inv` allows it. Such a state stutters, so it rarely matters, but an `Inv` that says
  too little about memory lets in states where a load reads a value no run produces.
- **The frozen lemmas have empty bodies.** You cannot add proof steps to them; `Inv` must be
  plain enough that the verifier checks each obligation by itself (no `exists`, no history).
- **Under TSO a thread sees its own pending store.** `Lookup` searches the thread's own buffer
  first, so `r0 := y` in T0 never sees T1's buffered `y := 1`, but would see T0's own store to
  `y` if it had one (W2 shows forwarding).
- **A disabled event makes the whole run `None`.** A second `Drain(T0)` on an empty buffer gives
  "assertion might not hold" at the `Ends00` assert, several times, the first with related
  location `o.Some?`. A trace without the two drains fails only the `sb0 == []` and `sb1 == []` conjuncts.
- **Sequence equations inside `Some(…)` need an assert (R3).** Without
  `assert [] + [W(X, 1)] == [W(X, 1)];` the step `TSOStep(TSOInit, Exec(T0)) == Some(s1)` gives
  "assertion might not hold", although `s1` is right.
- **Name the states.** `TSORun` on a literal trace is not evaluated all the way by itself:
  `assert Ends00([…]);` with nothing before it gives "assertion might not hold" twice, related
  locations `r0 == 0` and `r1 == 0`. Those conjuncts do not point at the cause (the slices
  `[w][1..]` of the drains, R3). Without step asserts, which equations a trace needs depends on
  what else is in the proof. With every step asserted, each error points at one event, and each
  store or drain step needs the equation of its own buffer operation.
- **The fields of `TSO(…)` are positional:** `x, y, pc0, pc1, r0, r1, sb0, sb1`. Swapping two
  (`TSO(0, 0, 1, 2, …)` for `TSO(0, 0, 2, 1, …)`) gives "assertion might not hold" on that step.
- **`Option` is defined in the spec.** Dafny's standard libraries are not enabled under the
  checker, so `Std.Wrappers` does not exist.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact first.

Try any checkpoint on a copy of `problem.dfy` with `tools/check-file <copy>`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an invariant that a step keeps | the safety fact plus conjuncts that exclude unreachable states | R1 |
| "this store has run" | `s.pc0 >= 1 ==> …` about the location it wrote | R1, W1 |
| an exact memory value at each pc | `s.x == (if s.pcB == 2 then 1 else 0)` | W1 |
| find the missing conjunct | read the related location of the `SCNextInv` error; find the state that breaks it | R1 |
| prove `exists es :: P(es)` | `assert P([e1, e2, …]);` at a literal witness | R2 |
| a sequence equation inside `Some(…)` | `assert [] + [w] == [w];`, `assert [w][1..] == [];` first | R3 |
| check a concrete trace step by step | `var s1 := TSO(…);` then `assert TSOStep(s0, e) == Some(s1);` | W2 |
| a load under TSO | own buffer's youngest write to that location (`Lookup`), else memory | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
