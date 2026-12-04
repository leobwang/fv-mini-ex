# M183 · TOCTOU: check the fd, not the path: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes and `match`, datatype updates
`s.(f := v)`, maps, ghost functions; the run induction of M180 (generalize the start, recurse from
the next state, `decreases` on the sequence). **New here:** a run induction whose `requires` is an
inductive invariant stronger than the safety property, an attacker given as arbitrary events in a
schedule, and the other direction: proving an `exists` (an attack works) with a concrete witness and stepping-stone
asserts through the run.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M183` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that return the context does not imply the `ensures`: in a run lemma, the hypothesis is missing or about the wrong state; on an `exists`, no witness term is in the proof | the recursive call from the next state (R2), the general lemma's call (R3), an assert that names the witness (R5) |
| Related location: this proposition could not be proved (pointing at `Safe`'s `forall`) | the part of the predicate that was not known: some written inode is not known to be owned by `Uid` | the same fix; the location only says which part failed |
| a precondition for this call could not be proved | a call's `requires` is not known at its arguments; at the recursive call of a run lemma, the predicate in the `requires` is not kept by one step | carry the inductive invariant (`Inv`), not the safety property (R1; `FdRun`'s spec does) |
| cannot prove termination; try supplying a decreases clause | the recursive call does not shrink the default measure, whose first part is the state | `decreases \|sched\|` (R2; `FdRun`'s spec has it) |
| assertion might not hold | the asserted fact is not known there; for `Run` on a concrete schedule, it needs more than one event unfolded | a stepping stone for the event after it (R4) |

---

## Part 1 · `FdRun` and `FdSafe`

Statement: the file system is a directory `names` (file name to inode, a file's identity) and an
ownership table `owner` (inode to uid). `Target` is the file the victim writes for the user `Uid`;
both are `const`s with no given value, so whatever you prove holds for every name and uid. The fd
victim (`FdStep`, by `pc`):

| `pc` | Step |
|---|---|
| `Start` | `open(Target)`: `fd := names[Target]`, go to `Opened` (abort if the name is missing) |
| `Opened` | `fstat(fd)`: go to `Checked` if `owner[fd] == Uid`, else abort |
| `Checked` | `write(fd)`: add `fd` to `written`, go to `Done` |
| `Done`, `Aborted` | nothing |

The attacker's move `Rebind(name, ino)` sets `names[name] := ino` for any existing inode `ino`.
It cannot change `owner` (no chown), `written`, `pc` or `fd`. `Run(s, sched, ByFd)` runs any
schedule: each event is one victim step or one attacker move, in any order and any number. `Safe`
says every written inode is owned by `Uid`. `Inv` (frozen) adds "at `Checked`, `fd` is owned by
`Uid`". `FdRun` says `Safe` holds after every schedule from every `Inv` state; it is marked
`{:induction false}`, so the only induction hypothesis is the recursive call you write. `FdSafe`
says `Safe` holds after every schedule from every `Init` state.

**The three obligations.** A state-machine proof checks `Init ==> Inv`, `Inv && Next ==> Inv'` and
`Inv ==> Safe`. Here each one is a fact the verifier proves by itself (`Next`, `FdStep` and the
predicates are non-recursive), so none is a lemma of its own. Each is checked where it is used:
`Inv && Next ==> Inv'` is the precondition of `FdRun`'s recursive call, `Inv ==> Safe` closes
`FdRun`'s empty schedule, and `Init ==> Inv` is the precondition of `FdSafe`'s call.

**Why the fd victim is safe.** The check and the write both use `fd`, the inode the victim
holds, and nothing the attacker does changes `fd` or `owner`. Rebinding `Target` after `open`
changes `names` only, which the victim no longer reads.

### The inductive invariant

**R1 · a `requires` that is the inductive invariant** changes the **context**. A safety property
(`Good`, `Safe`) is often not kept by one step on its own: it says nothing about the value the next
step will use (the held price, the open `fd`). The invariant adds that fact, at the program point
where it is needed, and then one step keeps it; the verifier checks that by itself, case by case.
This is the "`Inv && Next ==> Inv'`" obligation. In the exercise `Inv` is given to you, in
`FdRun`'s `requires`. Placeholders: the till `t`, `Good` (no negative
money), `TInv` (`Good` plus "a waiting scan holds a price that is not negative").

| Experiment | Verifier |
|---|---|
| probe `assert Good(Do(t, Charge, Held));` | ✗ assertion `assert Good(Do(t, Charge, Held));` |
| off R1 `requires t.armed ==> t.held >= 0` | ✗ postcondition `ensures TInv(Do(t, o, Held))` · ✗ postcondition `ensures TInv(Do(t, o, Held))` |

The probe is in a lemma that knows only `Good(t)`: a `Charge` may add a negative `held`. Without the
step, both parts of `TInv` fail after the step (two errors on one `ensures`).

### Induction on the schedule

**R2 · a recursive call at the next state, with `decreases` on the sequence.** The call
`L(<state after s[0]>, s[1..]);` changes the **context**: the hypothesis for the rest of the fold,
from the state the first item leads to. `decreases |s|` changes the **goal list**: the termination
goal at the call becomes "`|s|` got smaller". The default measure puts the state first, and the
next state need not be smaller. In the exercise `{:induction false}` and the measure are given in
`FdRun`'s spec; the call is yours. Placeholders: the level `x: int`, `s: seq<int>`, the invariant
`x >= 0`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases \|s\|` | ✗ termination `R2_run(if x + s[0] < 0 then 0 else x + s[0], s[1..]);` |
| off R2 `R2_run(if x + s[0] < 0 then 0 else x + s[0], s[1..]);` | ✗ postcondition `ensures Walk(x, s) >= 0` |

### Back to the start

**R3 · calling the general lemma at the start** changes the **context**: its `ensures` at the start
state. Its `requires` there, the invariant at the start, is a goal at the call: this is
"`Init ==> Inv`". When the lemma's `ensures` is the safety property, "`Inv ==> Safe`" is used
inside it, at the empty schedule. Placeholders: `s: seq<int>`, start `0`.

| Experiment | Verifier |
|---|---|
| off R3 `R2_run(0, s);` | ✗ postcondition `ensures Walk(0, s) >= 0` |

**W1 · R1 + R2 + R3:** the `Held` till never takes negative money, for any op sequence from an
`Opened` till, however the board is repriced and whenever. The general lemma requires `TInv` (R1),
makes one call from `Do(t, ops[0], Held)` on `ops[1..]` with `decreases |ops|` (R2), and the
fixed-start lemma calls it at `t` (R3). The exercise is W1 with the schedule's victim steps chosen
by `pc` instead of named in the list (`FdRun` is `W1_run` with its header given, `FdSafe` is
`W1_from_open`).

| Experiment | Verifier |
|---|---|
| off W1 `W1_run(Do(t, ops[0], Held), ops[1..]);` | ✗ postcondition `ensures Good(Replay(t, ops, Held))` |
| off W1 `W1_run(t, ops);` | ✗ postcondition `ensures Good(Replay(t, ops, Held))` |

## Part 2 · `PathRace`

Statement: the path victim (`PathStep`) checks the NAME and then uses the name again:

| `pc` | Step |
|---|---|
| `Start` | `access(Target)`: go to `Checked` if `owner[names[Target]] == Uid`, else abort |
| `Checked` | `open(Target)` and write: add `names[Target]`, as it is NOW, to `written`; go to `Done` |

`PathRace` asks for one start state and one schedule after which the path victim is not `Safe`:
the classic `access()`/`open()` race. Prove it by building them.

### Stepping through a concrete run

**R4 · stepping-stone asserts through a fold on a concrete list** change the **context**. On a
state whose maps use an unknown key (`Item` in the guide, `Target` in the exercise) the verifier
unfolds `Replay`/`Run` by one item, but not two in a row. Name each state the run passes through
(datatype updates keep this short), then assert, from the LAST item back to the first, that the
fold from each state on the items still to come is the final state. Each assert unfolds one item
and uses the assert before it. Placeholders: the till states `t0`, `t1`, `t2`, two ops.

| Experiment | Verifier |
|---|---|
| probe `assert Replay(t0, [Reprice(Item, 7), Scan], Held) == t2;` | ✗ unknown |
| off R4 `assert Replay(t1, [Scan], Held) == t2;` | ✗ assertion `assert Replay(t0, [Reprice(Item, 7), Scan], Held) == t2;` |

### The witness

**R5 · a witness for an `exists` goal** changes the **context**: the verifier never invents a
witness; it tries only terms already in the proof. An assert about the term at concrete values
puts the term in, and the `exists` follows. Placeholders: `Walk`, the witnesses `3` and `[-5]`.

| Experiment | Verifier |
|---|---|
| off R5 `assert Walk(3, [-5]) == 0;` | ✗ postcondition `ensures exists x: int, s: seq<int> :: x > 0 && Walk(x, s) == 0` |

**W2 · R4 + R5:** the `Reread` till CAN take negative money: price 5 passes the scan, the board
changes to -9 between the scan and the charge, and the charge reads the board again. Three states
after the start, one assert per op from the last back, and the last assert names `Replay` at the
witness. The exercise is W2 with the victim's check and write in place of the scan and the charge,
and a Rebind in place of the Reprice.

| Experiment | Verifier |
|---|---|
| off W2 `assert Replay(t2, [Charge], Reread) == t3;` | ✗ assertion `assert Replay(t1, [Reprice(Item, -9), Charge], Reread) == t3;` |
| off W2 `assert Replay(t1, [Reprice(Item, -9), Charge], Reread) == t3;` | ✗ assertion `assert Replay(t0, [Scan, Reprice(Item, -9), Charge], Reread) == t3;` |
| off W2 `assert Replay(t0, [Scan, Reprice(Item, -9), Charge], Reread) == t3;` | ✗ postcondition `ensures exists t: Till, ops: seq<Op> :: Opened(t) && !Good(Replay(t, ops, Reread))` |

## Traps

- **Safe is not inductive.** Had the run lemma required only `Safe(s)` (try it on a scratch copy),
  its recursive call would fail with "a precondition for this call could not be proved": from a
  `Safe` state at `Checked`, the write adds `fd`, about which `Safe` says nothing. A one-step lemma
  `requires Safe(s) ensures Safe(Next(s, e, ByFd))` fails with the postcondition error for the same
  reason, while the same lemma over `Inv` verifies with an empty body (and is not needed).
- **The recursive call must start at the next state.** A call from `s` on `sched[1..]` gives the
  postcondition error at the `if`: it is about a run from `s` again, while the rest of the schedule
  runs from the state after `sched[0]`.
- **The fixed-start claim is not its own hypothesis.** `FdSafe` calling itself on `sched[1..]` gives
  the postcondition error, for the same reason.
- **Why `FdRun` carries `{:induction false}`.** Without it, Dafny's own induction (on `sched`, with
  the given measure) proves `FdRun` with an empty body, so the stub would verify. With it, the only
  hypothesis is the call you write: a missing call, or one from the wrong state, fails.
- **Why the measure is given.** Without `decreases` on the schedule, the recursive call gives
  "cannot prove termination; try supplying a decreases clause": the default measure starts with
  the state, and the next state is not smaller.
- **Run on a concrete schedule stops after one event here.** A single `assert` about `Run` from the
  start on all three events gives "assertion might not hold", although it is true. With a string
  literal key the verifier would go further, but `Target` has no value.
- **The other owner must differ from Uid for every Uid.** `Uid` has no given value, so an inode
  owned by `0` might be owned by `Uid`: the stepping stones verify, but the `exists` gives the
  postcondition error. Write the other owner in terms of `Uid`.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing hypothesis or witness, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a claim about every start that satisfies the invariant | `lemma L(s, sched) requires Inv(s) ensures Safe(Run(s, sched, …))` (`FdRun`'s header) | R1 |
| one step keeps the invariant | nothing, when the step function is non-recursive (`match`, updates) | R1 |
| the induction hypothesis for a front-to-back fold | `if \|sched\| > 0 { L(<state after sched[0]>, sched[1..]); }` | R2 |
| a measure when the state argument comes first | `decreases \|sched\|` | R2 |
| only your own recursive calls as hypotheses | `lemma {:induction false} L(…)` | R2 |
| the fixed-start claim | one call `L(<start state>, sched);` | R3 |
| name the states of a concrete run | `var s1 := s0.(pc := …);` one per event | R4 |
| unfold a fold on a concrete list | `assert Run(s_k, <events k..>, p) == final;`, last event first | R4 |
| prove `exists x :: P(x)` | an assert that mentions `P`'s terms at the witness | R5 |
| a value sure to differ from an unknown const `C` | write it from the const, e.g. `C + 1` | Traps |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
