# E134 · Process state transitions: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, functions with `ensures`, lemmas, sets and `in`; `match` on a
pair with wildcard cases (E055); tuples `(a, b, c)` (E057). **New here:** the five-state process
model, a transition table written as a set of triples, turning its rows into the cases of a
`match`, and the "a legal move, or ignored" `ensures` that pins a step function down.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E134` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (at a case's value; related location: the `ensures`) | that case gives a value the `ensures` rules out: a target that is not the table's, or `s` where a move exists | compare the case with its row of `Table`; if the error is on the wildcard, a row has no case |
| a postcondition could not be proved on this return path (at a lemma's `{}`) | the function the lemma tests gives a different answer there | read the `ensures` line the related location names |
| assertion might not hold | the asserted fact is not known there; on constructor values, it is false | read it as "false" and try another value |
| Warning: this branch is redundant | the cases above already cover this one, usually because a wildcard `case _` stands above it; the case is never reached. Warnings fail the checker | move the wildcard to the end |
| missing case in match expression: _#Make2(New, Exit) | the `match (s, e)` has no case for that pair (`_#Make2` is Dafny's name for a pair) | add the wildcard case `case _ => s` last |

---

## Part 1 · `Step`

Statement: one process moves through five states. `New`: created, not yet admitted to the
scheduler. `Ready`: runnable, waiting for a CPU. `Running`: on a CPU. `Blocked`: waiting for an
event such as I/O. `Zombie`: exited, with its exit status not yet collected (collecting it, "reaping",
is a later problem). The events are what the kernel does to it, each one atomic step under one big
kernel lock. `Table` is the frozen transition table, one row `(s, e, t)` per legal move:

| From `s` | Event `e` | To `t` | What happens |
|---|---|---|---|
| `New` | `Admit` | `Ready` | the scheduler accepts the new process |
| `Ready` | `Dispatch` | `Running` | the scheduler gives it the CPU |
| `Running` | `Preempt` | `Ready` | a timer interrupt takes the CPU back |
| `Running` | `Block` | `Blocked` | it waits for I/O |
| `Blocked` | `Wake` | `Ready` | the I/O is done |
| `Running` | `Exit` | `Zombie` | it calls exit |

Every other pair is not a move and is ignored: `Step(s, e) == s`. The `ensures` says exactly that:
either `(s, e, Step(s, e))` is a row, or `Step(s, e)` is `s` and no row starts with `(s, e)`. No two
rows share an `(s, e)`, so the `ensures` allows exactly one answer for every pair.

### The table

**R1 · a transition table `const Moves: set<(Door, Act, Door)> := { … }` and `(d, a, t) in Moves`**
change the **context**. `(d, a, t) in Moves` is known to mean "equals one of the listed triples",
and two triples are equal exactly when all three parts are. So from a membership the verifier reads
off which row it is, and a triple that matches no row is known not to be a member, even for every
`t` at once. Placeholders: the guide's door, `datatype Door = Shut | Ajar | Locked` (Shut: closed,
not locked; Ajar: open) and `datatype Act = Open | Close | Lock | Unlock`, with four rows in
`Moves`; `a: Act`, `t: Door`.

| Experiment | Verifier |
|---|---|
| off R1 `requires (Locked, a, t) in Moves` | ✗ postcondition `ensures a == Unlock` · ✗ postcondition `ensures t == Shut` |
| probe `assert (Shut, Lock, Locked) in Moves;` | ✓ known |
| probe `assert (Locked, Open, Ajar) in Moves;` | ✗ unknown |
| probe `assert forall u :: (Ajar, Lock, u) !in Moves;` | ✓ known |

The last probe is the right side of the exercise's `ensures` at one pair: "no row for `(Ajar,
Lock)`". The verifier proves it from the set literal with no help, which is why the exercise needs
no `assert`.

### One case per row

**R2 · `match (d, a) { case (Shut, Open) => … case _ => … }` with the wildcard last** changes the
**goal list**: the value at `(d, a)` is the first case whose pattern fits, so each listed pair gets
its own value and `case _` gives every pair not listed above it. One case per row of a table: the
row `(d, a, t)` becomes `case (d, a) => t`. The wildcard placed first fits every pair, so no case
below it is ever reached. Placeholders: `R2_Next(d, a)`, part of the door's step function, and its
test lemma `R2_Test`.

| Experiment | Verifier |
|---|---|
| probe `case _ => d` | ✗ postcondition `ensures R2_Next(Shut, Open) == Ajar` |
| off R2 `case (Shut, Open) => Ajar` | ✗ postcondition `ensures R2_Next(Shut, Open) == Ajar` |

The probe puts the wildcard first. The editor also shows "Warning: this branch is redundant" on
the cases below it. `guide_sync` lists only errors, but the checker treats warnings as errors, so
in the exercise the same mistake fails twice over.

### Legal or ignored

**R3 · an "a legal move, or ignored" `ensures`**,
`ensures (d, Lock, F(d)) in Moves || (F(d) == d && forall t :: (d, Lock, t) !in Moves)`, changes
the **goal list**: every branch of `F`'s body must give one of the two. Where a move exists, the
answer must be its target (the left side). Where none exists, the answer must be `d` itself (the
right side, whose `forall` the verifier proves from the table, R1). An error is reported at the
value of the branch that breaks it, with the `ensures` as related location. Placeholders:
`R3_Lock(d)`, what `Lock` does to the door.

| Experiment | Verifier |
|---|---|
| probe `if d == Ajar then Locked else` | ✗ postcondition `ensures (d, Lock, R3_Lock(d)) in Moves \|\| (R3_Lock(d) == d && forall t :: (d, Lock, t) !in Moves)` |
| off R3 `if d == Shut then Locked else` | ✗ postcondition `ensures (d, Lock, R3_Lock(d)) in Moves \|\| (R3_Lock(d) == d && forall t :: (d, Lock, t) !in Moves)` |

The probe locks an open door, a move with no row: the error is at its `Locked`. Without the step
`Lock` on a shut door is ignored although `(Shut, Lock, Locked)` is a row: the error is at the
final `d`. Both sides of the `||` are needed: "ignored" alone is false where a move exists, and
"a row" alone is false where none does.

### Worked combinations

**W1 · R1 + R2 + R3:** the whole door. One case per row of `Moves` (R1, R2), the wildcard last for
every pair that is not a move, and the "legal or ignored" `ensures` checked case by case (R3). The
probe is a wrong row: `(Locked, _)`, a wildcard inside the pair, sends every other action on a
locked door to `Ajar`.

| Experiment | Verifier |
|---|---|
| off W1 `case (Locked, Unlock) => Shut` | ✗ postcondition `case _ => d` |
| probe `case (Locked, _) => Ajar` | ✗ postcondition `case (Locked, _) => Ajar` |

A missing row lands on the wildcard: `(Locked, Unlock)` falls through to `case _ => d`, which keeps
the door locked although a move exists. A wrong row lands on itself. `Step` is W1 with six rows
instead of four and the process's names.

## Traps

- **The wildcard goes last.** `case _ => s` first answers `s` for every pair. The cases below it are
  never reached: "Warning: this branch is redundant" on four of the six rows (Dafny does not flag
  all of them), and the postcondition error at the wildcard's `s`. Warnings fail the checker.
- **No wildcard leaves pairs without a case.** Without `case _`, the 24 pairs with no row have no
  case: "missing case in match expression: _#Make2(New, Exit)", five such errors at the `match`
  (Dafny lists at most five errors per function).
- **A misspelled constructor is a variable.** `case (Running, Exited) =>` is a pattern that matches
  every event in state `Running` that the cases above it left, so `Dispatch` on a running process
  also becomes `Zombie`. Dafny gave no warning for it in the row's place, just above the wildcard;
  the postcondition error points at that case's `Zombie`. Copy the names from the datatypes.
- **Read the error's position.** All mistakes give the same message, "a postcondition could not be
  proved on this return path". At the wildcard's `s`: a row has no case. At a case's value: that
  case's target is wrong.
- **`Block` and `Blocked` are different.** `Block` is the event, `Blocked` the state.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. On constructor values with no variables, though, a failing `assert` is false.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a transition table | `const T: set<(S, E, S)> := { (s1, e1, t1), (s2, e2, t2) }` | R1 |
| "this is a legal move" | `(s, e, t) in T` | R1 |
| "no move from `(s, e)`" | `forall t :: (s, e, t) !in T` (proved from the literal, no step) | R1 |
| test a row by hand | `assert (Running, Exit, Zombie) in Table;` in a lemma of your own | R1 |
| one case per pair | `match (s, e) case (New, Admit) => Ready …` | R2 |
| a row `(s, e, t)` as a case | `case (s, e) => t` | R2 |
| ignore every other event | `case _ => s`, the last case | R2 |
| any event in one state | `case (Running, _) => …` (a wildcard inside the pair) | W1 |
| "a legal move, or ignored" | `ensures (s, e, F(s, e)) in T \|\| (F(s, e) == s && forall t :: (s, e, t) !in T)` | R3 |
| find the wrong case | read where the postcondition error points: the wildcard (missing row) or a case's value (wrong target) | R3, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
