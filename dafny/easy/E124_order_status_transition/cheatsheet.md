# E124 · Order status transition: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, functions and predicates, `if-then-else` expressions, lemmas
with `requires`/`ensures`. **New here:** an order's status machine (the FIX OrdStatus/CumQty
subset), `match` on a datatype with a field in a function body, datatype update `o.(f := v)`, the
no-op guard for an event that is not allowed, and frozen lemmas (concrete tests and an absorbing
lemma) as the specification of a function.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E124` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (at a lemma's `{}`; related location: one `ensures`) | the function the lemma talks about gives a different answer for that case | read the `ensures` line: it names the order and event; fix that case of the function |
| the same error on a lemma over every order (`Absorbing`, `NoOverfill`, `EveryOrder`, `Ignored`) | some status or event, not shown, breaks it | probe concrete cases with `assert` in a lemma of your own (R4) |
| assertion might not hold | the asserted fact is not known there; on constructor values, it is false | read it as "false" and try another value |
| unresolved identifier: q | `q` used in a case that does not bind it (`case Fill =>`, or outside the `match`) | write `case Fill(q) =>` (R1) |
| value does not satisfy the subset constraints of 'nat' | an `int` that may be negative stored in a `nat` (e.g. `var left: nat := o.qty - o.cum;`) | compare `o.qty - o.cum` directly, or store it in an `int` |

---

## Part 1 · `Step`

Statement: an order is `Ord(qty, cum, st)`: its size `qty` in lots, the lots executed so far `cum`
(FIX calls it CumQty), and its status `st` (FIX OrdStatus). The six statuses are `PendingNew`
(sent, not yet acknowledged), `New` (accepted, nothing filled), `PartiallyFilled`, and the three
terminal ones `Filled`, `Canceled`, `Rejected`. `Working(st)` is "New or PartiallyFilled": an
order that can still trade or be cancelled. The events are what the exchange reports, and these
are the only transitions:

| From | Event | To |
|---|---|---|
| `PendingNew` | `Ack` | `New` |
| `PendingNew` | `Reject` | `Rejected` |
| `New` or `PartiallyFilled` | `Fill(q)` with `0 < q <= qty - cum` | `cum + q` lots; `Filled` if `cum + q == qty`, else `PartiallyFilled` |
| `New` or `PartiallyFilled` | `Cancel` | `Canceled` |

Every other pair is a no-op: `Step(o, e) == o`. That covers an event the exchange would not
send in that status, a fill of 0 lots or of more than the `qty - cum` lots left, and a cancel that
arrives after the last fill ("too late to cancel"). The frozen lemmas are the specification: tests
at a 10-lot order for each event, `Absorbing` (a terminal order ignores every event),
`NoOverfill` (`cum` never passes `qty`), `EveryOrder` (each row of the table, for every `qty` and
`cum`) and `Ignored` (the no-ops). Their proofs are frozen as `{}`; you write only `Step`'s body.

### One case per event

**R1 · `match a { case Load(k) => … case _ => … }`** in a function body changes the **goal list**:
the body is one expression per case, and the value at an action is the first case whose pattern
fits. In `case Load(k)` the name `k` stands for that action's field, in that case only. A last
`case _` catches every constructor not listed above it, so leaving a case out is not an error: it
silently gets the catch-all value. Placeholders: the guide's `datatype Act = Load(k: nat) | Depart
| Inspect` (actions at a loading dock) and `R1_Pallets(a)`, the pallets an action puts on a truck.

| Experiment | Verifier |
|---|---|
| off R1 `case Load(k) => k` | ✗ postcondition `ensures R1_Pallets(Load(3)) == 3` |

In the exercise, write all four cases (`Ack`, `Reject`, `Fill(q)`, `Cancel`) and no catch-all: a
case you forget then shows up as "missing case in match expression" at the `match`, instead of as a
wrong answer.

### Changing some fields

**R2 · `t.(st := Full)`** (datatype update) changes the **context**: it is `t` with field `st`
replaced, and every field not named keeps `t`'s value. `t.(load := v, st := w)` replaces two
fields at once, and both `v` and `w` are computed from the **old** `t`. An update that writes a
field's current value gives back a value equal to `t`. Placeholders: the guide's `datatype Truck =
Truck(cap: nat, load: nat, st: Dock)` with `datatype Dock = Loading | Full | Departed`, and
`k: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `requires t.st == Loading` | ✗ postcondition `ensures t.(st := Loading) == t` |
| probe `assert t.(st := Full).cap == t.cap && t.(st := Full).load == t.load;` | ✓ known |
| probe `assert t.(st := Full) == t;` | ✗ unknown |
| probe `assert t.(load := t.load + k, st := Full).load == t.load + k;` | ✓ known |

The first row is why one test can pass by luck: `Ack` on a `New` order sets `st := New`, which is
already its status, so the result equals the order and that test passes even without the guard.
`Absorbing` is what catches the missing guard (`Ack` on a `Filled` order).

### Ignoring an event

**R3 · a no-op guard `if <not allowed> then t else <change>`** changes the **goal list**: the change
is checked only where it is allowed, and where it is not the answer is `t` itself, so every fact
about `t` still holds of the result. An event the rules forbid is ignored, not a precondition. The
room left, `t.cap - t.load`, is an `int` and may be negative; comparing `k` with it is fine.
Placeholders: `R3_Load(t, k)`, "put `k` pallets on if they fit", and `R3_Fits`, "the load never
passes the space".

| Experiment | Verifier |
|---|---|
| off R3 `if k > t.cap - t.load then t else` | ✗ postcondition `ensures R3_Load(t, k).load <= t.cap` |

In the exercise every case has such a guard: `Ack` and `Reject` need `PendingNew`, `Fill(q)` needs
a working order and `0 < q <= qty - cum`, `Cancel` needs a working order.

### The lemmas are the specification

**R4 · lemmas with frozen empty proofs as the specification** change the **goal list**. A test
lemma `ensures F(<constructor values>) == <value>` is checked by computing `F` there. A lemma over
every value, like "a departed truck ignores every action", is checked by trying every action and
status by itself. When `F` is wrong, the error is on the lemma, at its `{}`, never inside `F`.
Placeholders: `R4_Act(t, a)` (`Depart` sends the truck off, everything else changes nothing) and
`R4_Gone(t, a)`.

| Experiment | Verifier |
|---|---|
| off R4 `requires t.st == Departed` | ✗ postcondition `ensures R4_Act(t, a) == t` |
| probe `assert R4_Act(Truck(5, 2, Loading), Inspect) == Truck(5, 2, Loading);` | ✓ known |
| probe `assert R4_Act(Truck(5, 2, Loading), Depart) == Truck(5, 2, Loading);` | ✗ unknown |

The probes are how you find the case behind a failing universal lemma: write `assert`s at concrete
orders and events in a lemma of your own (the exercise's lemmas are frozen).

### Worked combinations

**W1 · R1 + R2 + R3 + R4:** the whole loading dock. `Load(k)` on a `Loading` truck with
`0 < k <= cap - load` adds `k` pallets, and the truck becomes `Full` exactly when the **new** load
is `cap`. `Depart` only from `Full`. `Inspect` changes nothing. Each case is a no-op guard (R3) and
then an update (R2); the lemmas `W1_Tests`, `W1_Gone` and `W1_Fits` are the specification (R4). The
probe is a wrong guard that refuses the load that fills the truck exactly.

| Experiment | Verifier |
|---|---|
| probe `if k == t.cap - t.load then t else` | ✗ postcondition `ensures W1_Step(Truck(5, 2, Loading), Load(3)) == Truck(5, 5, Full)` |
| off W1 `if t.st != Loading \|\| k == 0 \|\| k > t.cap - t.load then t else` | ✗ postcondition `ensures W1_Step(t, a) == t` · ✗ postcondition `ensures W1_Step(t, a).load <= t.cap` |
| off W1 `if t.st != Full then t else` | ✗ postcondition `ensures W1_Step(Truck(5, 2, Loading), Depart) == Truck(5, 2, Loading)` |

Without the load guard every test still passes (they only load trucks that are `Loading` and have
room), and the two universal lemmas fail: a departed truck takes pallets, and too many pallets
overfill it. `Step` is W1 with two more events and the order's names: `Fill(q)` is `Load(k)`,
`Filled` is `Full`, and `Cancel` is `Depart` from the working statuses instead of from `Full`.

## Traps

- **Filled is decided by the new `cum`.** `if o.cum == o.qty then Filled` tests the old value;
  the fill that completes the order (`Fill(6)` at `cum = 4`) then stays `PartiallyFilled`, and
  `Fills` and `EveryOrder` fail. Use `o.cum + q`.
- **Too late to cancel.** `case Cancel => o.(st := Canceled)` cancels a `Filled` order, and also a
  `PendingNew` one: `Absorbing`, `Ignored` and the `PendingNew` line of `Cancels` fail. A filled
  order's lots are executed; a cancel cannot undo them.
- **The fill bound is part of the guard.** Without `q > o.qty - o.cum`, `Fill(7)` at `cum = 4`
  overfills to 11 lots: `Fills`, `NoOverfill` and `Ignored` fail. Without `q == 0`, `Fill(0)` turns
  a `New` order into `PartiallyFilled` with nothing filled.
- **`o.qty - o.cum` is an `int`.** Comparing it is fine. Storing it in a `nat`
  (`var left: nat := o.qty - o.cum;`) gives "value does not satisfy the subset constraints of
  'nat'", because the verifier does not know `cum <= qty` for every order.
- **A misspelled constructor is a variable.** `case Acked =>` is a pattern that matches every
  event, so the cases below it are never reached. Dafny accepted it without a warning here; the
  tests fail on `Reject`, `Fill` and `Cancel`. Copy the constructor names from the datatype.
- **One passing test proves little.** `Step(Ord(10, 0, New), Ack)` is `New` with or without the
  `PendingNew` guard (R2). The universal lemmas catch what the tests miss.
- **The errors are on the lemmas.** `Step` has no `ensures`, so a wrong case shows up at a lemma's
  `{}`; the related location is the `ensures` line, which names the order and the event.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. On constructor values with no variables, though, a failing `assert` is false.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one case per event | `match e case Ack => … case Fill(q) => … case Cancel => …` | R1 |
| use an event's field | `case Fill(q) =>`, then `q` in that case | R1 |
| change one field | `o.(st := Canceled)` | R2 |
| change two fields from the old order | `o.(cum := o.cum + q, st := …)` | R2 |
| Filled exactly when the fill completes | `if o.cum + q == o.qty then Filled else PartiallyFilled` | R2, W1 |
| ignore a forbidden event | `if <not allowed> then o else <change>` | R3 |
| room left | `o.qty - o.cum` (an `int`; compare, do not store in a `nat`) | R3 |
| a working order | `Working(o.st)` (New or PartiallyFilled) | R3 |
| a test of the function | `lemma T() ensures F(<values>) == <value> {}` | R4 |
| a property for every order and event | `lemma P(o: Ord, e: Ev) requires … ensures … {}` | R4 |
| find the case behind a failing lemma | `assert Step(Ord(10, 4, Filled), Cancel) == …;` in a lemma of your own | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
