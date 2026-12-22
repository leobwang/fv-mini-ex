# M207 · Open-page command sequences: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or method whose name
starts with **Rn** there. Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, methods, `requires`/`ensures`, datatypes and datatype
update `d.(f := v)`, sequences, slices `s[1..]`, `s[..k]`, `s[k..]` and updates `s[k := v]`, `for`
loops with invariants, a user-defined `Option` (E028), ghost functions (E046), a lemma proved by
induction with `{:induction false}` (E017), tuple destructuring (E054), a ghost variable (E025),
a "done + remaining" invariant (E039), sequence extensionality (E040), a lemma call in a method
(E032).
**New here:** an induction over a run of a partial step function (one that may fail with `None`);
`decreases` on the sequence when the first parameter is a state; the append lemma "a run of
`a + b` is a run of `a`, then of `b`"; building a command list one command at a time, with the
append lemma before each append; a cost invariant over the suffix of the requests; equations
between sequences that the verifier needs inside a datatype value.

**Symbols.** A DRAM chip has `NB = 4` **banks** (`BankId`: an int `b` with `0 <= b < 4`), each
holding `NR = 8` **rows** (`Row`: an int `r` with `0 <= r < 8`). A bank reads only from its **open
row**: the one row it has copied into its **row buffer**, a latch next to the bank's cell array.
`Rows` holds every bank's open row: `open[b] == Some(r)` when row `r` is
open in bank `b`, `None` when `b` is closed. A `Dram(open, log)` state also keeps `log`, the
`(bank, row)` pairs read so far. The commands, three of the many that the DDR4 standard (JEDEC
JESD79-4) defines, with no timing (the timing rules are M205, M206 and H121):

| Command | Legal when | Effect |
|---|---|---|
| `ACT(b, r)` (activate) | bank `b` closed | row `r` opens: `open[b := Some(r)]` |
| `RD(b)` (read) | bank `b` open | logs `(b, open[b].val)` |
| `PRE(b)` (precharge) | bank `b` open (this model's rule) | bank closes: `open[b := None]` |

DDR4 itself accepts a `PRE` to a closed bank and does nothing; this model rejects it. That changes
no answer here: a shortest command sequence never precharges a closed bank.

`Step(d, c)` is the state after `c`, or `None` when `c` is illegal; `Run(d, cmds)` runs `cmds` in
order and is `None` as soon as one is illegal. A **request** `(b, r)` asks to read row `r` of bank
`b`. The **open-page** policy leaves the row open after a read:

| Request `(b, r)` when | Name | Commands | Cost |
|---|---|---|---|
| `open[b] == Some(r)` | row hit | `RD(b)` | 1 |
| `open[b] == None` | closed bank | `ACT(b, r)`, `RD(b)` | 2 |
| `open[b] == Some(r')`, `r' != r` | conflict | `PRE(b)`, `ACT(b, r)`, `RD(b)` | 3 |

`Cost(open, reqs)` adds those costs along `reqs`, with row `r` open after each request. The spec
of `ServeAll` asks for exactly `Cost(open, reqs)` commands, which rules out closing the row after
every read (the close-page policy), and for a log equal to `reqs`, which fixes the reads and
their order. No command sequence that reads `reqs` is shorter than the open-page one: each
request needs its `RD`, and each change of row in a bank needs an `ACT`, plus a `PRE` when another
row is open.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

A step can be a `decreases` or `invariant` line: commenting it out removes that annotation.
Error kinds are the messages under *Reading the verifier output*. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M207` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that path does not imply that `ensures`; in an induction, the path is the branch the error points to | the sequence equation (R3) or the recursive call (R2) that branch is missing |
| cannot prove termination; try supplying a decreases clause | the recursive call does not make the default measure (the parameters in order, the state first) smaller | `decreases \|a\|` (R1) |
| a precondition for this call could not be proved (+ related location: the lemma's `requires`) | at a `RunAppend` call, `Run(…, cmds) == Some(…)` is not known for the current `cmds` | the `RunAppend` call before the previous append (W2) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a step at the end of the body (R6, R7), or a missing `RunAppend` call |
| out-parameter 'cmds', which is subject to definite-assignment rules, might be uninitialized at this return point | the stub never assigns `cmds` | `cmds := [];` before the loop |

---

## Part 1 · `ServeAll`

Statement: from the open rows `open`, return commands `cmds` such that `Run(Dram(open, []), cmds)`
succeeds, its log is exactly `reqs`, and `|cmds| == Cost(open, reqs)`. `Run` is recursive, so the
verifier unfolds it only a level or two: a `Run` over a list built in a loop needs a lemma, proved
by induction, that splits a run of `a + b` into a run of `a` and a run of `b`. Its statement is
frozen above `ServeAll` as `RunAppend`: you write its `decreases` and its proof, then use it once
per command.

### The append lemma

**R1 · `decreases |ms|`** on a lemma changes the **goal list**: every recursive call must make
`|ms|` smaller. Without it Dafny measures the parameters in order, the state first; the next state
`Go(l, ms[0])` (in the exercise, `Step(d, a[0]).val`) is not a part of the old one, so that measure
does not go down, even though `ms[1..]` is shorter. Placeholders: the lift `l: Lift`, the moves
`ms: seq<Mv>`, all `Ring`, and the end state `l1`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases \|ms\|` | ✗ termination `R1_ringonly(Go(l, ms[0]).get, ms[1..], l1);` |

**R2 · an induction over a run that succeeded** changes the **context**. The `requires`
`Ride(l, ms) == Just(l1)` unfolds one level by itself: the first move was legal, so
`Go(l, ms[0]).Just?`, and the rest of the run went from `Go(l, ms[0]).get` to the same `l1`. The
recursive call at that next state and `ms[1..]` is the induction hypothesis. `{:induction false}`
turns off Dafny's own induction, so the call is needed. Placeholders: `l l1: Lift`,
`ms: seq<Mv>`; the claim is that the ring log never shrinks.

| Experiment | Verifier |
|---|---|
| probe `assert Go(l, ms[0]).Just?;` | ✓ known |
| off R2 `R2_grow(Go(l, ms[0]).get, ms[1..], l1);` | ✗ postcondition `ensures \|l1.rings\| >= \|l.rings\|` |

**R3 · two sequence equations** change the **context** of an induction on an append `a + b`. A
front-recursive function (`Tot` in R3, `Ride` in W1, `Run` in the exercise) unfolds on
`(a + b)[1..]`, while the induction hypothesis speaks about `a[1..] + b`. The verifier sees that
the two are equal only when asked: `assert (a + b)[1..] == a[1..] + b;` (extensionality). In the
base case `a == []` the same goes for `a + b` and `b`. Placeholders: `a b: seq<int>`, `Tot` the
sum.

| Experiment | Verifier |
|---|---|
| off R3 `assert a + b == b;` | ✗ postcondition `ensures Tot(a + b) == Tot(a) + Tot(b)` |
| off R3 `assert (a + b)[1..] == a[1..] + b;` | ✗ postcondition `ensures Tot(a + b) == Tot(a) + Tot(b)` |

### Worked combination

**W1 · R1 + R2 + R3:** running `a + b` is running `a`, then `b` from where `a` stopped. The
guide states it with an `if` instead of a `requires`, so its `a != []` case splits on the first
move: when that move is impossible both sides are `Nope`, and only the other case needs the
call. The exercise's `RunAppend` has a `requires Run(d, a) == Some(d1)` instead, so its first step
is known to be legal (R2) and no split is needed.

| Experiment | Verifier |
|---|---|
| off W1 `decreases \|a\|` | ✗ termination `W1_append(Go(l, a[0]).get, a[1..], b);` |
| off W1 `assert a + b == b;` | ✗ postcondition `ensures Ride(l, a + b) == (if Ride(l, a).Just? then Ride(Ride(l, a).get, b) else Nope)` |
| off W1 `assert (a + b)[1..] == a[1..] + b;` | ✗ postcondition `ensures Ride(l, a + b) == (if Ride(l, a).Just? then Ride(Ride(l, a).get, b) else Nope)` |
| off W1 `W1_append(Go(l, a[0]).get, a[1..], b);` | ✗ postcondition `ensures Ride(l, a + b) == (if Ride(l, a).Just? then Ride(Ride(l, a).get, b) else Nope)` |

### The loop

**R4 · a "done + remaining" invariant for a front-recursive function** changes the **goal
list**. `acc + Tot(a[i..]) == Tot(a)` holds at `i = 0`; after the loop `a[|a|..]` is empty, so it
gives the postcondition; and each pass keeps it, because `Tot(a[i..])` unfolds by itself to
`a[i] + Tot(a[i + 1..])`. The prefix form `acc == Tot(a[..i])` would need an append lemma (R3).
`Cost` also peels off the front, and its state (the open rows) changes along the way, so the
exercise's cost invariant is in this form, with `Cost` of the rest taken from the current rows.
Placeholders: `a: seq<int>`, the total `acc`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant acc + Tot(a[i..]) == Tot(a)` | ✗ postcondition `ensures acc == Tot(a)` |
| probe `assert Tot(a[i..]) == a[i] + Tot(a[i + 1..]);` | ✓ known |

**R5 · a run of one command, `Ride(l, [m])`,** changes the **context** with no step: the verifier
unfolds `Ride` twice (the move, then the empty rest) and knows it is `Go(l, m)`. Two moves need a
third unfolding. The verifier makes it for a constant list such as `[Up, Up]`, but not for a list
whose moves are variables: `[m, m]` stays unknown even when `m == Up`. (A constant `[Ring, Ring]`
fails for another reason: the verifier does not see by itself that `(r + [f]) + [f]` is
`r + [f, f]`.) The exercise's commands contain the variables `b` and `r`, so a whole
`[ACT(b, r), RD(b)]` or `[PRE(b), ACT(b, r), RD(b)]` is like `[m, m]`: `Run` is unfolded only at
its first command, and a slice equation such as `[ACT(b, r), RD(b)][1..] == [RD(b)]` does not
change that. So build the command list **one command at a time**: after
`RunAppend` at the current list and `[c]`, the run of the longer list is the run of `[c]` from
the current state, which is one `Step`. Placeholders: `l: Lift`, `m: Mv`.

| Experiment | Verifier |
|---|---|
| probe `assert Ride(l, [m]) == Go(l, m);` | ✓ known |
| probe `assert l.floor == 0 ==> Ride(l, [Up, Up]) == Just(l.(floor := 2));` | ✓ known |
| probe `assert m == Up && l.floor == 0 ==> Ride(l, [m, m]) == Just(l.(floor := 2));` | ✗ unknown |
| probe `assert Ride(l, [Ring, Ring]) == Just(l.(rings := l.rings + [l.floor, l.floor]));` | ✗ unknown |

### Worked combination

**W2 · R5 + W1:** drive the lift to the top floor, building the move list one move at a time.
The invariant says the list so far runs from `l` to the lift at the current floor `f`. Each pass
calls W1 at the current list and `[Up]` **before** appending; afterwards `Ride(l, ms + [Up])` is
the run of the one move `[Up]` from that lift, which R5 unfolds. The exercise's loop is the same,
with up to three appends per pass, each with its own `RunAppend` call, and a second invariant
for the cost (R4).

| Experiment | Verifier |
|---|---|
| off W2 `invariant Ride(l, ms) == Just(l.(floor := f))` | ✗ postcondition `ensures Ride(l, ms) == Just(l.(floor := 3))` |
| off W2 `W1_append(l, ms, [Up]);` | ✗ invariant maintained `invariant Ride(l, ms) == Just(l.(floor := f))` |

### The end of the body

**R6 · `assert a[..i + 1] == a[..i] + [a[i]];`** changes the **context**. A log that grew by
`a[i]` is `a[..i] + [a[i]]`; the invariant at the next pass names it `a[..i + 1]`. When the two
appear inside a datatype value (a `Lift`, a `Dram`, an `Option`), no equation between the
sequences is a goal, so the verifier does not compare them: the assert makes it. In the exercise
the log is `reqs[..i] + [(b, r)]`. Placeholders: `f: int`, `a: seq<int>`, `i < |a|` with
`a[i] == f`.

| Experiment | Verifier |
|---|---|
| off R6 `assert a[..i + 1] == a[..i] + [a[i]];` | ✗ postcondition `ensures Go(Lift(f, a[..i]), Ring) == Just(Lift(f, a[..i + 1]))` |

**R7 · `assert t == s[k := v];`** changes the **context**. After two updates of entry `k`
(through `0`, the way a conflict goes through `None`), or after none because `t[k]` was already
`v` (a row hit), `t` equals `s[k := v]` element by element, but the verifier compares two
sequences only when an equation between them is a goal. A function of them (`Tot(t)` and
`Tot(s[k := v])`, or `Cost(cur, …)` and `Cost(before[b := Some(r)], …)`) is not such a goal. In a
loop body, where the variable is reassigned, a ghost snapshot `ghost var before := cur;` at the
top names the old value. Placeholders: `s t: seq<int>`, `k < |s|`, `v: int`.

| Experiment | Verifier |
|---|---|
| probe `assert t[k] == v;` | ✓ known |
| probe `assert Tot(t) == Tot(s[k := v]);` | ✗ unknown |
| off R7 `assert t == s[k := v];` | ✗ postcondition `ensures Tot(t) == Tot(s[k := v])` |

## Traps

- **`decreases |a|` on the append lemma.** The default measure starts with the state `d`, and
  the next state `Step(d, a[0]).val` is not a part of it: "cannot prove termination" at the
  recursive call (R1). It goes on its own line between `// END SPEC` and the `{`.
- **`{:induction false}` on the frozen `RunAppend`.** Without it, Dafny's own induction would prove
  the lemma with just the two sequence equations, no recursive call. The frozen statement carries
  it so that the stub fails and the induction is written out, as in every run lemma of this topic.
- **Why the lemma is about every start state.** The loop calls it at `Dram(open, [])` and the
  current `cmds`, which grow; a lemma about the start state and the empty list would say nothing
  there, and its induction would fail (the recursive call is at a different state).
- **One command at a time.** Appending `[PRE(b), ACT(b, r), RD(b)]` (or the two-command miss) after
  one `RunAppend` call leaves the `Run` invariant "not maintained": `Run` over a list of several
  commands built from the variables `b` and `r` is unfolded only at its first command, and slice
  equations do not fix that (R5). Three single appends, each after its own call, verify.
- **The cost invariant runs over the suffix.** `|cmds| == Cost(open, reqs[..i])` is not
  maintained: `Cost` peels off the front, so the prefix form needs an append lemma for `Cost`.
  The suffix form, commands so far + `Cost` of the rest from the current rows == the whole cost,
  unfolds by itself (R4).
- **Two equations at the end of the body.** The log step (R6) and the "`cur` is the old `cur`
  updated at `b`" step (R7). Without them the invariants are "not maintained", though true: after
  a row hit `cur` was never updated, and after a conflict it was updated twice.
- **A failed `ensures` or invariant is assumed afterwards.** The first error can hide later ones;
  fix it first.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a run whose first parameter is a state | `lemma {:induction false} L(d: S, a: seq<C>, …)` with `decreases \|a\|` | R1 |
| the hypothesis for a run that succeeded | `if a != [] { L(Step(d, a[0]).val, a[1..], …); }` | R2 |
| unfold a front-recursive function on `a + b` | `assert (a + b)[1..] == a[1..] + b;`; base case `assert a + b == b;` | R3 |
| a run of `a + b` from where `a` stopped | `requires R(s, a) == Some(s1) ensures R(s, a + b) == R(s1, b)` | W1 |
| a cost or sum over the rest of a loop | `invariant done + F(cur, s[i..]) == F(start, s)` | R4 |
| extend a command list, keeping its run known | `L(d0, cmds, [c], dcur); cmds := cmds + [c];` (one command per call) | R5, W2 |
| a log that grew by one element | `assert s[..i + 1] == s[..i] + [s[i]];` | R6 |
| a sequence equal to an update of its old value | `ghost var before := t;` at the top, `assert t == before[k := v];` at the end | R7 |
| try a checkpoint | on a copy: `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
