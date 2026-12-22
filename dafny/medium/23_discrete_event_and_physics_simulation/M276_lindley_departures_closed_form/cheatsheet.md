# M276 · Replaying a single-server queue log: Lindley's recursion in closed form: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or method whose name
starts with **Rn** there (R1 is `R1_below`, R2 `R2_name`, R3 `R3_witness`, R4 `R4_split`, R5
`R5_build`, R6 `R6_last`, W1 `W1_postage`, W2 `W2_marks`). Toggle its step and watch the same errors
appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, `if`, `for` loops with
invariants, sequences. **New here:** using an induction hypothesis that is an `exists` (take the
witness out with `:|`, prove the next `exists` with a new one), a case split that follows a
function's own `if`, a loop that builds a sequence, and an invariant with a guard for the value
that does not exist before the first pass.

**Symbols.** One server handles jobs one at a time, first come first served, and each service takes
`S` ticks.

| Name | Meaning |
|---|---|
| `a[k]` | the arrival time of job `k`, an integer tick |
| `S` | the length of one service, 5 ticks |
| `Max(x, y)` | the larger of the two |
| `Dep(a, k)` | the departure time of job `k`: the later of "it has arrived" and "job `k - 1` has left", plus `S` |
| busy period | a stretch of back-to-back services that begins with a job that did not have to wait. A job that arrives exactly as the previous one leaves did not wait, so after a tie job `k` can lie in several busy periods |
| `BusyFrom(a, j, k)` | job `j` did not have to wait, and job `k` leaves `k - j + 1` services after `a[j]` |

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M276` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that path does not imply that `ensures`; the error's own line is the branch it is about | the recursive call (R1), a witness (R3), an invariant (R5, R6) |
| assertion might not hold (+ related location: a conjunct of a predicate) | the asserted fact is not known there; the related location says which part of it | the step that would supply it |
| cannot establish the existence of LHS values that satisfy the such-that predicate | `var j :\| P(j);` was used where `exists j :: P(j)` is not known. The note about triggers that follows is not the cause here | the recursive call that supplies the `exists` (R1), before the `:\|` |
| function precondition could not be proved | a function is applied where its `requires` is not known, for example `BusyFrom(a, j, k)` without `j <= k` | put the bound first: `j <= k - 1 && …` (R2) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | a guard (R6), or other start values |
| this invariant could not be proved to be maintained by the loop | the invariants and one pass of the body do not give it again | a further invariant about the variable the body uses (R6) |
| value does not satisfy the subset constraints of 'nat' | a possibly negative number is used as a `nat`, such as `k - 1` at `k == 0` | a guard `k > 0 ==> …` (R6) |
| index out of range | `t[j]` where `j < \|t\|` is not known | the length invariant (R5) |
| out-parameter 'd' … might be uninitialized at this return point | nothing was assigned to `d` on that path | `d := [];` before the loop |

---

## Part 1 · `ClosedForm`

Statement: `Dep(a, k)` is at least `a[j] + (k - j + 1) * S` for every `j <= k`, and some job `j`
started a busy period that reaches job `k`, so that `j` gives exactly `Dep(a, k)`. (There can be more
than one such `j`; one is enough.) The two halves together say that the recursion computes a maximum.

The first half is a plain induction. The second is an induction whose hypothesis is an `exists`:
open it, decide which job is the witness now, and close the new `exists`.

### The induction hypothesis

**R1 · a recursive lemma call** changes the **context**. The lemma's `ensures` at `k - 1` becomes
known, for all `j <= k - 1` at once. The verifier unfolds `Low(s, k)` one level, to a term about
`Low(s, k - 1)`, and the hypothesis is about that same term. Only `j == k` is left, and the
definition gives it (the first probe). Without the call, nothing reaches back to an early price
(the second probe). `{:induction false}` turns off Dafny's automatic induction, which would make
this call by itself. Placeholders: `s: seq<int>` a list of prices, `k: nat` with `k < |s|`;
`Low(s, k)` is the lowest of the prices `s[0], …, s[k]`.

| Experiment | Verifier |
|---|---|
| probe `assert Low(s, k) <= s[k];` | ✓ known |
| probe `assert k > 4 ==> Low(s, k) <= s[0];` | ✗ unknown |
| off R1 `if k > 0 { R1_below(s, k - 1); }` | ✗ postcondition `ensures forall j: nat :: j <= k ==> Low(s, k) <= s[j]` |

### Opening an `exists`

**R2 · `i :| P(i);`** (assign such that) changes the **goal list**, then the **context**. First
`exists i :: P(i)` must be known. Then `i` names some value with `P(i)`, and nothing else about it
is known: not which one it is (the second probe). `var i: nat :| P(i);` declares `i` on the spot.
After a recursive call whose `ensures` is an `exists`, this gives the hypothesis's witness a name.
Placeholders: `s: seq<int>`, `v: int` a value that occurs in `s`.

| Experiment | Verifier |
|---|---|
| off R2 `i :\| i < \|s\| && s[i] == v;` | ✗ postcondition `ensures i < \|s\| && s[i] == v` |
| probe `assert v in s;` | ✓ known |
| probe `assert i == 0;` | ✗ unknown |

### Closing an `exists`

**R3 · `assert P(t);` before an `exists h :: P(h)` goal** changes the **context**. The verifier
never invents a witness. It tries only the values `t` for which `P(t)` already occurs in the proof.
When `P` is a named predicate, knowing the fact inside `P` is not enough: the probe is known, and
the `exists` still fails. Write the predicate itself, at the witness. Placeholders: `n: nat`;
`Half(n, h)` says that `h` is half of `n`, rounded down.

| Experiment | Verifier |
|---|---|
| probe `assert n == 2 * (n / 2) \|\| n == 2 * (n / 2) + 1;` | ✓ known |
| off R3 `assert Half(n, n / 2);` | ✗ postcondition `ensures exists h: nat :: Half(n, h)` |

### Splitting on the function's own test

**R4 · `if c { … } else { … }` in a lemma** changes the **context**. `c` is known on one side and
`!c` on the other, so a function defined by `if`-`then`-`else` becomes one of its two arguments.
Each side is its own path to the end and proves the `ensures` by itself, so each side names its own
witness. An error then points to the side that lacks one. A lemma is ghost code, never compiled, so
`c` may call a ghost function, as `Low` here. Placeholders: `s: seq<int>`, `k: nat` with `k < |s|`,
`y: int`; `Lower(x, y)` is the smaller of two numbers, and `Side(x, y, i)` says that side `i` (0 for
`x`, 1 for `y`) is the one it returns.

| Experiment | Verifier |
|---|---|
| probe `assert Lower(Low(s, k), y) == Low(s, k);` | ✗ unknown |
| probe `assert Low(s, k) == Lower(Low(s, k), y);` | ✓ known |
| off R4 `assert Side(Low(s, k), y, 0);` | ✗ postcondition `ensures exists i: nat :: i <= 1 && Side(Low(s, k), y, i)` |
| off R4 `assert Side(Low(s, k), y, 1);` | ✗ postcondition `ensures exists i: nat :: i <= 1 && Side(Low(s, k), y, i)` |

The two probes ask the same question, the first before the split and the second inside it.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** three-cent and five-cent stamps make every postage from 8 cents up.
`Stamps(n, x, y)` says that `x` three-cent and `y` five-cent stamps are worth `n` cents.

- **`n == 8`:** one of each is the witness (R3).
- **`n > 8`:** the recursive call (R1) says that some stamps are worth `n - 1`; `:|` calls them `x`
  and `y` (R2). Nothing else is known about them (the first probe).
- **Split** on whether there is a five-cent stamp (R4). With one, swap it for two three-cent stamps:
  one cent more. With none, there are at least three three-cent stamps (the second probe): swap those
  for two five-cent stamps, again one cent more.
- **Assert the predicate at `n`**, for the new stamps, on each side (R3).

| Experiment | Verifier |
|---|---|
| off W1 `assert Stamps(8, 1, 1);` | ✗ postcondition `ensures exists x: nat, y: nat :: Stamps(n, x, y)` |
| probe `assert y > 0;` | ✗ unknown |
| off W1 `assert Stamps(n, x + 2, y - 1);` | ✗ postcondition `ensures exists x: nat, y: nat :: Stamps(n, x, y)` |
| probe `assert x >= 3;` | ✓ known |
| off W1 `assert Stamps(n, x - 3, y + 2);` | ✗ postcondition `ensures exists x: nat, y: nat :: Stamps(n, x, y)` |

## Part 2 · `Departures`

Statement: return the sequence of all departure times. `Dep` is a `ghost function`: it exists only
for the verifier, so the code has to compute the times itself, in one pass over the log. The last
departure is all it has to remember.

**R5 · a loop that builds a sequence** changes the **goal list**. `t := t + [v];` appends `v`, and
the earlier entries keep their places. At the start of a pass the loop knows about `t` only what its
invariants say, and two are needed: how long `t` is, and that every entry written so far is right.
At `i == n` they are the two `ensures`. The second one indexes `t`, so without the first it is not
even well-formed. Placeholders: `n: nat`, the rule `3 * j + 1` for entry `j`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant \|t\| == i` | ✗ postcondition `ensures \|t\| == n` · ✗ invariant maintained `invariant forall j: nat :: j < i ==> t[j] == 3 * j + 1` · ✗ index `invariant forall j: nat :: j < i ==> t[j] == 3 * j + 1` |
| off R5 `invariant forall j: nat :: j < i ==> t[j] == 3 * j + 1` | ✗ postcondition `ensures forall j: nat :: j < n ==> t[j] == 3 * j + 1` |
| probe `assert t[i] == 3 * i + 1;` | ✓ known |

**R6 · a running variable with a guarded invariant** changes the **goal list** and the **context**.
`cur` holds the value of a recursive ghost function at `k - 1`, and only the invariant says so.
Before the first pass there is no such value: `Alt(s, -1)` is not even allowed. The guard `k > 0 ==>`
makes the invariant say nothing there. In a pass with `k > 0`, `cur` is `Alt(s, k - 1)`, which is
what the recursion needs. At the start of a pass the start value `0` is no longer known (the second
probe). Placeholders: `s: seq<int>`, nonempty; `Alt(s, k)` is the alternating sum
`s[k] - s[k - 1] + s[k - 2] - …`, down to `s[0]`.

| Experiment | Verifier |
|---|---|
| off R6 `invariant k > 0 ==> cur == Alt(s, k - 1)` | ✗ postcondition `ensures cur == Alt(s, \|s\| - 1)` |
| probe `assert k == 1 ==> cur == s[0];` | ✓ known |
| probe `assert cur == 0;` | ✗ unknown |
| probe `assert cur == Alt(s, k);` | ✓ known |

**W2 · R5 + R6:** mark the new lows, in one pass. `NewLow(s, k)` says that price `k` is below every
price before it. `t` collects the answers. The running variable `low` is not an answer itself: it is
the lowest price before price `k`, so price `k` is compared with it first, and `low` is updated last.
Without the invariant on `low`, the error is reported on the invariant about `t`: that is where the
unknown value ends up.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall j: nat :: j < k ==> t[j] == NewLow(s, j)` | ✗ postcondition `ensures forall k: nat :: k < \|s\| ==> t[k] == NewLow(s, k)` |
| off W2 `invariant k > 0 ==> low == Low(s, k - 1)` | ✗ invariant maintained `invariant forall j: nat :: j < k ==> t[j] == NewLow(s, j)` |
| probe `assert isNew == NewLow(s, k);` | ✓ known |
| off W2 `t := t + [isNew];` | ✗ invariant maintained `invariant \|t\| == k` |
| off W2 `if isNew { low := s[k]; }` | ✗ invariant maintained `invariant k > 0 ==> low == Low(s, k - 1)` |

## Traps

- **Assert the predicate, not its content.** `assert Dep(a, k) == a[j] + (k - j + 1) * S;` verifies,
  and the `exists` still fails, because the goal is about `BusyFrom` (R3).
- **Mind the last argument.** `assert BusyFrom(a, j, k - 1);` only repeats the hypothesis; the error
  stays (R3).
- **Bound the witness in the `:|`.** In `var j: nat :| BusyFrom(a, j, k - 1);` nothing says
  `j <= k - 1`, which `BusyFrom` requires: "function precondition could not be proved" on that
  line (R2).
- **`{:induction false}` is there for the first half.** With automatic induction Dafny proves the
  lower bounds with an empty body, but not the `exists`: automatic induction does not choose
  witnesses.
- **A tie is not a special case.** When job `k` arrives exactly as job `k - 1` leaves, both `k` and
  the old `j` are witnesses. The split works with `<=` and with `<`.
- **Job 0 has no predecessor.** `Max(a[0], free)` with `free == 0` is wrong for a log that starts at
  a negative time, and the integers allow one. Without a case for `k == 0`: "this invariant could
  not be proved to be maintained by the loop", on the entries invariant.
- **`Dep` is ghost.** `free := Dep(a, k);` is rejected before verification: "a call to a ghost
  function is allowed only in specification contexts". That is about the method. In `ClosedForm` you
  may use it anywhere, the test of an `if` included, because a lemma is ghost too (R4).
- **The running variable can be `d`'s last entry.** With `d[k - 1]` for `free`, the two invariants
  of R5 are enough. That is a correct solution too; `free` is the version that needs no history.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the induction hypothesis at `k - 1` | `if k > 0 { L(s, k - 1); }` | R1 |
| a name for the witness of a known `exists` | `var j: nat :\| j <= k - 1 && P(j);` | R2 |
| prove `exists j :: P(j)` | `assert P(t);` at your witness `t`, with the goal's own predicate | R3 |
| a function defined by `if` in the goal | split on its test; one witness per side | R4 |
| build a sequence in a loop | `t := t + [v];` with `invariant \|t\| == i` and `invariant forall j: nat :: j < i ==> t[j] == …` | R5 |
| remember a ghost function's previous value | `invariant k > 0 ==> cur == F(s, k - 1)` | R6 |
| a first step that differs | `if k == 0 then … else …` in the body | R6 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
