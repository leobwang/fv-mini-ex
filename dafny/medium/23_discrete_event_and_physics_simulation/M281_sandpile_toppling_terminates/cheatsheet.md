# M281 · Sandpile toppling terminates: a concave potential: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or method whose name
starts with **Rn** there (R1 is `R1_two`, R2 `R2_maybe`, R3 `R3_all` and `R3_call`, R4 `R4_find`,
R5 `R5_drain`, R6 `R6_pour`, W1 `W1_move`, W2 `W2_level`). Toggle its step and watch the same
errors appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, methods, `requires`/`ensures`, `while` loops with
invariants, sequences, slices and the update `s[i := x]` (`s` with entry `i` replaced by `x`).
**New here:** a ghost potential as the `decreases` measure of a loop, `exists` as a loop condition
with `var v :| …` to pick what it promises, one update lemma call per changed entry (some under an
`if`), generalizing a lemma so that it has an induction, and a log that proves what a loop did.

**Symbols.** A **sandpile** here is a row of `n` sites, `0` to `n - 1`, each holding some grains. A
site with at least 2 grains may **topple**: it gives one grain to each neighbour. Beyond each end
lies a **sink**: a grain that goes there is gone.

| Name | Meaning |
|---|---|
| `h: seq<int>` | the configuration: `h[v]` grains on site `v`; `n` is `\|h\|` |
| `Topple(h, v)` | `h` after site `v` topples: `h[v]` drops by 2, `h[v - 1]` and `h[v + 1]` grow by 1 if they exist |
| `A: seq<int>` | the log: the sites that toppled, in order |
| `Run(h, A)` | the configuration after the topplings in `A`; peels off the **last** entry of `A` |
| `Legal(h, A)` | every entry of `A` was a site with at least 2 grains when it toppled |
| `Stable(h)` | every site has fewer than 2 grains, so nothing can topple |
| `NonNeg(h)` | no site holds a negative number |
| `W(n, i)` | the weight `(i + 1) * (n - i)` of site `i`; it is `0` at the sinks, `i = -1` and `i = n` |
| `PhiTo(h, k)`, `Phi(h)` | the sum of `W(n, i) * h[i]` over the first `k` sites, and over all sites |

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M281` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a lemma call (R1, R2, R3), or an invariant (R6) |
| a precondition for this call could not be proved | a lemma's `requires` is not known at the call | an `if` around the call (R2), or an invariant that says it |
| value does not satisfy the subset constraints of 'nat' | a `nat` argument may be negative, here an index `i - 1` | an `if` around the call (R2) |
| index out of range | `h[v + 1]` where `v + 1 < \|h\|` is not known | an `if` around the call (R2) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | no value with that property is known to exist | the same property as in the condition (R4) |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny cannot guess a measure from this condition | `decreases` with a potential (R5) |
| decreases expression might not decrease | the measure is not known to get smaller in a pass | the lemma that says by how much it drops (R5) |
| decreases expression must be bounded below by 0 at end of loop iteration | the measure is not known to be `>= 0` before the pass | the lemma that says so, called in the body (R5) |
| this invariant could not be proved to be maintained by the loop | invariants + condition at the start of the body, then the body, do not give the invariant again | a lemma call in the body, or a missing invariant (R6) |
| this loop invariant could not be proved on entry | the invariant is false, or not known, before the first pass | an invariant that is plainly true at the start (W2) |

---

## Part 1 · `TopplePhi`

Statement: one toppling lowers `Phi` by exactly 2, at an end site as well as in the middle.

The number of grains cannot prove termination: a site in the middle only moves its grains. The
potential weighs each grain by its site. `W` is **concave**: at each site it lies above the average
of its two neighbours, with `W(n, i - 1) + W(n, i + 1) - 2 * W(n, i) == -2`. So sending two grains
from `i` to its neighbours costs 2. A sink has weight 0, so the equation is also right at the ends,
where a grain is lost. Example with `n = 3`, weights `3, 4, 3`: `[0, 2, 0]` has potential 8, and
after site 1 topples `[1, 0, 1]` has potential 6.

### One lemma call per update

**R1 · one lemma call per update** changes the **context**. The verifier does not see what an update
does to a recursive sum. `SqUpd` (in the exercise: `PhiUpd`) says it for **one** update. For two
updates in a row, name the list in the middle and call the lemma twice, each time on the list that
this update starts from; the verifier chains the two equations. Placeholders: `s: seq<int>` with at
least 2 entries, `t` the list in the middle, `Sq(s)` the sum of the squares of the entries.

| Experiment | Verifier |
|---|---|
| probe `assert Sq(t) == Sq(s) - s[0] * s[0] + 9;` | ✗ unknown |
| off R1 `SqUpd(s, 0, 3);` | ✗ postcondition `ensures Sq(s[0 := 3][1 := 4]) == Sq(s) - s[0] * s[0] - s[1] * s[1] + 25` |
| off R1 `SqUpd(t, 1, 4);` | ✗ postcondition `ensures Sq(s[0 := 3][1 := 4]) == Sq(s) - s[0] * s[0] - s[1] * s[1] + 25` |

### An update that may not happen

**R2 · a lemma call under an `if`** changes the **context** on one branch. `Sweep` sets entry `i` to
0, and entry `i + 1` too if there is one. The call for the second update goes under the same
condition. Without the `if` its arguments are not valid: `i + 1` may be too large (the first probe:
a precondition error), and an index `i - 1` may be negative (the second probe: "value does not
satisfy the subset constraints of 'nat'"). On the other path there is no update, and nothing to
say. Placeholders: `s: seq<int>`, `i: int` an index of `s`, `t` the list after the first update.

| Experiment | Verifier |
|---|---|
| off R2 `SqUpd(s, i, 0);` | ✗ postcondition `ensures Sq(Sweep(s, i)) <= Sq(s)` |
| probe `SqUpd(t, i + 1, 0);` | ✗ unknown |
| probe `SqUpd(t, i - 1, 0);` | ✗ unknown |
| off R2 `if i + 1 < \|s\| { SqUpd(t, i + 1, 0); }` | ✗ postcondition `ensures Sq(Sweep(s, i)) <= Sq(s)` |

### Worked combination

**W1 · R1 with arithmetic:** `s[i]` is the number of jobs of worker `i`. Moving one job from a worker
with `a` jobs to one with `b <= a - 2` jobs lowers the sum of the squares by at least 2: the change
is `(a - 1)² - a² + (b + 1)² - b² = 2 * (b - a) + 2`. One `SqUpd` call per changed entry gives the
squares, and the verifier does the arithmetic. The probe shows that the first update left entry `j`
alone, so either `s[j]` or `t[j]` may stand in the second call. Placeholders: `i` and `j` two
workers with `s[i] >= s[j] + 2`, `t` the list after the first update.

| Experiment | Verifier |
|---|---|
| off W1 `SqUpd(s, i, s[i] - 1);` | ✗ postcondition `ensures Sq(s[i := s[i] - 1][j := s[j] + 1]) <= Sq(s) - 2` |
| off W1 `SqUpd(t, j, s[j] + 1);` | ✗ postcondition `ensures Sq(s[i := s[i] - 1][j := s[j] + 1]) <= Sq(s) - 2` |
| probe `assert t[j] == s[j];` | ✓ known |

The exercise has three updates, the last two of them optional. The configuration between them,
after the second, depends on whether the second happened: `Topple`'s own `var h2 := …` line says it.

## Part 2 · `PhiNonNeg`

Statement: if no site holds a negative number, the potential is not negative. This makes it usable
as a measure: a number that drops by 2 each time and cannot go below 0 can drop only finitely often.

**R3 · a general lemma, then a call of it** changes the **context**. `Sq(s)` is not recursive. It is
`SqTo(s, k)`, the sum over the first `k` entries, at the one value `k == |s|`, so there is nothing to
do induction on, and an empty body fails. A lemma about **every** `k` has an induction: the call at
`k - 1` is allowed because `k - 1` is smaller, and `SqTo` unfolds one entry. (`R3_all` carries
`{:induction false}`, which turns off Dafny's automatic induction; without the attribute Dafny makes
this call by itself.) Placeholders: `s: seq<int>`, `k: nat` with `k <= |s|`.

| Experiment | Verifier |
|---|---|
| off R3 `if k > 0 { R3_all(s, k - 1); }` | ✗ postcondition `ensures SqTo(s, k) >= 0` |
| probe `assert Sq(s) >= 0;` | ✗ unknown |
| off R3 `R3_all(s, \|s\|);` | ✗ postcondition `ensures Sq(s) >= 0` |

A square is never negative. In the exercise an entry is a weight times `h[i]`, so your lemma also
needs a hypothesis about `h`.

## Part 3 · `Stabilize`

Statement: from a configuration without negative numbers, topple until it is stable. Return the
final configuration and the log `A`, which must be legal and must lead from `h0` to the result. The
log has at most `Phi(h0) / 2` entries. Without the log, a method that just returns a row of zeros
would do.

### Picking what a condition promises

**R4 · `exists` as a condition, then `r :| P(r);`** (assign such that) changes the **context**. Code
may test an `exists` when a range such as `0 <= i < |s|` bounds the variable. `r :| P(r);` is first
a **goal**, that some `r` has `P`, and the condition supplies it. Afterwards `P(r)` is known and
nothing else about `r`: not that it is the first one (last probe). When the condition is false, no
`i` satisfies it, which is what the first `ensures` says. A `while` condition works the same way: the
body starts with the `exists`, and after the loop the `exists` is false. Placeholders: `s: seq<int>`,
`lim: int`, `r: int` the result.

| Experiment | Verifier |
|---|---|
| probe `r :\| 0 <= r < \|s\| && s[r] > lim + 1;` | ✗ unknown |
| off R4 `r :\| 0 <= r < \|s\| && s[r] > lim;` | ✗ postcondition `ensures r == -1 ==> forall i :: 0 <= i < \|s\| ==> s[i] <= lim` |
| probe `assert s[r] > lim;` | ✓ known |
| probe `assert forall i :: 0 <= i < r ==> s[i] <= lim;` | ✗ unknown |

### A potential as the measure

**R5 · `decreases e` on a loop** changes the **goal list**. Dafny guesses a measure from a condition
like `i < n`, but not from an `exists`. With `decreases Sq(s)` each pass has two goals: the measure
gets smaller, and it was not negative before the pass. The measure may be ghost. It is a
**potential**: a number attached to the state only to prove that the loop stops. Both goals are facts
about a recursive function, so each needs a lemma call in the body. The call for "it drops" must come
before the assignment, while `s` is still the old list. The call for "it was not negative" is
simplest there too. Placeholders: `s: seq<int>`, the loop's variable.

| Experiment | Verifier |
|---|---|
| off R5 `decreases Sq(s)` | ✗ termination `while exists i :: 0 <= i < \|s\| && s[i] > 0` |
| off R5 `SqUpd(s, i, s[i] - 1);` | ✗ termination `while exists i :: 0 <= i < \|s\| && s[i] > 0` |
| off R5 `R3_call(s);` | ✗ termination `decreases Sq(s)` |

The three messages differ: "cannot prove termination; try supplying a decreases clause for the
loop", "decreases expression might not decrease", and "decreases expression must be bounded below by
0 at end of loop iteration".

### A log of what the loop did

**R6 · a log, and invariants that replay it** change the **goal list**. A jug holds `x0` litres, and
each pass pours a cup of 3. `Left(x0, L)` is what is left after the cups in `L`, and `Fits(x0, L)`
says that no cup took more than there was. The invariants say that the replay gives the current
state, and that every entry was allowed when it was made. Append at the **end**: both functions peel
off the last cup, so they unfold to the state before the pass with no step. The second probe puts
the cup at the front, and the verifier does not know what that replay gives. The third invariant
adds up what is left and what the log has used. Placeholders: `x0: nat`, `x: nat` the litres left,
`L: seq<int>` the log.

| Experiment | Verifier |
|---|---|
| off R6 `invariant x == Left(x0, L)` | ✗ postcondition `ensures x == Left(x0, L)` · ✗ invariant maintained `invariant Fits(x0, L)` |
| off R6 `invariant Fits(x0, L)` | ✗ postcondition `ensures Fits(x0, L)` |
| off R6 `invariant x + 3 * \|L\| == x0` | ✗ postcondition `ensures x < 3 && 3 * \|L\| <= x0` |
| probe `assert Left(x0, L + [3]) == x - 3;` | ✓ known |
| probe `assert Left(x0, [3] + L) == x - 3;` | ✗ unknown |

### Worked combination

**W2 · R3 + R4 + R5 + R6:** move jobs until no worker has 2 more than another, and count the moves.
The potential `Sq(s)` is the measure (R5): `W1_move` says that it drops, `R3_all` that it was not
negative. The same drop, kept as an invariant that adds up the moves and the potential that is left,
bounds the number of moves. After the loop that invariant still mentions the potential that is left;
one more call says that this is not negative (the two probes are before that call). Placeholders:
`s0` the start list, `s` the current one, `moves: nat`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant Sq(s) + 2 * moves <= Sq(s0)` | ✗ postcondition `ensures 2 * moves <= Sq(s0)` |
| off W2 `decreases Sq(s)` | ✗ termination `while exists i, j :: 0 <= i < \|s\| && 0 <= j < \|s\| && s[i] >= s[j] + 2` |
| off W2 `W1_move(s, i, j);` | ✗ termination `while exists i, j :: 0 <= i < \|s\| && 0 <= j < \|s\| && s[i] >= s[j] + 2` · ✗ invariant maintained `invariant Sq(s) + 2 * moves <= Sq(s0)` |
| off W2 `R3_all(s, \|s\|);` | ✗ termination `decreases Sq(s)` |
| probe `assert 2 * moves <= Sq(s0) - Sq(s);` | ✓ known |
| probe `assert 2 * moves <= Sq(s0);` | ✗ unknown |
| off W2 `R3_call(s);` | ✗ postcondition `ensures 2 * moves <= Sq(s0)` |

The exercise adds a log (R6) to this plan. Its lemma has a `requires`, so the loop must also keep
that hypothesis as an invariant.

## Traps

- **Without a `decreases` clause, missing invariants stay hidden.** While Dafny has no measure for
  the loop, it reports the termination error and treats the code after the loop as if the body had
  never run. `Stabilize` with all calls but no invariants and no `decreases` gives a single error,
  the termination one. Write the clause first.
- **The bound itself is not an invariant.** `invariant 2 * |A| <= Phi(h0)` fails twice, on entry and
  as not maintained: nothing ties `|A|` to the current `h`. Keep a fact that mentions the potential
  that is left (W2).
- **`while !Stable(h)` does not work.** `Stable` is a `ghost predicate`, so the whole loop body
  becomes ghost code: "assignment to non-ghost variable is not allowed in this context, because the
  statement is in a ghost context". Write the `exists` with its range (R4).
- **Call `TopplePhi` before the assignment.** `TopplePhi(h, v)` after `h` has changed speaks about a
  second toppling, so the decrease and the potential invariant fail. The place of `PhiNonNeg(h)`
  matters less. After the assignment it says that the new potential is not negative, and with the
  known drop the old one is not negative either. With both calls after the assignment the drop is
  not known, and the bound below 0 fails as well.
- **Give the grains to the neighbours.** With `h[v := h[v] - 2]` in place of `Topple(h, v)` the
  replay invariant is not maintained, and the decrease fails too, because `TopplePhi` speaks about
  `Topple(h, v)`.
- **Append at the end.** `Run` and `Legal` peel off the last entry. `[v] + A` breaks both invariants
  (R6).
- **`PhiUpd` takes the new value, not the change.** Its third argument is the number of grains
  afterwards: `h[v] - 2`, not `-2`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| what an update does to a recursive sum | the given update lemma, once per update, on the list it starts from | R1 |
| the same for an update that may not happen | the call under the update's own `if` | R2 |
| a fact about a sum over the whole sequence | a lemma for the first `k` entries by induction on `k`, then a call at `\|s\|` | R3 |
| loop while something can still be done | `while exists v :: 0 <= v < \|s\| && P(s[v])` | R4 |
| pick the thing to do | `var v :\| 0 <= v < \|s\| && P(s[v]);`, first in the body | R4 |
| prove that such a loop stops | `decreases Pot(s)`, and in the body one call for "it drops" and one for "it is `>= 0`" | R5 |
| prove that every action was allowed | append it to a log; invariants "replaying the log gives the state" and "the log is legal" | R6 |
| bound the number of passes | an invariant that adds the potential left and the cost of the passes; after the loop, the potential left is `>= 0` | W2 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
