# E052 · Lexicographic decreases: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** recursive functions with `ensures`, lemmas, sequences and slices `s[1..]`, and that
every recursive call must terminate (`decreases e`: one number that goes down at each call and stays
at least 0). **New here:** a `decreases` clause with several components (a lexicographic tuple), and
the measure Dafny uses when there is no clause.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a probe that is a whole clause or call lists its errors instead |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E052` checks that. A termination error
points at the recursive call that does not make the measure smaller.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| cannot prove termination; try supplying a decreases clause | there is no `decreases` clause, and the default measure (the parameters in order, R2) does not go down at this call | write a `decreases` tuple in the right order (R1) |
| decreases clause might not decrease | the `decreases` you wrote does not go down at this call | put first the component that goes down at this call (R1) |
| function precondition could not be proved | a call to a function does not meet its `requires` (in this exercise: a `requires` added in the gap, at the call in `AllStarts`) | do not restrict the function; fix the measure instead |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the context at that return does not imply the `ensures` | a recursive lemma call that supplies the fact (W1) |

---

## Part 1 · `Moves`

Statement: `Moves(col, row)` counts the steps of a two-digit counter (`row` = tens, `col` = ones)
down to 0. A step lowers `col` by 1, or, when `col` is 0, lowers `row` by 1 and resets `col` to 9.
So `Moves(col, row) == 10 * row + col`. The body and the `ensures` are frozen; the missing line,
in the gap between the two spec regions, is the termination measure.

### Several components in one measure

**R1 · `decreases e1, e2`** changes the **goal list**: at every recursive call the verifier must
prove that the tuple got smaller in dictionary order, that is, `e1` went down, or `e1` stayed the
same and `e2` went down. Each component must stay at least 0 (automatic for `nat` and for lengths).
Once `e1` goes down, `e2` may jump up by any amount. A component may be any expression, such as a
length `|s|`. Placeholders: the countdown `k: nat` and the list `s: seq<nat>`; the refill call
`R1_Total(s[0], s[1..])` makes `k` jump up to `s[0]` but makes the list shorter, so `|s|` goes
first.

| Experiment | Verifier |
|---|---|
| off R1 `decreases \|s\|, k` | ✗ termination `else if \|s\| > 0 then R1_Total(s[0], s[1..])` |

Without the clause, Dafny uses `k, s` (R2), and at the refill call `k` may go up.

### The measure Dafny picks

**R2 · no `decreases` clause** changes nothing you wrote, but fixes the **goal list**: for a
function or lemma, Dafny uses the parameters **in order** as the tuple. `R2_Total(s, k)` has the
list first, so its default `decreases s, k` works. A sequence counts as smaller when it is a slice
of itself (`s[1..]`, `s[..i]`). Putting the components in the other order fails, and so does adding
them into one number: `s[0]` can be any size, so `|s| + k` can go up at the refill call.
Placeholders: as R1, with the parameters swapped to `(s: seq<nat>, k: nat)`.

| Experiment | Verifier |
|---|---|
| probe `decreases s, k` | ✓ known |
| probe `decreases k, \|s\|` | ✗ termination `else if \|s\| > 0 then R2_Total(s[1..], s[0])` |
| probe `decreases \|s\| + k` | ✗ termination `else if \|s\| > 0 then R2_Total(s[1..], s[0])` |

The first probe writes out the default and changes nothing. In `Moves(col, row)` the default is
`col, row`, and at the reset call `col` goes from 0 up to 9: that is the stub's error.

### Worked combinations

**W1 · R1 + R2 for a lemma:** a recursive lemma is checked for termination exactly like a function,
and its default is also its parameters in order (here `k, s`). `W1_total(k, s)` proves
`R1_Total(k, s) == k + Sum(s)` by following `R1_Total`'s own calls, so it needs `R1_Total`'s
measure. `{:induction false}` stops Dafny from trying an induction of its own, so the two recursive
calls are needed.

| Experiment | Verifier |
|---|---|
| off W1 `decreases \|s\|, k` | ✗ termination `W1_total(s[0], s[1..]);` |
| off W1 `W1_total(k - 1, s);` | ✗ postcondition `ensures R1_Total(k, s) == k + Sum(s)` |
| probe `W1_total(k - 1, s + [1]);` | ✗ termination `W1_total(k - 1, s + [1]);` |
| off W1 `W1_total(s[0], s[1..]);` | ✗ postcondition `ensures R1_Total(k, s) == k + Sum(s)` |
| probe `W1_total(k + 100, s[1..]);` | ✓ known |

The two probes are the dictionary order at work: a longer list is rejected even though `k` went
down, while a shorter list allows `k` to jump up by 100.

The exercise is R2 then R1: the default `col, row` fails at the reset call, so the tuple must start
with the component that goes down there.

## Traps

- **The checker cannot force the tuple.** `decreases 10 * row + col` also verifies, because `col`
  resets to a fixed 9, so one number can count the steps. That number is the closed form itself;
  when the reset value has no bound (R2's `s[0]`), no simple sum works and the tuple is the way.
  The intended answer (H3) is the tuple.
- **The default is the parameters in order,** for functions and lemmas. Swapping two parameters can
  turn a function that terminates "by itself" into one that needs a clause (R1 vs R2).
- **Two different messages.** With no clause: "cannot prove termination; try supplying a decreases
  clause". With a clause that is wrong: "decreases clause might not decrease". Both point at the call.
- **Two `decreases` lines are joined into one tuple,** in the order written: `decreases k` on one
  line and `decreases |s|` on the next mean `decreases k, |s|`. Write one clause.
- **Sequences shrink only to a slice of themselves.** `s[1..]` is smaller than `s`, but a shorter
  list built another way (`[7] + s[2..]`) is not; measure `|s|` for that.
- **The gap takes a clause, not a restriction.** A `requires` there makes `AllStarts` fail with
  "function precondition could not be proved".

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a measure with two parts | `decreases e1, e2` (e1 goes down, or e1 stays and e2 goes down) | R1 |
| a part that may jump up | put it second: it may grow whenever the first part goes down | R1 |
| a list's length as a part | `decreases \|s\|, k` | R1 |
| know the default | no clause = the parameters in order, e.g. `decreases col, row` for `Moves(col, row)` | R2 |
| see the default fail | "cannot prove termination; try supplying a decreases clause" at the call | R2 |
| terminate a recursive lemma | the same `decreases` clause on the lemma | W1 |
| a lemma that must call itself | `lemma {:induction false} L(...)` | W1 |
