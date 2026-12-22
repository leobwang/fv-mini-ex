# M263 · Emergency-stop latch over an input trace: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and its
view `v@`, structs with `bool` fields, `spec fn`, arithmetic in spec code on `int`. **New here:** code
that keeps a small state (a flag and a counter) against a spec that looks back over the whole trace
with `exists` and `forall`; witnesses; naming a spec predicate so that quantifiers can use it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M263` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the entries invariant or the length (R5) |
| invariant not satisfied before loop | the invariant is false, or not known, at `j == 0` | the start values, or a guard such as `c < j ==> …` in front of a fact about an earlier step |
| invariant not satisfied at end of loop body | invariant + body do not give the invariant for `j + 1` | name the predicate that decides this step (R2), or a stronger invariant about the counter (R4) |
| assertion failed | the asserted fact is not known there | the invariant it rests on; split a `<==>` into two `==>` asserts to see which direction fails |
| possible arithmetic underflow/overflow | an exec `+` may leave its type's range | a bound on the counter in the invariant (R4) |
| cannot call function `…` with mode spec | the code called a `spec fn` | write the test out on the struct's fields |
| note: while loop: not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus listed only the first failures of that loop (`while` also means a `for` loop) | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` marks a part not proved | a hint only: under a failed `<==>` it can mark the direction that does hold |

In the trees Verus writes `old(x)` for a parameter `x` as it was passed, `spec_vec_len(v)` for
`v.len()`, `v.view().index(k)` for `v[k]`, and `tmp%` for a value it has no name for.

---

## Part 1 · `run`

Statement: `ins[j]` holds the stop button, the reset button and the commanded speed at control step
`j`. Step `k` completes a valid reset if the last `hold` steps (`hold >= 1`), `k` included, all have the
reset button down, the stop button up and speed 0; no step before step `hold - 1` can complete one, since
fewer than `hold` steps have been seen. The motor is stopped at step `j` if the stop button was
pressed at some `i <= j` and no step in `i + 1 ..= j` completed a valid reset. Return `out` with
`out[j] == 0` while stopped and `out[j] == ins[j].cmd` otherwise.

The guide's object is a weather log `s: Seq<Day>`, where a `Day` has the fields `rain` and `sun`.

### Facts about the trace

**R1 · a witness for `exists|i| P(i)`** changes the **context**. To prove an `exists`, the verifier
does not search. It tries the terms that already appear and match the trigger, here `s[..].rain`.
Naming `s[j - 1]` does two jobs: it uses the `forall` in `requires` at `j - 1`, and it offers `j - 1`
as the witness. Exec code that reads the same field, such as `if s[j - 1].rain`, names it as well;
`let d = s[j - 1];` alone does not, because the trigger includes `.rain`. So in the exercise a press at
step `j` is found without help: the code tests `pressed` at `j`. Placeholders: `s: Seq<Day>`,
`rained(s, j)` = it rained on some day `i <= j`, and three rainy days just before `j`.

| Experiment | Verifier |
|---|---|
| off R1 `assert(s[j - 1].rain);` | ✗ postcondition `rained(s, j)` |

**R2 · naming a predicate at the current index, `assert(b <==> P(s@, j as int));`** changes the
**context**. A quantifier whose trigger is `P(s, k)` is used only at `P` terms that appear. The code
computes the same condition from the elements, but that mentions no `P`. The assert mentions it, the
body of `P` is then unfolded automatically, and the bool `b` is tied to it in both directions.
Placeholders: `storm(s, k)` = days `k - 1` and `k` were both rainy, no storm before day `j`.

| Experiment | Verifier |
|---|---|
| probe `assert(b <==> s[j - 1].rain && s[j as int].rain);` | ✓ known |
| off R2 `assert(b <==> storm(s@, j as int));` | ✗ postcondition `b <==> exists\|k: int\| 0 <= k <= j && #[trigger] storm(s@, k)` |

The probe shows that the values were never in doubt. Only the name was missing.

### The state of the loop

**R3 · a flag with the invariant `b <==> P(s@, j - 1)`** changes the **goal list**. At the top of a
pass the last day seen is `j - 1`. So before the loop `P` must be false at `-1`, where no day has been
seen, and one pass must take `P` at `j - 1` to `P` at `j`, in both directions. After the loop it is `P`
at the last day. `j - 1` in spec code is an `int`, so `-1` is fine. Placeholders: `P` is `rained`.

| Experiment | Verifier |
|---|---|
| probe `assert(!rained(s@, -1));` | ✓ known |
| off R3 `b <==> rained(s@, j - 1),` | ✗ postcondition `b <==> rained(s@, s.len() - 1)` |
| probe `assert(b <==> rained(s@, j as int));` | ✓ known |

The last probe stands at the end of the body: it is the invariant for the next `j`.

**R4 · a counter of "how many in a row, up to now"** changes the **goal list**. One invariant says what
the counter means, for the last `c` days, and one bounds it for the next `+ 1`. The counter goes back
to 0 when the row is broken. Placeholders: `c: usize`, rainy days in a row.

| Experiment | Verifier |
|---|---|
| off R4 `c <= j,` | ✗ overflow `c = c + 1` · ✗ postcondition `c <= s.len()` · ✘ `c + 1 < 4294967296` · ✘ `c + 1 < 18446744073709551616` |
| off R4 `forall\|m: int\| j - c <= m < j ==> #[trigger] s[m].rain,` | ✗ postcondition `forall\|m: int\| s.len() - c <= m < s.len() ==> #[trigger] s[m].rain` |
| probe `assert(c >= 2 ==> s[j - 1].rain && s[j as int].rain);` | ✓ known |
| probe `assert(j >= 1 && s[j - 1].rain && s[j as int].rain ==> c >= 2);` | ✗ unknown |

The last two probes stand after the update. The invariants say that the row is **at least** `c` long.
They hold for `c == 0` on any log, so nothing follows from a small `c`. The exercise needs both
directions, and the missing invariant is yours to find. The two `✘` lines for `c <= j` are Verus
checking both possible sizes of `usize` (32 and 64 bits).

### The output

**R5 · an exact output, `out[k] == if C(k) { a } else { b }` for every `k`,** changes the **goal list**:
the invariant says it for the entries pushed so far, and `out.len() == j` says which entry the next
push is. Being an equality, it rules out an output that is always 0. Placeholders: `C(k)` is `s[k].sun`,
`out: Vec<i32>`. (The suffix in `25i32` is needed because both branches are literals; a branch such as
`t[k]` has a type of its own.)

| Experiment | Verifier |
|---|---|
| off R5 `out.len() == j,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < j ==> #[trigger] out[k] == if s[k].sun { 25i32 } else { 10i32 }` · ✗ postcondition `out.len() == s.len()` · ✘ `spec_vec_len(out) == spec_vec_len(old(s))` |
| off R5 `forall\|k: int\| 0 <= k < j ==> #[trigger] out[k] == if s[k].sun { 25i32 } else { 10i32 },` | ✗ postcondition `forall\|k: int\| 0 <= k < s.len() ==> #[trigger] out[k] == if s[k].sun { 25i32 } else { 10i32 }` |

### Worked combination

**W1 · R1 + R3 + R5:** is the soil wet, for every day of the log. `wet(s, j)` says that it rained on
some day `i <= j` and that the sun has not come out since. The code keeps one flag `w`. Rain sets it, and
sun clears it only on a day without rain. The flag is updated first and pushed afterwards, so `out[j]`
talks about day `j` itself. Placeholders: `out: Vec<bool>`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: int\| 0 <= k < j ==> #[trigger] out[k] == wet(s@, k),` | ✗ postcondition `forall\|k: int\| 0 <= k < s.len() ==> #[trigger] out[k] == wet(s@, k)` · ✘ `out.view().index(k) == wet(old(s).view(), k)` |
| off W1 `w <==> wet(s@, j - 1),` | ✗ invariant maintained `forall\|k: int\| 0 <= k < j ==> #[trigger] out[k] == wet(s@, k)` |
| probe `assert(w == wet(s@, j as int));` | ✓ known |

W1 needs no extra assert: the clearing condition `s[k].sun` is about one day, and the code reads that
day. In the exercise the clearing condition spans `hold` steps and is a predicate of its own, so it has
to be named (R2) and tied to a counter (R4).

## Traps

- **A press wins over a reset.** If both buttons are down, the step does not ask for a reset and the
  latch is set. Test `pressed` first. The other order (`held >= hold` first) is right only because
  `hold` is not 0, and the loop knows that only if `1 <= hold` is restated in the invariant.
- **A reset with a nonzero command does not count,** not even one step of it. Otherwise the motor would
  start in the very step that completes the reset.
- **`asks_reset(x)` is a `spec fn`:** calling it in an exec `if` gives "cannot call function `…` with
  mode spec". Write the three tests on `x.reset`, `x.pressed` and `x.cmd`.
- **`hold` is a `usize`, but the spec functions take an `int`:** write `hold as int` and `j as int`
  (otherwise rustc error E0308, "expected `int`, found `usize`"). `j - 1` is already an `int`.
- **`latched` talks about the last step seen.** With `j as int` in place of `j - 1` in its invariant,
  Verus reports "invariant not satisfied before loop" and "invariant not satisfied at end of loop body".
- **A fact about the step before the row needs a guard.** When the row reaches back to step 0 there is no
  earlier step, and `ins[-1]` in spec code is an unknown value, not an error. Without the guard: "invariant
  not satisfied before loop".
- **Do not trust the tree's `✘` under a failed `<==>`.** If a counter invariant is missing, the tree marks
  the same direction whichever one it is. Two asserts with `==>` tell them apart.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `exists\|i\| P(i)` | name the witness: `assert(P(w));`, or read the field in the trigger in exec code | R1 |
| let a quantifier over `P(s, k)` use step `j` | `assert(b <==> P(s@, j as int));` | R2 |
| a flag that equals a look-back predicate | `invariant b <==> P(s@, j - 1)` | R3 |
| a counter of the last steps in a row | `invariant c <= j, forall\|m: int\| j - c <= m < j ==> …s[m]…` | R4 |
| "every entry pushed so far is right" | `invariant out.len() == j, forall\|k: int\| 0 <= k < j ==> #[trigger] out[k] == …` | R5 |
| push a value that depends on the flag | `out.push(if b { x } else { y });` after updating `b` | W1 |
| see which direction of `A <==> B` fails | `assert(A ==> B); assert(B ==> A);` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
