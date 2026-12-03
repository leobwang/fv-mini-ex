# M007 · Right-associating sums: a termination measure: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and `match`, functions, lemmas, `ensures`, lemma calls,
induction by a recursive lemma call, `{:induction false}`, a `decreases` clause on one parameter
(M006), a lexicographic `decreases A, B` on parameters (M005, recapped in R1), how far Dafny
unfolds a recursive function (E076), and a lemma call before a function's result (E077).
**New here:** a measure computed by functions of a datatype argument, as the components of a
lexicographic measure; a lemma's `ensures` as the carrier of a fact that the termination check
misses; and a lemma whose `decreases` repeats a function's.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M007` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| cannot prove termination; try supplying a decreases clause | with no clause, Dafny measures by the parameters (a datatype structurally), and a call's argument is not smaller that way: here it is rebuilt, not a part of the parameter | a `decreases` clause with a measure that drops at every call (R1, R2, R4) |
| decreases clause might not decrease | the measure you wrote is not shown to drop at that call: a component in the wrong order, a measure that stays the same, or a fact the check is missing | reorder the components (R1), add one (W1), or supply the missing unfolding through a lemma's `ensures` (R3) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that case does not imply that `ensures` | the induction hypothesis: a recursive lemma call (R4, W2) |

Both termination messages are kind `termination` in the experiment tables.

---

## Part 1 · `RA`

Statement: `RA`'s body is frozen. Write its `decreases` clause on the editable line, any measure
functions you need, and the `ensures` of `Rot`, which the body calls just before the rotation, so
that Dafny proves every recursive call of `RA` terminates.

### A measure with two components (recap from M005)

**R1 · `decreases A, B`** (a lexicographic measure) changes the **goal list**: at every recursive
call, either `A` drops, or `A` stays the same and `B` drops; when `A` drops, `B` may even go up.
Without a clause Dafny uses the parameters in their order, here `m, h`, and `R1_Clock(59, h - 1)`
raises `m`. The probe: the first component alone fails at the call that keeps it the same. What is
new in the exercise is that `A` and `B` are function calls (R2), not parameters. Placeholders:
`R1_Clock(m, h)` counts the minutes left on a clock showing `h` hours and `m` minutes.

| Experiment | Verifier |
|---|---|
| off R1 `decreases h, m` | ✗ termination `R1_Clock(59, h - 1)` |
| probe `function R1_Bad(m: nat, h: nat): nat decreases h { if m > 0 then 1 + R1_Bad(m - 1, h) else if h > 0 then 1 + R1_Bad(59, h - 1) else 0 }` | ✗ termination `R1_Bad(m - 1, h)` |

### A measure computed by a function

**R2 · `decreases F(x)`** changes the **goal list**: at every call, `F` at the call's argument must
be smaller than `F` here. `F` is any function you write (here `Hd`, the head or 0). Without a clause
a datatype parameter is measured structurally: a call's argument must be a part of `xs`.
`R2_Down` rebuilds its argument, `Cons(k - 1, t)`, which is not a part of `xs`, but whose head is
smaller. The probe shows the comparison the check makes is known. Placeholders: `Lst` (lists of
naturals), `Hd`, `R2_Down(xs)` counts down the head of `xs`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases Hd(xs)` | ✗ termination `R2_Down(Cons(k - 1, t))` |
| probe `assert Hd(Cons(k - 1, t)) < Hd(xs);` | ✓ known |

### The fact the termination check misses

**R3 · a lemma call before the result, `L(x); e`,** changes the **context** of the termination
check of the calls in `e`: `L`'s `ensures` at `x` is known there. The check unfolds the measure
function only **one level**, and a node nested one level deeper is not unfolded. `R3_Merge(xs)`
adds the first two elements and goes on, so the check must compare `Len(Cons(x, Cons(y, t)))` with
`Len(Cons(x + y, t))`, and it misses `Len` at the inner `Cons(y, t)`. The lemma `R3_LenCons` states
that unfolding as its `ensures`; the call supplies it at `(y, t)`. Both lines are steps: a call to a
lemma with no `ensures` says nothing, and the `ensures` helps only where the lemma is called
(removing it breaks every function and lemma below that calls it). The probe shows that the
verifier proves the fact when **asked**: it is the check that does not unfold that far by itself.
In a frozen body there is no room for an `assert`, so the fact travels in a lemma's `ensures`.
Placeholders: `Len`, `R3_LenCons(y, t)`, `R3_Merge(xs)` (its value is the sum of `xs`).

| Experiment | Verifier |
|---|---|
| off R3 `ensures Len(Cons(y, t)) == 1 + Len(t)` | ✗ termination `R3_Merge(Cons(x + y, t))` · ✗ termination `R4_MergeIsSum(Cons(x + y, t));` · ✗ termination `W1_Total(Cons(k - 1, Cons(m + 1, t)))` · ✗ termination `W2_TotalIsSum(Cons(k - 1, Cons(m + 1, t)));` |
| probe `assert Len(Cons(y, t)) == 1 + Len(t);` | ✓ known |
| off R3 `R3_LenCons(y, t);` | ✗ termination `R3_Merge(Cons(x + y, t))` |

In the exercise the node the check misses is one that the rotation builds, and `RA`'s body has
no room for an `assert`: the fact goes in `Rot`'s `ensures`.

### Worked combination

**W1 · R1 + R2 + R3:** `W1_Total(xs)` moves the head one unit at a time into the next element, and
drops a head that reached 0; its value is `Sum(xs)`. Measure: `Len` first, `Hd` second. Dropping
the head (`W1_Total(t)`) lowers `Len`, while `Hd` may go up. Moving a unit keeps `Len` and lowers
`Hd`. That move rebuilds **two** nodes, and the check needs `Len` unfolded at the inner `Cons` on
both sides: `R3_LenCons` at `(m, t)` for `xs` and at `(m + 1, t)` for the new argument. Each call
alone fails.

| Experiment | Verifier |
|---|---|
| off W1 `decreases Len(xs), Hd(xs)` | ✗ termination `W1_Total(Cons(k - 1, Cons(m + 1, t)))` |
| off W1 `R3_LenCons(m, t);` | ✗ termination `W1_Total(Cons(k - 1, Cons(m + 1, t)))` |
| off W1 `R3_LenCons(m + 1, t);` | ✗ termination `W1_Total(Cons(k - 1, Cons(m + 1, t)))` |

For `RA`, ask which call keeps `Size(e)` the same, and what gets smaller there; then which call can
make that second quantity bigger, to get the order right.

## Part 2 · `RAok`

Statement: `Eval(RA(e)) == Eval(e)` and `IsRA(RA(e))` for every `e`, with Dafny's automatic
induction off (`{:induction false}`).

### A lemma that follows the function

**R4 · the function's `decreases` clause on a lemma whose recursion follows the function**
changes the **goal list** as on the function: every recursive lemma call must make the measure smaller. The induction
hypothesis `R4_MergeIsSum(Cons(x + y, t))` is a call at an argument that is not a part of `xs`, so
the lemma needs the function's measure (between `// END SPEC` and the `{` in the exercise) and the
same helper call before that call, for the same reason as in R3. The probe shows that one
unfolding of `R3_Merge` is known by itself. Placeholders: `R4_MergeIsSum(xs)` says
`R3_Merge(xs) == Sum(xs)`.

| Experiment | Verifier |
|---|---|
| off R4 `decreases Len(xs)` | ✗ termination `R4_MergeIsSum(Cons(x + y, t));` |
| probe `assert R3_Merge(xs) == R3_Merge(Cons(x + y, t));` | ✓ known |
| off R4 `R3_LenCons(y, t);` | ✗ termination `R4_MergeIsSum(Cons(x + y, t));` |
| off R4 `R4_MergeIsSum(Cons(x + y, t));` | ✗ postcondition `ensures R3_Merge(xs) == Sum(xs)` |

### Worked combination

**W2 · R4 on `W1_Total`:** `W1_Total(xs) == Sum(xs)`. The lemma follows the function: its measure,
one induction hypothesis per recursive call, and the helper calls before the call whose argument
is rebuilt.

| Experiment | Verifier |
|---|---|
| off W2 `decreases Len(xs), Hd(xs)` | ✗ termination `W2_TotalIsSum(Cons(k - 1, Cons(m + 1, t)));` |
| off W2 `W2_TotalIsSum(t);` | ✗ postcondition `ensures W1_Total(xs) == Sum(xs)` |
| off W2 `R3_LenCons(m, t);` | ✗ termination `W2_TotalIsSum(Cons(k - 1, Cons(m + 1, t)));` |
| off W2 `R3_LenCons(m + 1, t);` | ✗ termination `W2_TotalIsSum(Cons(k - 1, Cons(m + 1, t)));` |
| off W2 `W2_TotalIsSum(Cons(k - 1, Cons(m + 1, t)));` | ✗ postcondition `ensures W1_Total(xs) == Sum(xs)` |

`RAok` has the same shape: `RA`'s three cases, a call at `r`, and `Rot(a, b, c)` before the call at
the rotated expression.

## Traps

- **`Size(e)` alone is no measure.** A rotation keeps the number of nodes, so the rotation call
  gives "decreases clause might not decrease".
- **The order of the components matters.** The second component can go **up** at `RA(r)`: it
  may be larger at `r` than at `e`. Swapped, or alone, it fails at `RA(r)`. `Size` first.
- **The right measure still fails until `Rot` says something.** The check does not unfold `Size`
  at `Add(b, c)`. Asked directly the verifier proves that unfolding, but `RA`'s body is frozen,
  so the fact must come from the `ensures` of the lemma it calls (R3).
- **In `RAok`, call `Rot(a, b, c)` before the recursive call, not after.** After it, the call's
  termination check does not know the fact yet: "decreases clause might not decrease".
- **`RAEquations` needs nothing from you.** It verifies by unfolding `RA` once `RA` terminates.
  It is frozen so that `RA` keeps its frozen body: an editable line that closes `RA` early (with
  some other body) and leaves the frozen body to a new function fails `RAEquations`.
- **`{:induction false}` on `RAok`.** With automatic induction on, the call `RAok(r)` becomes
  unnecessary (Dafny inserts that induction hypothesis), and the exercise would teach less.
- **No `requires`.** It is banned: `requires false` on `RA` and on `RAok` makes the whole file
  verify vacuously.
- **Accepted alternative: an `ensures` on `RA` itself.** `ensures Eval(RA(e)) == Eval(e) && IsRA(RA(e))`
  on the editable line, with `Rot` also stating the unfolding `Eval(Add(b, c)) == Eval(b) + Eval(c)`,
  verifies and leaves `RAok`'s body empty. It still needs the measure and `Rot`, but skips the
  lemma half of the lesson.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| A drops, or A stays and B drops | `decreases A, B` (order matters) | R1 |
| a measure on a rebuilt datatype argument | `decreases F(x)`, with `F` a function you write | R2 |
| a fact for a call's termination check, in a body you cannot edit | `lemma L(…) ensures fact { }`, and the call `L(…);` before the recursive call | R3 |
| the check misses a nested unfolding | `ensures` stating it: `Len(Cons(y, t)) == 1 + Len(t)` | R3, W1 |
| a lemma whose recursion follows a function's | the function's `decreases` on the lemma, between `// END SPEC` and `{` | R4, W2 |
| the induction hypothesis | a recursive call per recursive case of the function | R4, W2 |
| turn off automatic induction | `lemma {:induction false} L(…)` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
