# M006 · McCarthy 91: termination needs the postcondition: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `ensures`, `if` expressions, lemma calls, induction
by a recursive lemma call (M001, M005), a lemma call at a computed argument (M005 R2), and a
`decreases` clause on a parameter. **New here:** a `decreases` clause whose measure is an integer
expression (a distance to a stopping point), a function's own `ensures` used to prove that its
nested recursive call terminates, and a `decreases` clause on a lemma whose induction goes up.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M006` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| cannot prove termination; try supplying a decreases clause | a recursive call is not shown to make the measure smaller; with no clause the measure is the parameters, and here the argument goes up | a `decreases` clause with a measure that drops at every call (R1, R3) |
| decreases expression must be bounded below by 0 | an `int` measure may be negative where a recursive call happens | a measure that is `>= 0` whenever the call is made: the distance to the stopping point, not one less |
| decreases clause might not decrease | the measure you wrote is not shown to drop at some call, typically the outer call of a nested `F(F(x))`, whose argument is a value the verifier knows nothing about | an `ensures` on the function that bounds that value (R2) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a recursive lemma call that supplies the missing fact (R3, R4) |

All three termination messages are kind `termination` in the experiment tables.

---

## Part 1 · `M`

Statement: `M`'s body is frozen. Write `ensures` and `decreases` clauses on the editable lines so
that Dafny proves every recursive call terminates. No `requires` (banned).

### A measure that is a distance

**R1 · `decreases e` with an expression `e`** changes the **goal list**: at every recursive call,
`e` at the call's arguments must be smaller than `e` here, and `e` here must be `>= 0` (an `int`
measure must be bounded below). Without a clause Dafny uses the parameter `n`, which goes **up** at
`R1_Up(n + 1)`. The distance to the stopping point, `50 - n`, drops by 1 and is `>= 1` whenever the
call happens (`n < 50` there). The probe uses `48 - n`, which is negative at `n = 49`, where the
call still happens. Placeholders: `R1_Up(n)` is `n` from 50 on, otherwise `R1_Up(n + 1)`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases 50 - n` | ✗ termination `R1_Up(n + 1)` |
| probe `function R1_Bad(n: int): int decreases 48 - n { if n >= 50 then n else R1_Bad(n + 1) }` | ✗ termination `R1_Bad(n + 1)` |

### Termination of a nested call needs the function's own ensures

**R2 · `ensures P(F(n))` on a recursive function** (`P` a property of the value `F(n)`) changes the **context** of its own body: at every
recursive call inside the body the verifier knows the callee's `ensures`. That matters for a
**nested** call `F(F(x))`: the outer call's argument is the **value** of the inner call, and the
decreases check needs a bound on that value. Here the measure is `n` (the default), and the outer
call `R2_Z(R2_Z(n - 1))` needs `R2_Z(n - 1) < n`. Only `R2_Z`'s own `ensures` can say so, because
the termination check runs while `R2_Z` is being defined: a lemma proved afterwards is not
available inside the body unless the body calls it. Such a bound is an **intrinsic** fact (part of
the definition), as opposed to an **extrinsic** one (a separate lemma, R3). Removing the
`ensures` also breaks R4, whose lemma call at the value `R2_Z(n - 1)` needs the same bound.
Placeholders: `R2_Z(n: nat)` is `0` for `n == 0`, otherwise `R2_Z(R2_Z(n - 1))`.

| Experiment | Verifier |
|---|---|
| off R2 `ensures R2_Z(n) <= n` | ✗ termination `R2_Z(R2_Z(n - 1))` · ✗ termination `R4_ZIsZero(R2_Z(n - 1));` |
| probe `assert R2_Z(n - 1) <= n - 1;` | ✓ known |

The probe sits in the body, just before the outer call: the `ensures` at the inner call is known
there, which is what the outer call's decreases check uses.

### Worked combination

**W1 · R1 + R2:** `W1_G(n)` is `n` from 10 on, otherwise `W1_G(W1_G(n + 1))` (its value is
`max(n, 10)`). Measure: the distance `10 - n`, which is `>= 1` whenever a call happens. The inner
call is fine with R1 alone. The outer call needs `10 - W1_G(n + 1) < 10 - n`, so `W1_G(n + 1) > n`:
a lower bound on the value, given as an `ensures`. The bound need not be the exact value:
`W1_G(n) >= n` is enough.

| Experiment | Verifier |
|---|---|
| off W1 `ensures W1_G(n) >= n` | ✗ termination `W1_G(W1_G(n + 1))` · ✗ termination `W2_GAtLeast10(W1_G(n + 1));` |
| off W1 `decreases 10 - n` | ✗ termination `W1_G(W1_G(n + 1))` |

For `M`, work out `M(n + 11)` in both cases (`n + 11 > 100`, and `n + 11 <= 100`): it is always
`> n`, and a lower bound on `M(n)` that says so at `n + 11` is the `ensures` you need.

## Part 2 · `Closed`

Statement: `M(n) == if n > 100 then n - 10 else 91` for every integer `n`, with Dafny's automatic
induction off (`{:induction false}`).

### Induction that goes up

**R3 · `decreases e` on a lemma** changes the **goal list** the same way as on a function: every
recursive lemma call must make `e` smaller, keeping `e >= 0`. A lemma whose induction goes **up**
(from `n` to `n + 1`, towards 50) needs the measure `50 - n`, just like `R1_Up`. The clause goes
between the frozen signature and the `{` of the body. `{:induction false}` turns off Dafny's
automatic induction, so the induction hypothesis is the call you write. The last probe shows why
`Closed` carries it: with automatic induction **on**, a `decreases 50 - n` and an empty body are
enough. Placeholders: `R3_UpIs(n)` says `R1_Up(n) == if n >= 50 then n else 50`.

| Experiment | Verifier |
|---|---|
| off R3 `decreases 50 - n` | ✗ termination `R3_UpIs(n + 1);` |
| probe `assert R1_Up(n) == R1_Up(n + 1);` | ✓ known |
| off R3 `R3_UpIs(n + 1);` | ✗ postcondition `ensures R1_Up(n) == if n >= 50 then n else 50` |
| probe `lemma R3_Auto(n: int) ensures R1_Up(n) == (if n >= 50 then n else 50) decreases 50 - n { }` | ✓ known |

The first probe shows that the verifier unfolds `R1_Up(n)` one level by itself; it knows nothing
about `R1_Up(n + 1)` until the recursive call.

### The lemma at a computed value

**R4 · a recursive lemma call at a computed argument, `L(F(x));`** changes the **context**: `L`'s
`ensures` at the value `F(x)` become known. Its termination check asks that the measure at `F(x)` be
smaller, and that uses what is known about the **value** `F(x)`: here `R2_Z`'s `ensures` gives
`R2_Z(n - 1) < n`. Unfolded once, `R2_Z(n)` is `R2_Z(v)` with `v = R2_Z(n - 1)`, so the lemma at `v`
is exactly the goal. Placeholders: `R4_ZIsZero(n: nat)` says `R2_Z(n) == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert R2_Z(n) == R2_Z(R2_Z(n - 1));` | ✓ known |
| off R4 `R4_ZIsZero(R2_Z(n - 1));` | ✗ postcondition `ensures R2_Z(n) == 0` |

### Worked combination

**W2 · R3 + R4:** `W1_G(n) >= 10` for every `n`, proved outside `W1_G` by induction up towards 10.
The lemma's measure is `10 - n`, as for the function (R3). Unfolded once (`n < 10`), `W1_G(n)` is
`W1_G(v)` with `v = W1_G(n + 1)`: call the lemma at the computed value `v` (R4). That call terminates
because `10 - v < 10 - n`, i.e. `v > n`, which is `W1_G`'s `ensures` at `n + 1`.

| Experiment | Verifier |
|---|---|
| off W2 `decreases 10 - n` | ✗ termination `W2_GAtLeast10(W1_G(n + 1));` |
| off W2 `W2_GAtLeast10(W1_G(n + 1));` | ✗ postcondition `ensures W1_G(n) >= 10` |

`Closed` needs one call more than W2: `M(n)` is `M(v)` with `v = M(n + 11)`, and the lemma at `v`
only helps once `v` itself is known, which is the induction hypothesis at `n + 11`. The two calls
work in either order.

## Traps

- **`decreases` alone is not enough for `M`.** With the measure but no `ensures`, Dafny says
  "decreases clause might not decrease" at the outer call `M(M(n + 11))`: it knows nothing about the
  value `M(n + 11)`. `M`'s body is frozen, so the bound can come only from `M`'s own `ensures`.
- **The measure must be `>= 0` wherever a call happens.** Calls happen for every `n <= 100`, so the
  measure must be `>= 0` at `n = 100`. `99 - n` is negative there and gives "decreases expression
  must be bounded below by 0"; `100 - n` and `101 - n` both work.
- **`{:induction false}` on `Closed`.** With automatic induction on, Dafny would prove `Closed` from a
  `decreases` line and an empty body (R3's last probe), and the exercise would teach nothing.
- **A lemma needs its own `decreases`.** `Closed` recurses at `n + 11`, upward, so its default measure
  (`n`) fails exactly as `M`'s does. Write the clause between `// END SPEC` and the `{`.
- **No `requires`.** It is banned: `requires false` on both `M` and `Closed` makes the whole file
  verify vacuously.
- **The exact closed form as `M`'s `ensures` also works,** and then `Closed` has an empty body. A
  lower bound is enough for termination; the closed form is then an extrinsic lemma.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| recursion whose argument goes up towards a bound `b` | `decreases b - n`, `>= 0` wherever a call happens | R1 |
| a nested call `F(F(x))` to terminate | `ensures` on `F` bounding `F(x)`, so the outer measure drops | R2, W1 |
| an induction that goes up | `decreases b - n` on the lemma, between `// END SPEC` and `{` | R3 |
| the induction hypothesis | a recursive call `L(n + k);` | R3 |
| the lemma at a function's value | `L(F(x));` (it terminates if the measure at `F(x)` is smaller) | R4, W2 |
| turn off automatic induction | `lemma {:induction false} L(…)` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
