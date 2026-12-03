# H003 · Ackermann is monotone in both arguments: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, `if` statements, lemma calls;
induction by a recursive lemma call under `{:induction false}` and a lemma call at a computed
argument (M005, which also defines `Ack`); a `decreases` clause on a lemma whose induction goes up
towards a constant (M006 R3, `decreases 50 - n`). **New here:** a lemma's default measure (its
parameters, compared lexicographically) as the termination argument of a two-argument induction;
a climbing measure between two parameters, `decreases b - a`, for a monotonicity proof (R2 recaps
M006's clause on it); a called lemma's `requires` as a goal that an earlier lemma call
discharges; and a chain of lemmas, each proved from the ones before it.

The function in the exercise: `Ack(m, n)` (Ackermann's function on natural numbers `m`, `n`) is
`n + 1` when `m == 0`, `Ack(m - 1, 1)` when `n == 0`, and `Ack(m - 1, Ack(m, n - 1))` otherwise. It
has no `ensures`, so everything about its values comes from unfolding its body and from lemmas.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H003` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a lemma call (often a recursive one) that supplies the missing fact (R1, R3) |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | at a lemma call, the callee's `requires` at these arguments is not known | an earlier lemma call whose `ensures` is that `requires` (R3) |
| cannot prove termination; try supplying a decreases clause | a recursive call does not make the measure smaller; with no clause the measure is the parameters in order, and here one of them goes up | `decreases b - a` for an induction that climbs (R2), or recurse on a smaller argument |
| assertion might not hold | the asserted fact is not known at that point | the step that would supply it |

The termination message is kind `termination` in the experiment tables.

---

## Part 1 · `AckAbove`

Statement: `n < Ack(m, n)` for all natural numbers `m`, `n`, with Dafny's automatic induction off
(`{:induction false}`).

### Induction on two arguments, with a call at a computed value

**R1 · a recursive lemma call at a computed argument, under the default measure** changes the
**context**: the lemma's `ensures` at that value become known. A lemma with no `decreases` clause is
measured by its parameters in order, compared **lexicographically**: a call terminates if the first
parameter drops (the second may be anything, even bigger), or the first stays and the second drops.
So the call at `(m - 1, Jump(m - 1, n))` is accepted however big `Jump(m - 1, n)` is. Unfolded once,
`Jump(m, n)` is `Jump(m - 1, v)` with `v = Jump(m - 1, n)`: the call at `n` gives `n < v`, the call at
`v` gives `v < Jump(m, n)`. The `R1_Bad` probe swaps the parameters, so the default measure becomes
`(n, m)`, and the call at a bigger first argument is rejected. The `R1_Auto` probe shows why the
exercise's lemmas are `{:induction false}`: with automatic induction on, Dafny silently supplies
both calls, and the lemma verifies with an empty body. Placeholders: `Jump(m, n)` is `n + 1` for
`m == 0`, otherwise `Jump(m - 1, Jump(m - 1, n))` (its value is `n + 2^m`).

| Experiment | Verifier |
|---|---|
| probe `assert Jump(m, n) == Jump(m - 1, Jump(m - 1, n));` | ✓ known |
| probe `assert n < Jump(m - 1, n);` | ✗ unknown |
| off R1 `R1_JumpAbove(m - 1, n);` | ✗ postcondition `ensures n < Jump(m, n)` |
| off R1 `R1_JumpAbove(m - 1, Jump(m - 1, n));` | ✗ postcondition `ensures n < Jump(m, n)` |
| probe `assert n < Jump(m - 1, n) < Jump(m, n);` | ✓ known |
| probe `lemma {:induction false} R1_Bad(n: nat, m: nat) ensures n < Jump(m, n) { if m > 0 { R1_Bad(n, m - 1); R1_Bad(Jump(m - 1, n), m - 1); } }` | ✗ termination `R1_Bad(Jump(m - 1, n), m - 1)` |
| probe `lemma R1_Auto(m: nat, n: nat) ensures n < Jump(m, n) { }` | ✓ known |

The first probe shows that the verifier unfolds `Jump(m, n)` by itself; the second, that it knows
nothing about the inner value until the lemma is called there.

`AckAbove` has three recursive calls instead of two, one per case of `Ack`'s body: at `(m - 1, 1)`
when `n == 0`, and at `(m, n - 1)` and at the computed value `(m - 1, Ack(m, n - 1))` otherwise. The
default measure `(m, n)` drops at all three: `m` drops at the first and third, `n` at the second.

## Part 2 · `AckMono`

Statement: `Ack(m1, n1) <= Ack(m2, n2)` whenever `m1 <= m2` and `n1 <= n2`. The milestones `Step`,
`MonoN`, `Diag` and `MonoM` build it; the SKELETON gives their order.

### Monotonicity by an induction that climbs

**R2 · `decreases b - a` on a lemma whose induction goes up** changes the **goal list**: the
recursive call at `a + 1` must make `b - a` smaller (it does, by 1), and `b - a` must be `>= 0` (it
is, from `requires a <= b`). The default measure `(a, b)` fails, because `a` goes up. The clause goes
between the lemma's signature and the `{`. This is M006's R3 with the constant bound (`50 - n`)
replaced by the other parameter `b`. One link of the chain, `Pow2(a) <= Pow2(a + 1)`, the
verifier sees by unfolding `Pow2(a + 1)`; the rest of the chain, from `a + 1` to `b`, is the
recursive call. Placeholders: `Pow2(n)` is `2^n`; `R2_PowMono(a, b)` says `Pow2(a) <= Pow2(b)` for
`a <= b`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases b - a` | ✗ termination `R2_PowMono(a + 1, b);` |
| probe `assert Pow2(a) <= Pow2(a + 1);` | ✓ known |
| off R2 `R2_PowMono(a + 1, b);` | ✗ postcondition `ensures Pow2(a) <= Pow2(b)` |

In the exercise the link is not free: `Ack(m, a) < Ack(m, a + 1)` is the milestone `Step`, called
before the recursive call. Going down from `b` instead (the lemma at `(a, b - 1)`, then the link at
`b - 1`) lowers the last parameter, and the default measure is enough.

### A called lemma's `requires` is a goal

**R3 · a call to a lemma with a `requires`** changes the **goal list**: the `requires`, at the
call's arguments, is a goal at the call, and only after it do the callee's `ensures` become known.
When that `requires` is itself the conclusion of another lemma, call that lemma first. Here
`R2_PowMono(n, Jump(m, n))` needs `n <= Jump(m, n)`, which `R1_JumpAbove(m, n)` gives.
Placeholders: `R3_PowJump(m, n)` says `Pow2(n) <= Pow2(Jump(m, n))`.

| Experiment | Verifier |
|---|---|
| probe `assert n <= Jump(m, n);` | ✗ unknown |
| off R3 `R1_JumpAbove(m, n);` | ✗ precondition `R2_PowMono(n, Jump(m, n));` |
| off R3 `R2_PowMono(n, Jump(m, n));` | ✗ postcondition `ensures Pow2(n) <= Pow2(Jump(m, n))` |

### Worked combinations

**W1 · R1 + R3:** `Jump` is monotone in its second argument, by induction on `m`. Unfolded once,
`Jump(m, a)` is `Jump(m - 1, Jump(m - 1, a))`, and the same for `b`. The induction hypothesis at the
same `a`, `b` gives `Jump(m - 1, a) <= Jump(m - 1, b)` (R1). The induction hypothesis at the two
computed values `Jump(m - 1, a)` and `Jump(m - 1, b)` finishes, and its `requires` is exactly what
the first call gave (R3).

| Experiment | Verifier |
|---|---|
| off W1 `W1_JumpMonoN(m - 1, a, b);` | ✗ precondition `W1_JumpMonoN(m - 1, Jump(m - 1, a), Jump(m - 1, b));` |
| off W1 `W1_JumpMonoN(m - 1, Jump(m - 1, a), Jump(m - 1, b));` | ✗ postcondition `ensures Jump(m, a) <= Jump(m, b)` |

**W2 · R2 + R3 + W1:** `Jump` is monotone in its first argument, by induction up from `a` to `b`
with the measure `b - a` (R2). One link, `Jump(a, n) <= Jump(a + 1, n)`: `Jump(a + 1, n)` is
`Jump(a, Jump(a, n))`, so the link is W1 at the pair `(n, Jump(a, n))`, whose `requires`
`n <= Jump(a, n)` is R1's conclusion (R3). The recursive call at `a + 1` does the rest.

| Experiment | Verifier |
|---|---|
| off W2 `decreases b - a` | ✗ termination `W2_JumpMonoM(a + 1, b, n);` |
| probe `assert Jump(a, n) <= Jump(a + 1, n);` | ✗ unknown |
| off W2 `R1_JumpAbove(a, n);` | ✗ precondition `W1_JumpMonoN(a, n, Jump(a, n));` |
| off W2 `W1_JumpMonoN(a, n, Jump(a, n));` | ✗ postcondition `ensures Jump(a, n) <= Jump(b, n)` |
| probe `assert Jump(a + 1, n) >= Jump(a, n);` | ✓ known |
| off W2 `W2_JumpMonoM(a + 1, b, n);` | ✗ postcondition `ensures Jump(a, n) <= Jump(b, n)` |

The two probes are the two sides of the link: unknown before the calls, known after them.

For `Ack` the link in the first argument is harder: `Ack(a + 1, n)` does not unfold to `Ack(a, ·)`
of something you control unless `n == 0`. `Diag` (`Ack(m, n + 1) <= Ack(m + 1, n)`) is that link,
proved by induction on `n`; its inductive step has W2's link shape: an "above" lemma supplies the
`requires` of the "monotone in `n`" lemma at a computed pair (R3). In `Diag` that `requires`,
`n + 1 <= Ack(m + 1, n - 1)`, needs two facts: `AckAbove(m, n)` and the induction hypothesis
`Diag(m, n - 1)`. Then `Step` and `Diag` together give `Ack(a, n) <= Ack(a + 1, n)`.

## Traps

- **`{:induction false}` on every lemma, helpers included.** With automatic induction on, Dafny
  silently adds every induction hypothesis it needs (R1's `R1_Auto` probe): `AckAbove` and `MonoN`
  then verify with an empty body and no calls at all. The spec lemmas carry the attribute, but the
  checker cannot stop a helper `lemma H(m: nat, n: nat) ensures n < Ack(m, n) { }` without it, which
  `AckAbove` then just calls. That passes `./check` and skips half the exercise: keep the
  attribute on every milestone and every lemma you add. (`AckMono` still needs real work even then:
  `Diag` needs its induction hypothesis and `MonoM` needs `Step`, `Diag` and a `decreases`.)
- **Climbing needs a measure.** `MonoN` and `MonoM` going up from `a` (the call at `a + 1`) fail
  with "cannot prove termination; try supplying a decreases clause" until you write
  `decreases b - a` between the signature and the `{` (R2). Going down from `b` needs no clause.
- **`AckAbove` needs no `decreases`.** Its default measure `(m, n)` is lexicographic, so the call at
  `(m - 1, Ack(m, n - 1))` is accepted although its second argument is huge. Swapping the meaning of
  the parameters (R1's `R1_Bad`) would break that.
- **A missing fact before a call shows up at the call, not at the end.** Without the induction
  hypothesis or `AckAbove(m, n)` in `Diag`, the error is "a precondition for this call could not be
  proved" at the `MonoN` call (R3), not a postcondition error.
- **The verifier unfolds `Ack(m + 1, n)` by itself, but not its inner value.** It rewrites
  `Ack(m + 1, n)` to `Ack(m, Ack(m + 1, n - 1))` in `Diag`'s `n > 0` case, and `Ack(m + 1, 0)` to
  `Ack(m, 1)` in the base case; the inner value `Ack(m + 1, n - 1)` stays unknown until a lemma
  talks about it.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the lemma call that supplies the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on two arguments, the second one free when the first drops | no clause: the default measure is the parameters in order, lexicographic | R1 |
| the lemma at a function's value | `L(m - 1, F(m, n - 1));` | R1 |
| turn off automatic induction | `lemma {:induction false} L(…)` | R1 |
| an induction that climbs from `a` to `b` | `decreases b - a` between the signature and `{`, call `L(a + 1, b)` | R2 |
| a callee's `requires` at the call | call the lemma whose `ensures` it is first | R3 |
| monotone in `n` from one step | the step at `a`, then the lemma at `(a + 1, b)` | R2, W2 |
| monotone via a nested unfolding | the hypothesis at `(a, b)`, then at the inner values | W1 |
| two arguments at once | go through a middle term: `F(m1, n1) <= F(m1, n2) <= F(m2, n2)` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
