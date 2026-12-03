# M056 · Fast exponentiation: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there. Toggle
its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, methods, lemmas, `requires`/`ensures`, `while` loops with
invariants, the type `nat` (integers `>= 0`), `%` and `/` on integers. **New here:** an accumulator
invariant on a count-down loop, a helper lemma proved by induction (and `{:induction false}`), and a
parity case split with a lemma call inside a branch.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M056` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant (R1) or a lemma call (R2, R3) that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | a lemma call in the body, at the values before they change (R3) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values (`r := 1`, `x := b`, `n := e`) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| result of operation might violate subset type constraint for 'nat' (local inferred as `nat`), or value does not satisfy the subset constraints of 'nat' (local declared `: nat`) | a value given to a `nat` (such as `n - 1`) may be negative | make `n > 0` known first (a guard or a branch) |
| a call to a ghost function is allowed only in specification contexts | the code (an assignment such as `r := Pow(b, e);`) calls a `ghost function`, which exists only for the verifier | compute the value with ordinary operations; use the ghost function only in `ensures`, invariants, asserts and lemmas |

---

## Part 1 · `FastPow`

Statement: return `Pow(b, e)`, the product of `e` copies of `b` (`Pow(b, 0) = 1`), computed by
repeated squaring: for even `n`, `x` raised to `n` equals `x * x` raised to `n / 2`. `Pow` is a
`ghost function`: the verifier may use it (in the `ensures`, the invariant, the lemma), but the
method's code may not call it, so `r` is built with `*` alone.

### The loop

**R1 · an accumulator invariant on a count-down loop** changes the **goal list**. The loop keeps
"what is done ⊕ what remains == the answer", where ⊕ is the operation that combines them (`+` in the
guide, `*` in the exercise). At the start nothing is done; after the loop the guard is false, so
nothing remains and the accumulator is the answer. One pass moves one piece from "remains" to
"done". The verifier unfolds the recursive function one level by itself (`Mul(a, m)` to
`a + Mul(a, m - 1)`), so a one-step pass needs no help. Placeholders: `a: int`, `k: nat`, the
accumulator `s`, the remaining count `m`, `Mul(a, k)` = `a * k` by repeated addition.

| Experiment | Verifier |
|---|---|
| off R1 `invariant s + Mul(a, m) == Mul(a, k)` | ✗ postcondition `ensures s == Mul(a, k)` |
| probe `assert Mul(a, m) == a + Mul(a, m - 1);` | ✓ known |
| probe `assert m == 0;` | ✓ known |

The second probe sits after the loop: the negated guard `!(m > 0)` and `m: nat` give `m == 0`.

### The helper lemma

**R2 · a helper lemma proved by induction** changes the **context** of every caller: its `ensures`
holds for all arguments, a fact no single unfolding gives. The body proves the case `j` from the
case `j - 1` by calling the lemma itself (the induction hypothesis); the base case `j = 0` is
automatic. Dafny often finds such an induction by itself; `{:induction false}` turns that off, so
the call becomes necessary. Placeholders: `a: int`, `j k: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert Mul(a, j - 1 + k) == Mul(a, j - 1) + Mul(a, k);` | ✗ unknown |
| off R2 `R2_MulAdd(a, j - 1, k);` | ✗ postcondition `ensures Mul(a, j + k) == Mul(a, j) + Mul(a, k)` |

The probe sits before the recursive call: the induction hypothesis is not known until the call
adds it.

### The parity split

**R3 · `if n % 2 == 0 { … } else { … }` with a lemma call in a branch** changes the **context** of
each branch: in the even branch `n == n / 2 + n / 2` is known, in the odd branch
`n == n / 2 + n / 2 + 1`. So a lemma about `n / 2` (R2), called inside a branch, says something
about `n` itself. A call adds its `ensures` at the values its arguments have **at the call**: call
it before the assignments that change them. Placeholders: `a: int`, `n: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert n == n / 2 + n / 2;` | ✓ known |
| probe `assert Mul(a, n) == Mul(a, n / 2) + Mul(a, n / 2);` | ✗ unknown |
| off R3 `R2_MulAdd(a, n / 2, n / 2);` | ✗ postcondition `ensures s == Mul(a, n)` |
| probe `assert n == n / 2 + n / 2 + 1;` | ✓ known |
| off R3 `R2_MulAdd(a, n / 2, n / 2 + 1);` | ✗ postcondition `ensures s == Mul(a, n)` |

### Worked combinations

**W1 · R1 + R3 + R2:** `Mul(a, k)` by a count-down loop that, for even `m`, moves half of what
remains into `s` at once. Invariant: done + remaining == answer (R1). Even `m`: call the lemma at
`m / 2` (computed from the current `m`) before `m := m / 2` (R3, R2). Odd `m`: move one `a` into `s`; the guard gives
`m > 0`, so `m - 1` is a `nat`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant s + Mul(a, m) == Mul(a, k)` | ✗ postcondition `ensures s == Mul(a, k)` |
| off W1 `R2_MulAdd(a, m / 2, m / 2);` | ✗ invariant maintained `invariant s + Mul(a, m) == Mul(a, k)` |
| probe `assert Mul(a, m) == Mul(a, m / 2) + Mul(a, m / 2);` | ✗ unknown |

The probe sits after `m := m / 2`: the lemma's fact was about the old `m`, and says nothing about
the new one. The exercise keeps W1's loop shape, but its even step changes the base instead of the
accumulator, and its lemma (R2) is about `Pow`. W1's code may call `Mul` (`s := s + Mul(a, m / 2);`)
because `Mul` is an ordinary function; `Pow` is ghost, so the exercise's code never calls it.

## Traps

- **`n` has type `nat`, so `n - 1` is allowed only where `n > 0` is known.** In the loop the guard
  `n > 0` gives it. Without it Dafny reports an error on the subtraction. For a local whose type is
  inferred as `nat` (`var x, n := b, e;`) the message is "result of operation might violate subset
  type constraint for 'nat'"; for one declared `var n: nat := …;` it is "value does not satisfy the
  subset constraints of 'nat'".
- **Call the helper lemma before `x := x * x; n := n / 2;`.** Called after, it speaks about the new
  `x` and `n`, and the invariant is "not maintained". The same happens when it is called at `n`
  instead of `n / 2`.
- **The helper lemma may verify with an empty body.** Dafny finds simple inductions by itself
  (your `Pow(x * x, k) == Pow(x, 2 * k)` lemma verifies with `{ }`). With `{:induction false}` you
  must write the recursive call (R2). Either way, the lemma must be **called** in the loop: Dafny
  never applies a lemma on its own.
- **The odd step needs no `assert`.** Dafny unfolds `Pow(x, n)` to `x * Pow(x, n - 1)` and regroups
  `r * (x * P)` as `(r * x) * P` by itself here, so the odd branch is just the two assignments.
- **The spec does not check the running time.** A linear loop (`r := r * b; n := n - 1;` every
  pass) also verifies. The squaring loop is the exercise.
- **`Pow` is ghost, so the code cannot call it.** `r := Pow(b, e);` (or a step like
  `r := r * Pow(x, n / 2);`) gives "a call to a ghost function is allowed only in specification
  contexts". `Pow` belongs in the invariant and the helper lemma; the loop builds `r` with `*`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "done ⊕ remaining == answer" | `invariant acc ⊕ F(rest) == F(start)` (`s + Mul(a, m) == Mul(a, k)` in R1) | R1 |
| a count-down loop | `while n > 0 invariant … { … }`; after it, `n == 0` | R1 |
| a fact for all arguments | `lemma L(x: int, k: nat) ensures …` outside the spec, then call `L(x, k);` | R2 |
| prove a lemma by induction on `k` | `if k > 0 { L(x, k - 1); }` in its body | R2 |
| turn off automatic induction | `lemma {:induction false} L(…)` | R2 |
| split on parity | `if n % 2 == 0 { … } else { … }`; each branch knows `n == n / 2 + n / 2` (+ 1) | R3 |
| use a lemma about `n / 2` for `n` | call `L(x, n / 2);` inside the even branch, before changing `x`, `n` | R3 |
| `n - 1` on a `nat` | only where `n > 0` is known | |
| a spec-only function | `ghost function F(…)`: use it in `ensures`, invariants, lemmas; never in code | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
