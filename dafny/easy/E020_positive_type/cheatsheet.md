# E020 · Positive integers: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, functions, `requires`/`ensures`, `if`, `int` (unbounded, so
`+` and `-` never wrap). **New here:** subset types (`type T = x: int | P(x)`), the `witness`
clause, the built-in subset type `nat`, and the goal "this value is in its type".

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Some probes are a broken
alternative on purpose (a type with no witness, a value outside its type); they are listed as
`✗ unknown`, and the entry's text says which error they give. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E020` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| cannot find witness that shows type is inhabited (only tried 0) | the subset type's constraint is false at 0, and no other value was named | add `witness w` with a value `w` that satisfies the constraint |
| the given witness expression might not satisfy constraint | the `witness` value is not in the type | pick a value that is |
| value does not satisfy the subset constraints of 'T' | a value stored into type `T` (result, variable, argument) is not known to satisfy `T`'s constraint | compute a value that does, or make the context supply the fact (a parameter's type, an `if` guard, a `requires`) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the result does not satisfy that `ensures` | return the value the `ensures` names |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Pos`

Statement: `Pos` is the type of the positive integers, `x: int | x > 0`. Make it a legal type.

### Subset types and their witness

**R1 · `type T = x: int | P(x) witness w`** declares a subset type: the ints that satisfy `P`. It
changes the **context**: for every value `p` of type `T`, the verifier knows `P(p)` wherever `p`
appears, and since `p` is an `int`, `n == p` hands that fact to any `int` `n`. The declaration has
a goal of its own: `T` must have a value. Dafny tries `0` by default, so a type that excludes `0`
gives "cannot find witness … only tried 0" (the `NoWitness` probe). `witness w` names another
candidate, and then `w` must satisfy `P` ("the given witness expression might not satisfy
constraint", the `BadWitness` probe). Any value of the type works as the witness, negative ones
included for `Odd`: Dafny's `%` is Euclidean, so for a positive divisor the result is in
`0 .. divisor-1` and `-7 % 2 == 1` (not `-1` as in C, Java or Rust). The clause may go on its own
line after the declaration. Placeholders: the guide's `type Odd = x: int | x % 2 == 1` with
`witness 1`, `p: Odd`, `n: int`.

| Experiment | Verifier |
|---|---|
| probe `type NoWitness = x: int \| x % 2 == 1` | ✗ unknown |
| probe `type BadWitness = x: int \| x % 2 == 1 witness 2` | ✗ unknown |
| probe `type OtherWitness = x: int \| x % 2 == 1 witness -7` | ✓ known |
| off R1 `requires n == p` | ✗ postcondition `ensures n % 2 == 1` |
| probe `assert p % 2 == 1;` | ✓ known |

The probe `assert p % 2 == 1;` passes with no `requires` at all: the constraint comes with the type
of `p`. The step only carries it over to the plain `int` `n`.

## Part 2 · `Add`

Statement: return `a + b` as a `Pos`, for `a b: Pos`.

### Storing a value into a subset type

**R2 · a value stored into a subset type** (assigned to a variable of the type, returned as a
result, passed as an argument) changes the **goal list**: the verifier must prove that the value
satisfies the type's constraint, reported as "value does not satisfy the subset constraints of
'T'". It proves it from what it knows, here the constraint of the parameter `p` (R1). The sum of
two values of a type need not be in the type: odd + odd is even, so `Sum2` fails, while `3 * p` is
odd and `Triple` verifies. A function's result is checked the same way as a method's. Placeholders:
`p: Odd`, the result `q: Odd`.

| Experiment | Verifier |
|---|---|
| probe `function Sum2(p: Odd, q: Odd): Odd { p + q }` | ✗ unknown |
| probe `function Triple(p: Odd): Odd { 3 * p }` | ✓ known |
| probe `q := p + 1;` | ✗ unknown |
| off R2 `q := p + 2;` | ✗ postcondition `ensures q == p + 2` |

`Sum2` and `q := p + 1;` each give "value does not satisfy the subset constraints of 'Odd'".

## Part 3 · `Pred`

Statement: return `p - 1` as a `nat`, for `p: Pos`.

### `nat`

**R3 · `nat`** is a built-in subset type, `x: int | 0 <= x`. Subtraction on `int` never wraps, so
`n - 3` with `n: nat` is an `int` that may be negative, and storing it into a `nat` is the R2 goal
`n - 3 >= 0`. The context must supply it: here the `if` guard, in the exercise the constraint of
`p`'s type (R1). Placeholders: `n: nat`, the result `r: nat`.

| Experiment | Verifier |
|---|---|
| probe `r := n - 3;` | ✗ unknown |
| probe `assert n - 3 >= 0;` | ✓ known |
| off R3 `r := n - 3;` | ✗ postcondition `ensures n >= 3 ==> r + 3 == n` |

Before the `if`, `r := n - 3;` gives "value does not satisfy the subset constraints of 'nat'";
inside it, the guard `n >= 3` makes `n - 3 >= 0` known.

### Worked combinations

**W1 · R1 + R2:** the complement `9 - d` of a digit is a digit, with
`type Digit = x: int | 0 <= x < 10`. `Digit` contains `0`, so it needs no `witness`. The goal
`0 <= 9 - d < 10` comes from the result type (R2) and is proved from the constraint of the
parameter `d` (R1), with no `requires`.

| Experiment | Verifier |
|---|---|
| probe `c := 10 - d;` | ✗ unknown |
| probe `assert 0 <= 9 - d < 10;` | ✓ known |
| off W1 `c := 9 - d;` | ✗ postcondition `ensures c + d == 9` |

`c := 10 - d;` fails with "value does not satisfy the subset constraints of 'Digit'" (at `d = 0` it
is 10). The exercise's `Add` and `Pred` have W1's shape: a result type whose constraint follows from
the parameters' constraints.

## Traps

- **Dafny tries only `0` as a witness.** A subset type whose constraint excludes `0` needs a
  `witness` clause, or the declaration itself is an error.
- **The constraint goal can hide the postcondition.** With the stub body `0` in `Add`, Dafny reports
  only "value does not satisfy the subset constraints of 'Pos'", not the false `ensures`; fix one and
  the next can appear.
- **`nat` subtraction is `int` subtraction.** `n - 3` with `n: nat` may be negative; storing it in a
  `nat` needs a reason in the context that it is not.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the ints that satisfy `P` | `type T = x: int \| P(x)` | R1 |
| a subset type that excludes 0 | `type T = x: int \| P(x)` then `witness w` with `P(w)` | R1 |
| use a value's constraint | nothing: `p: T` gives `P(p)` in the context | R1 |
| return or assign into a subset type | an expression whose constraint follows from what is known | R2 |
| the non-negative ints | `nat` (`x: int \| 0 <= x`) | R3 |
| a subtraction stored into `nat` | make `a - b >= 0` known first (a type, an `if` guard, a `requires`) | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
