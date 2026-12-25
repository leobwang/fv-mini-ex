# E010 · Array sum: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, arrays
(`a.Length`, `a[i]`), and recursive functions with `decreases`. **New here:** the `reads` clause of a
function, and a loop invariant that ties a running result to a recursive function over an array.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a reads error is quoted instead |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E010` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| insufficient reads clause to read array element | a function reads an array element, but its `reads` clause does not list that array | add `reads a` to the function's clauses |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that supplies the missing fact |
| function precondition could not be proved (+ related location: the function's `requires`) | a call `F(a, i)` where `i` is not known to satisfy `F`'s `requires` | a bound invariant such as `0 <= i <= a.Length` |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | fix the body or strengthen the invariant |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `SumUpTo`

Statement: `SumUpTo(a, n)` is `a[0] + … + a[n - 1]`, defined by peeling off the last element. Its
signature and body are frozen; the one line between the two spec regions is yours.

### The reads clause

**R1 · `reads a`** (on a function) changes the **goal list**. A function may depend only on the heap
objects its `reads` clause lists. An array is a heap object and its elements live in the heap, so a
function whose body mentions `a[k]` needs `reads a`; without any `reads` clause a function reads
nothing. In return, the verifier knows the function's value can change only when a listed object is
written: writing another array `b` leaves `Head(a)` unchanged, provided the verifier knows `a != b`.
In the entry, `modifies b` lets the method write `b`'s elements, and `old(e)` is the value of `e`
when the method was entered. By default (without `--reads-clauses-on-methods`) a method takes no
`reads` clause: it may read anything, and declares only what it writes (`modifies`). The clauses `requires`, `reads` and `decreases` may come in any order. Placeholders:
`Head(a) = a[0]` (with `reads a`), a second array `b`, `modifies b`.

| Experiment | Verifier |
|---|---|
| probe `function NoReads(a: array<int>): int requires a.Length > 0 { a[0] }` | ✗ "insufficient reads clause to read array element" |
| off R1 `requires a != b` | ✗ postcondition `ensures Head(a) == old(Head(a))` |

The probe is the exercise's stub in one line: the error points at the array access `a[0]`. The step
shows what the clause buys: `Head` reads only `a`, so after `b[0] := 7` its value is unchanged, but
only once `a != b` is known (`b` might be `a` itself).

## Part 2 · `ArraySum`

Statement: return `s == SumUpTo(a, a.Length)`, the sum of all elements of `a`, computed by a loop.

### The loop and its invariants

**R2 · a `while` loop with `invariant c == F(a, i)`** changes the **goal list**. The invariant says
"`c` is `F` of the part already scanned". The verifier proves it at `i = 0`, proves that one pass of
the body keeps it, and uses it after the loop. Here a pass is easy: the verifier unfolds
`Evens(a, i + 1)` one level by itself (the second probe). The bound invariant `0 <= i <= a.Length` is needed too: it is `Evens`'s `requires`
at `i`, and with the negated guard `!(i < a.Length)` it gives `i == a.Length` after the loop.
Placeholders: `Evens(a, n)` = how many of `a[0] … a[n - 1]` are even, the counter `c`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant 0 <= i <= a.Length` | ✗ postcondition `ensures c == Evens(a, a.Length)` · ✗ precondition `invariant c == Evens(a, i)` |
| off R2 `invariant c == Evens(a, i)` | ✗ postcondition `ensures c == Evens(a, a.Length)` |
| probe `assert 0 <= i < a.Length;` | ✓ known |
| probe `assert Evens(a, i + 1) == Evens(a, i) + (if a[i] % 2 == 0 then 1 else 0);` | ✓ known |
| probe `assert i == a.Length;` | ✓ known |

Without the bound, the call `Evens(a, i)` in the other invariant breaks `Evens`'s `requires`
("function precondition could not be proved"), and the end of the loop no longer gives
`i == a.Length`. Without the total invariant, the verifier forgets what the loop did to `c`.

The exercise uses R2 with `SumUpTo` for `Evens` and the running total `s` for `c`.

## Traps

- **`SumUpTo` is ghost** (for the specification only). `s := SumUpTo(a, a.Length);` is rejected
  before verification: "a call to a ghost function is allowed only in specification contexts". The
  `ensures` and the invariants may use it.
- **The `reads` error shows up at the array access, not at the signature.** "insufficient reads
  clause to read array element" points at `a[n - 1]`; the fix is a clause on the function.
- **A function without its `reads` clause can also break the method that uses it.** With
  `ArraySum` solved but no `reads a`, the verifier also reports "this invariant could not be proved
  to be maintained by the loop" on the invariant about `s`. Fix the `reads` error first.
- **By default a method takes no `reads` clause.** Writing `reads a` on a method gives "reads
  clauses on methods are forbidden without the command-line flag `--reads-clauses-on-methods`".
  Functions and predicates declare what they read; a method declares what it writes, with
  `modifies`.
- **The bound invariant is not optional.** `0 <= i <= a.Length` is what makes `SumUpTo(a, i)` a
  legal call inside the other invariant, and what gives `i == a.Length` after the loop.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a function that reads an array | `function F(a: array<int>, …): int reads a` | R1 |
| writing `b` keeps `F(a)` | `reads a` on `F`, and `a != b` known (`requires a != b`, or `b` fresh) | R1 |
| a loop with `i` from 0 to `a.Length - 1` | `var i := 0; while i < a.Length invariant 0 <= i <= a.Length { … i := i + 1; }` | R2 |
| a running result equal to a function of the scanned part | `invariant c == F(a, i)` | R2 |
| the function's `requires` at `i` inside an invariant | a bound invariant `0 <= i <= a.Length` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
