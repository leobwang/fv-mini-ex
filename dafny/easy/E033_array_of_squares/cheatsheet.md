# E033 · Array of squares: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with `ensures`, arrays (`b.Length`, `b[k]`), `forall` in a
contract. **New here:** allocating an array with `new`, filling it in the same statement with an
initializer `new int[n](i => e)` (`e` an expression in the index `i`), and `fresh(b)`: `b` was
allocated during the current method, so it is not any object that existed before; R2 shows what
`fresh(b)` in an `ensures` tells a caller.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E033` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | allocate with the right length, and with an initializer that gives every entry (R1) |
| out-parameter 'a', which is subject to definite-assignment rules, might be uninitialized at this return point | the method never assigns `a` | assign `a` (here: allocate it) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it (for `b != a` after a call: `ensures fresh(b)` on the callee, R2) |
| assignment might update an array element not in the enclosing context's modifies clause | the method writes an array it neither allocated nor lists in `modifies` | return it with `ensures fresh(…)` from the method that allocates it (R2), or add `modifies` |

---

## Part 1 · `Squares`

Statement: allocate and return a fresh array `a` (one allocated by `Squares` itself) of length
`n` with `a[i] == i * i` for every index `i`, so it holds 0, 1, 4, 9, …, (n-1)².

### Allocating and filling an array

**R1 · `b := new int[n](i => e)`** changes the **context**. It allocates an array of length `n` and
fills it with the lambda, a function from the index `i` to the entry. Afterwards the verifier knows
`fresh(b)` (`b` was allocated during the current method, so it is not any object that existed
before), `b.Length == n`, and `b[i] == e` for every `0 <= i < n`, so a `forall` about the
entries holds with no loop. The plain `new int[n]` gives `fresh(b)` and the length but nothing
about the entries, not even that they are 0. A display `new int[] [1, 3, 5]` allocates an array
holding exactly those values. Placeholders: `n: nat`, the entry `e = 2 * i + 1`.

| Experiment | Verifier |
|---|---|
| probe `assert b.Length == n && fresh(b);` | ✓ known |
| probe `assert n > 0 ==> b[0] == 0;` | ✗ unknown |
| off R1 `b := new int[n](i => 2 * i + 1);` | ✗ postcondition `ensures forall k :: 0 <= k < n ==> b[k] == 2 * k + 1` |
| probe `assert n > 3 ==> b[3] == 7;` | ✓ known |
| probe `var c := new int[] [1, 3, 5]; assert c.Length == 3 && c[2] == 5;` | ✓ known |

The first two probes run after the plain `b := new int[n];`: the length and freshness are known,
the entries are not. Off R1, that plain allocation is all the verifier has, so only the `ensures`
about the entries fails. After R1, every entry is known by its formula: `b[3] == 2 * 3 + 1`.

### What `fresh` tells a caller

**R2 · `ensures fresh(b)`** on a method that returns an array changes the **caller's context**.
After `var b := Make(…);` the caller knows `b` did not exist when the caller started. So `b` is
different from every array the caller already had (no aliasing: writing `b` cannot change them),
and the caller may write `b`'s elements without a `modifies` clause. Without it the caller knows
only the method's other `ensures`; the method body is invisible to it. Placeholders: `a: array<int>`
(the caller's own array), `R2_make` (returns a fresh array), `R2_plain` (the same body, without
`ensures fresh(b)`).

| Experiment | Verifier |
|---|---|
| off R2 `ensures fresh(b)` | ✗ assertion `assert b != a;` |
| probe `b[0] := 7;` | ✓ known |
| probe `var c := R2_plain(1); c[0] := 7;` | ✗ unknown |

The second probe fails with "assignment might update an array element not in the enclosing
context's modifies clause": `R2_plain` allocates a new array too, but does not say so, and the
caller sees only the `ensures`.

In the exercise, `fresh(a)` is the first half of the first `ensures`; the allocation of R1 proves
it.

## Traps

- **`new int[n]` alone says nothing about the entries.** The verifier does not even know they are
  0; only an initializer (or writing every entry in a loop) gives their values.
- **A caller sees only the `ensures`.** Allocating with `new` inside a method is not enough for its
  callers: without `ensures fresh(b)` they cannot tell `b` from their own arrays (R2).
- **The checker cannot force the initializer.** Allocating with `new int[n]` and filling it in a
  `for` loop with an "every entry written so far is right" invariant also verifies. The exercise
  is the one-statement form; H3 shows it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a new array of length n, filled by a formula of the index | `b := new int[n](i => e);` | R1 |
| a new array, entries unknown to the verifier | `b := new int[n];` | R1 |
| a new array with given values | `var c := new int[] [1, 3, 5];` | R1 |
| tell callers the returned array is new | `ensures fresh(b)` | R2 |
| write an array returned by a call | the callee `ensures fresh(…)` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
