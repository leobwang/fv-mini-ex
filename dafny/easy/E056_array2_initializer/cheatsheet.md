# E056 · Multiplication table: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with `ensures`, one-dimensional arrays (`a.Length`, `a[i]`),
allocating one with an initializer `new int[n](i => e)` (E033), `fresh`, and a partial lambda
`x requires P => e` (E035). **New here:** two-dimensional arrays: the type `array2<T>`, allocation
`new T[r, c]((i, j) => e)` with a two-argument initializer, the sizes `Length0` and `Length1`, and
indexing `t[i, j]`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E056` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the allocation's sizes in the right order, and an initializer that gives every entry |
| out-parameter 't', which is subject to definite-assignment rules, might be uninitialized at this return point | the method never assigns `t` | assign `t` (here: allocate it) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index 0 out of range / index 1 out of range | in `t[i, j]`, the first index (0) is not known to be below `t.Length0`, or the second (1) below `t.Length1` | check the order: rows first, columns second |
| index out of range (inside a lambda) | the lambda's body indexes a sequence, and inside the lambda only its `requires` is known | add the bounds as the lambda's `requires` (W1) |
| all array indices must be in the domain of the initialization function | the initializer's `requires` does not hold for every index `0 <= i < r`, `0 <= j < c` of the table | make the sizes and the `requires` agree |
| element selection requires a sequence, array, multiset, or map (got `array2<int>`) | a resolution error: `t[i][j]` (or `t[i]`) on an `array2`, which takes both indices in one bracket | write `t[i, j]` |

---

## Part 1 · `Table`

Statement: allocate a fresh table `t` with `m` rows and `n` columns whose entry in row `i`, column
`j` is the product `i * j`.

### Allocating and filling a table

**R1 · `t := new int[r, c]((i, j) => e)`** changes the **context**. It allocates a
two-dimensional array, of type `array2<int>`, with `r` rows and `c` columns. Afterwards the
verifier knows `fresh(t)`, `t.Length0 == r` (rows: the **first** index), `t.Length1 == c` (columns:
the **second** index), and `t[i, j] == e` for every `0 <= i < r` and `0 <= j < c`. Without the
initializer, `new int[r, c]` gives the sizes and `fresh(t)` but nothing about the entries. The
lambda takes the row and the column, in that order. Placeholders: `r c: nat`, the entry
`e = i + j`.

| Experiment | Verifier |
|---|---|
| probe `assert t.Length0 == r && t.Length1 == c;` | ✓ known |
| probe `assert fresh(t);` | ✓ known |
| probe `assert r > 0 && c > 0 ==> t[0, 0] == 0;` | ✗ unknown |
| off R1 `t := new int[r, c]((i, j) => i + j);` | ✗ postcondition `ensures forall i, j :: 0 <= i < r && 0 <= j < c ==> t[i, j] == i + j` |
| probe `assert r > 2 && c > 3 ==> t[2, 3] == 5;` | ✓ known |
| probe `assert r > 0 && c > 0 ==> t[c - 1, 0] == c - 1;` | ✗ unknown |

The first three probes run after the plain `t := new int[r, c];`: the sizes and freshness are
known, the entries are not (not even 0). Off R1, that plain allocation is all the verifier has, so
only the `ensures` about the entries fails. The last probe uses the column count `c` as a row
index: "index 0 out of range", because `c - 1 < t.Length0` is not known, and the assertion
fails as well.

### Worked combinations

**W1 · R1 + a partial lambda:** the outer product of two sequences, `t[i, j] == a[i] * b[j]`. The
initializer is a function value, checked on its own: inside it the verifier knows only the
lambda's `requires`, not that `i` and `j` will be in range. A body that indexes `a` and `b` needs
the bounds as a `requires`, and that `requires` must then hold for every index of the table.

| Experiment | Verifier |
|---|---|
| off W1 `requires 0 <= i < \|a\| && 0 <= j < \|b\|` | ✗ index `=> a[i] * b[j]);` |
| probe `var u := new int[\|a\| + 1, \|b\|]((i, j) requires 0 <= i < \|a\| && 0 <= j < \|b\| => a[i] * b[j]);` | ✗ unknown |

Off W1, both `a[i]` and `b[j]` give "index out of range". The probe allocates one row too many:
the `requires` fails for row `|a|`, and Dafny says "all array indices must be in the domain of the
initialization function".

The exercise needs only R1: its entry `i * j` is defined for every `i` and `j`, so its lambda needs
no `requires`.

## Traps

- **Rows first.** In `new int[r, c]`, `t.Length0 == r` and `t.Length1 == c`, and `t[i, j]` has
  `i < r`, `j < c`. Writing `new int[n, m]( … )` fails the postcondition on `t.Length0 == m`
  (unless `m == n`).
- **`new int[r, c]` alone says nothing about the entries.** The verifier does not even know they
  are 0; only an initializer (or writing every entry) gives their values.
- **`t[i][j]` is not Dafny.** An `array2` takes both indices in one bracket, `t[i, j]`; `t[i][j]` is a
  resolution error ("element selection requires a sequence, array, multiset, or map (got
  `array2<int>`)"), so it cannot be a probe.
- **The checker cannot force the initializer.** Allocating with `new int[m, n]` and filling it in
  two nested `for` loops, with "every entry written so far is right" invariants on both loops,
  also verifies. The exercise is the one-statement form; H3 shows it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the type of a two-dimensional table | `array2<int>` | R1 |
| allocate `r` rows, `c` columns, and fill them | `t := new int[r, c]((i, j) => e);` | R1 |
| allocate without values | `t := new int[r, c];` (entries unknown to the verifier) | R1 |
| number of rows / columns | `t.Length0` / `t.Length1` | R1 |
| the entry in row `i`, column `j` | `t[i, j]` (not `t[i][j]`) | R1 |
| an initializer whose body needs the bounds | `(i, j) requires 0 <= i < \|a\| && 0 <= j < \|b\| => a[i] * b[j]` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
