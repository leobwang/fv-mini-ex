# E041 · Set image and map comprehension: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** functions with `ensures` (a body that is one expression); the type `set<int>`, set
literals `{1, 2}`, membership `x in A`, and the filtering comprehension `set x | x in A && P(x)`
(E013); `exists y :: …` in a formula. **New here:** the set image `set x | x in A :: f(x)` (a
comprehension with a part after `::`), and maps: the type `map<K, V>`, the map comprehension
`map k | k in A :: v(k)`, the key set `m.Keys`, key membership `j in m` and lookup `m[j]`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E041` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, pointing into a function body (+ related location: the `ensures`) | the set or map the body builds is not the one that `ensures` describes | fix the range (which elements or keys) or the part after `::` (which element or value) |
| the result of a set comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'x' | the range does not bound `x` (a resolution error: nothing is verified) | add a bounding conjunct such as `x in s` |
| the result of a map comprehension must be finite … | the same for the keys of a map comprehension | bound `k`: `map k \| k in s :: …` |
| doublecolon expected | a map comprehension without its `:: value` part (a parse error; Dafny points at the next token, here the closing `}`, not at `map`) | add `:: v(k)` |
| element might not be in domain | a lookup `m[j]` where `j in m` is not known | a range, `requires` or `if` that gives `j in m` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Doubles`

Statement: `Doubles(s)` holds exactly the numbers `2 * y` for `y` in `s`.

### The set image

**R1 · `set x | x in A :: f(x)`** changes the **context**: afterwards the verifier knows, for every
`z`, that `z` is in the set exactly when `z == f(y)` for some `y` in `A`, which is written
`exists y :: y in A && z == f(y)`. The range (before `::`) bounds and filters `x`, as in E013; the
part after `::` is the element put into the set for each `x`. Without `:: f(x)` the set is the
filtered `x` themselves. The verifier finds the witness `y` by itself, both from `y` to `f(y)` and
back, and works out a small concrete image. Placeholders: `A: set<int>`, `f(x) = x + 1`,
`ensures forall z :: z in R1_Succ(A) <==> exists y :: y in A && z == y + 1`.

| Experiment | Verifier |
|---|---|
| probe `assert forall y :: y in A ==> y + 1 in (set x \| x in A :: x + 1);` | ✓ known |
| probe `assert 4 in (set x \| x in A :: x + 1) ==> 3 in A;` | ✓ known |
| probe `assert A == {1, 2} ==> (set x \| x in A :: x + 1) == {2, 3};` | ✓ known |
| off R1 `:: x + 1` | ✗ postcondition `ensures forall z :: z in R1_Succ(A) <==> exists y :: y in A && z == y + 1` |

## Part 2 · `SquareTable`

Statement: `SquareTable(s)` is the map whose keys are exactly the elements of `s`, each mapped to
its square.

### The map comprehension

**R2 · `map k | k in A :: v(k)`** changes the **context**: afterwards the verifier knows that the
key set `.Keys` is exactly the `k` the range allows (here `A`), that `j in m` means "`j` is a key of
`m`", and that looking up a key `j` gives `v(j)`. The range must bound `k`, as for sets; the part
after `::` is required (without it the file does not parse). A lookup `m[j]` needs `j in m` known
at that point, or Dafny reports "element might not be in domain". Placeholders: `A: set<int>`,
`d: int`, `v(k) = k + d`, `ensures R2_Shift(A, d).Keys == A` and
`ensures forall k :: k in A ==> R2_Shift(A, d)[k] == k + d`.

| Experiment | Verifier |
|---|---|
| probe `assert (map k \| k in A :: k + d).Keys == A;` | ✓ known |
| probe `assert forall j :: j in (map k \| k in A :: k + d) <==> j in A;` | ✓ known |
| probe `assert forall j :: j in A ==> (map k \| k in A :: k + d)[j] == j + d;` | ✓ known |
| probe `assert A == {1, 2} ==> (map k \| k in A :: k + d)[2] == 2 + d;` | ✓ known |
| off R2 `+ d` | ✗ postcondition `ensures forall k :: k in A ==> R2_Shift(A, d)[k] == k + d` |

With `+ d` commented out the keys are still right (the `.Keys` ensures still verifies); only the
values are wrong.

### Worked combinations

**W1 · R1 + R2:** the set of all values stored in a map `m`, as the image of its key set under
lookup: `set k | k in m.Keys :: m[k]`. The range `k in m.Keys` makes `k in m` known, so the lookup
`m[k]` after `::` is allowed.

| Experiment | Verifier |
|---|---|
| probe `assert forall k :: k in m ==> m[k] in (set k \| k in m.Keys :: m[k]);` | ✓ known |
| off W1 `:: m[k]` | ✗ postcondition `ensures forall v :: v in W1_Stored(m) <==> exists k :: k in m && m[k] == v` |

## Traps

- **Bound the variable.** `set y :: 2 * y` and `map k :: k * k` are infinite, so Dafny rejects them
  before verifying anything ("the result of a set comprehension must be finite", "… of a map
  comprehension …"). Put `y in s` / `k in s` in the range.
- **A set comprehension without `::` is a filter, not an image.** `set y | y in s` is `s` itself, so
  the body verifies only if the `ensures` asks for `s`. A map comprehension without `::` does not
  parse ("doublecolon expected", reported at the token after it, e.g. the closing `}`).
- **The range of a map comprehension is its key set.** An extra filter such as `&& k != 0` drops
  keys, and `.Keys == s` fails.
- **Look up only keys you know are there.** `m[j]` needs `j in m` (for a comprehension: `j` in its
  range); otherwise "element might not be in domain".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the set of `f(x)` for `x` in `A` | `set x \| x in A :: f(x)` | R1 |
| "`z` is in the image of `A` under `f`" | `exists y :: y in A && z == f(y)` | R1 |
| the elements of `A` with property `P` (no `::`) | `set x \| x in A && P(x)` | E013 |
| a map from each `k` in `A` to `v(k)` | `map k \| k in A :: v(k)` | R2 |
| the keys of a map | `m.Keys`; `j in m` for one key | R2 |
| the value stored under key `j` | `m[j]`, with `j in m` known | R2 |
| all values stored in `m` | `set k \| k in m.Keys :: m[k]` | W1 |
| a comprehension Dafny accepts | a range that bounds the variable: `x in A` | R1, R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
