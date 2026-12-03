# M104 · Modules: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there. Toggle
its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas and lemma calls, methods, `requires`/`ensures`.
**New here:** modules, export sets (`export provides`, `reveals`), and the two forms of import
(`import opened A`, `import X = A`) with qualified names.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point), the **goal list**
(what must be proved at all) or, for imports, the **names** in scope. Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M104` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | in a client: call the exported lemma that supplies the fact (R1); in the library: fix the function's body |
| assertion might not hold | the asserted fact is not known there; in a client, often because the function's body is not exported | call an exported lemma first, or (if you own the library) `reveals` the function (R2) |
| unresolved identifier: Max | the name is not in scope as written (resolution error, before any verification) | with `import X = A` write `X.Max` (R4); or use `import opened A` (R3) |
| out-parameter 'd', which is subject to definite-assignment rules, might be uninitialized at this return point | the method returns without assigning its result | assign the out-parameter on every path |

---

## Part 1 · `Abs` and its lemmas (inside `MathLib`)

Statement: write the body of `Abs` (the absolute value). The three lemmas `AbsNonNeg`, `AbsNeg` and
`AbsTriangle` have `{}` bodies; once `Abs` is right they verify with no help. MathLib's frozen
export line hands clients `Abs` and the lemmas, but not `Abs`'s body.

### What the export set hides

**R1 · `export provides F, L`** changes the **context** of every module that imports the library:
there `F` and `L` exist, with their signatures and their `ensures`, but `F`'s body is hidden. The
verifier cannot unfold `F` in a client, so every fact about it must come from a call to an
exported lemma. Inside the library itself nothing is hidden: the verifier unfolds `F`, and lemmas
about it are often proved by `{}`. Placeholders: the guide's library `Lib` with
`Max(x, y) = if x < y then y else x`, its lemma `MaxUpper(x, y)` (`x <= Max(x, y) && y <= Max(x, y)`),
and a client that writes `import opened Lib`.

| Experiment | Verifier |
|---|---|
| probe `assert Max(2, 1) == 2;` | ✓ known |
| probe `assert Max(1, 2) == 2;` | ✗ unknown |
| off R1 `MaxUpper(x, y);` | ✗ postcondition `ensures x <= m` |

The two probes are the point of R1: the first sits inside `Lib` (body visible), the second in the
client (body hidden). The same fact, about the same function, is known on one side of the module
boundary and not on the other.

**R2 · `reveals G`** in the export set changes the **context** of importers: `G`'s body is exported
too, so a client can unfold `G` as if it were its own. A name can be listed under `provides` and
then `reveals` in the same export set. Placeholders: `Min(x, y) = if x < y then x else y`, revealed;
`Max`, only provided.

| Experiment | Verifier |
|---|---|
| off R2 `reveals Min` | ✗ assertion `assert Min(3, 5) == 3;` |
| probe `assert Max(3, 5) == 5;` | ✗ unknown |

In the exercise the export line is frozen with `provides` only: the clients must work from the
lemmas, which is the point of the problem.

## Part 2 · `Dist` (in `Client1`)

Statement: return `d` with `d >= 0` and `d == Abs(a - b)`, in a module that writes
`import opened MathLib`.

### Unqualified names

**R3 · `import opened A`** changes the **names** in scope: `A`'s exported names can be written
unqualified (`Max`, `MaxIsOne`). The qualified form `A.Max` still works and is the same function.
It changes nothing about what is hidden: the export set (R1) still decides that. Placeholders:
`MaxIsOne(x, y)` (`Max(x, y) == x || Max(x, y) == y`), at `y = x`.

| Experiment | Verifier |
|---|---|
| probe `assert Lib.Max(x, x) == Max(x, x);` | ✓ known |
| off R3 `MaxIsOne(x, x);` | ✗ postcondition `ensures Max(x, x) == x` |

### Worked combination

**W1 · R1 + R3:** a method with two postconditions about `m := Max(x, y)`, each needing a different
exported lemma. Each call adds one fact about `Max(x, y)` to the context; the assignment then makes
`m` that value. Remove a call and only the postcondition it served fails.

| Experiment | Verifier |
|---|---|
| off W1 `MaxUpper(x, y);` | ✗ postcondition `ensures y <= m` |
| off W1 `MaxIsOne(x, y);` | ✗ postcondition `ensures m == x \|\| m == y` |

`Dist` is the same shape with one lemma: one call at the right argument, then the assignment.

## Part 3 · `DistTriangle` (in `Client2`)

Statement: `M.Abs(a - c) <= M.Abs(a - b) + M.Abs(b - c)`, in a module that writes
`import M = MathLib`.

### Qualified names through an alias

**R4 · `import X = A`** changes the **names** in scope: `A`'s names are reachable only through the
alias, as `X.Max` and `X.MaxUpper`. Plain `Max` is an unresolved identifier (a resolution error,
reported before any verification). The export set still applies: `X.Max`'s body stays hidden.
Placeholders: the alias `L` for `Lib`.

| Experiment | Verifier |
|---|---|
| probe `assert L.Max(1, 2) == 2;` | ✗ unknown |
| off R4 `L.MaxUpper(x, y);` | ✗ postcondition `ensures y <= L.Max(x, y)` |

### Worked combination

**W2 · R4 + choosing the lemma's arguments:** a fact about a nested `Max`. The verifier never picks
the arguments of an exported lemma by itself: call it at exactly the terms the goal mentions, even
compound ones (`L.Max(x, y)` as an argument). Argument arithmetic is no obstacle: the verifier
knows that `x - y + y` is `x`, so `L.Max(x - y + y, z)` and `L.Max(x, z)` are equal to it even with
`Max`'s body hidden.

| Experiment | Verifier |
|---|---|
| probe `assert L.Max(x - y + y, z) == L.Max(x, z);` | ✓ known |
| off W2 `L.MaxUpper(x, y);` | ✗ postcondition `ensures x <= L.Max(L.Max(x, y), z)` |
| off W2 `L.MaxUpper(L.Max(x, y), z);` | ✗ postcondition `ensures x <= L.Max(L.Max(x, y), z)` |

`DistTriangle` needs one call: the triangle lemma at the two differences on the right-hand side.

## Traps

- **"Could not be proved" in a client usually means a missing lemma call.** With `export provides`
  the client knows nothing about `Abs` except what the exported lemmas say, and only at the
  arguments you call them with. Even `Abs(-3) == 3` is unknown there.
- **Don't try to change the export line.** It is frozen. Adding `reveals Abs` would make the
  clients trivial and is exactly what the problem rules out.
- **`import opened` vs `import M =`.** With the alias, every name needs the prefix, including the
  lemmas: `M.AbsTriangle(…)`, not `AbsTriangle(…)`. A missing prefix is a resolution error
  ("unresolved identifier"), not a verification error.
- **The arguments must be the goal's terms.** The triangle lemma at `(a - b, b - c)` talks about
  `Abs((a - b) + (b - c))`; the verifier sees that this argument equals `a - c` by itself, so no
  extra `assert` is needed (W2's probe), but a call at other arguments gives an unrelated fact.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a library that hides a function's body | `module A { export provides F, L  function F(…) … }` | R1 |
| export a body after all | `export provides F, L reveals G` | R2 |
| inside the library: a lemma about its own function | `lemma L(…) ensures … {}` (the body is visible there) | R1 |
| in a client: a fact about a hidden function | call the exported lemma: `L(x);` | R1 |
| use a module's names unqualified | `import opened A`, then `F(x)`, `L(x)` | R3 |
| use a module through a short name | `import X = A`, then `X.F(x)`, `X.L(x)` | R4 |
| two facts for two postconditions | two lemma calls, then assign | W1 |
| a fact about a compound term | call the lemma at that term: `X.L(X.F(x, y), z);` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
