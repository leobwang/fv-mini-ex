# E070 · Refine an abstract max: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with an `if … then … else` body (E003), lemmas with `ensures`,
methods with `requires`/`ensures`. **New here:** `abstract module` with a bodiless function,
`module B refines A`, the abstract import `import S : A` and its instantiation `import S = B`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E070` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: an `ensures` in the **abstract** module) | the refining body does not meet the contract it inherited; the related location is the `ensures` in `A`, not a line of `B` | fix the body in `B`; the `ensures` in `A` is the goal |
| a postcondition could not be proved on this return path (on a lemma in `A`, or in a module with `import S : A`) | the lemma needs a fact about the bodiless function that its contract does not give | strengthen the contract, or prove less; the body of a refinement is never visible there |
| This ensures clause is part of a bodyless function. Add the {:axiom} attribute … (Related location: refining module) | a **warning**, which the checker treats as an error: a concrete (non-abstract) module that refines `A` left the function without a body, so its contract would be an unproved axiom | give the function a body in `B` |
| there is a difference in name of parameter 0 ('x' versus 'a') of function Max compared to corresponding function in the module it refines | a resolution error: `B` must repeat the signature with the same parameter names | copy the signature from `A` |
| a refining function is not allowed to add preconditions | a resolution error: `B` wrote a `requires` that `A` does not have | delete it; the inherited `requires` (if any) already holds in the body |
| a compiled function cannot be changed into a ghost function in a refining module | a resolution error: `B` wrote `ghost function` where `A` has `function` | write `function`, as in `A` |
| a compiled module is not allowed to use an abstract module (S) | a resolution error: a concrete module that refines a client of `import S : A` has no `import S = B`, so `S` is still "some refinement of `A`" | add `import S = B` in the concrete module |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Max`

Statement: `Spec` declares `Max(a, b)` with no body and two `ensures`: `Max(a, b)` is at least `a`
and at least `b`, and it is `a` or `b`. From those alone, `Spec` proves `MaxComm` and `UsesSpec`
proves `S.Max(3, 5) == 5` for every module `S` that refines `Spec`. `Impl refines Spec` (frozen)
must give `Max` a body; `UsesImpl` instantiates `S` with `Impl`.

### Abstract modules and refinement

**R1 · `abstract module A { function F(..): T ensures Q }`, `module B refines A { function F(..): T
{ body } }`, `import S : A` and `import S = B`.** Inside an abstract module a function may have no
body. Then the **context** holds only its `ensures` (the contract): lemmas in `A` are proved from the
contract alone, and a fact the contract does not imply is unknown even if every body you have in
mind satisfies it. `module B refines A` copies everything in `A` into `B`. `B` repeats `F`'s
signature, with the same parameter names, and gives a body. That adds a **goal**: the body must meet
the inherited `ensures`, and a failure points back at `A`'s `ensures` line. In `B` the body is known.
A client module writes `import S : A`, meaning "some module that refines `A`": through `S` only the
contract is known, so the client's lemmas hold for **every** refinement. A concrete module that
refines the client fills `S` in with `import S = B`, and there `S.F` has `B`'s body. Lemmas proved in
`A` or in the client from the contract alone need no work in `B`. Placeholders: `Bigger(x)` with
`ensures Bigger(x) > x` in `R1_Spec`, the body `x + 1` in `R1_Impl` (split over two lines only so
that `+ 1` can be toggled), the client `R1_Client` with `import S : R1_Spec`, and `R1_Concrete` with
`import S = R1_Impl`.

| Experiment | Verifier |
|---|---|
| off R1 `ensures Bigger(x) > x` | ✗ postcondition `ensures Bigger(Bigger(x)) > x + 1` · ✗ postcondition `ensures S.Bigger(0) > 0` |
| probe `assert Bigger(3) > 3;` | ✓ known |
| probe `assert Bigger(3) == 4;` | ✗ unknown |
| off R1 `+ 1` | ✗ postcondition `ensures Bigger(x) > x` |
| probe `assert Bigger(5) == 6;` | ✓ known |
| probe `assert S.Bigger(0) == 1;` | ✗ unknown |
| probe `assert S.Bigger(1) == 2;` | ✓ known |

Without the contract, `TwoSteps` (in `R1_Spec`) and `Pos` (in `R1_Client`) know nothing about
`Bigger`, so both fail; `R1_Impl`'s body is then unconstrained. Inside `R1_Spec`, `Bigger(3) > 3` is
known but `Bigger(3) == 4` is not: some other refinement could pick `x + 7`. Without `+ 1` the body
`x` breaks the inherited `ensures`, and the error's related location is that `ensures` line in
`R1_Spec`. The last three probes are the same question asked in three places: in `R1_Impl` and in
`R1_Concrete` (where `S` is `R1_Impl`) the body is known, in `R1_Client` (where `S` is any refinement)
it is not. Deleting `import S = R1_Impl` cannot be a probe: the file stops resolving with "a compiled
module is not allowed to use an abstract module (S)".

### Worked combinations

**W1 · R1 on a method:** an abstract module may also declare a method with no body. `W1_Spec`
declares `Halve(x)` with `requires x >= 0` and `ensures 2 * r <= x < 2 * r + 2` (so `r` is `x`
divided by 2, rounded down). `W1_Impl` repeats the signature and writes the body; the `requires` is
inherited and may not be strengthened. `W1_Client` imports `W1_Spec` abstractly and calls `H.Halve`
twice; it knows only the `ensures`, which here pin the result down.

| Experiment | Verifier |
|---|---|
| off W1 `r := x / 2;` | ✗ postcondition `ensures 2 * r <= x < 2 * r + 2` |
| probe `assert h == x / 2;` | ✓ known |

Without the step `r` stays `0`, which breaks `x < 2 * r + 2` as soon as `x >= 2`; again the error
points at the `ensures` in the abstract module. In the client, `h == x / 2` is known even though
`Halve`'s body is invisible there: the contract allows only that value.

The exercise is R1 with `Max` for `Bigger`: `Impl`'s header is frozen, and you write the body that
the two inherited `ensures` check, as `+ 1` is checked in R1 and `r := x / 2` in W1. `MaxComm` and
`L` are like `TwoSteps` and `Pos`: proved from the contract, so they need nothing.

## Traps

- **`import S = Impl` does not check that `Impl` refines `Spec` (Dafny 4.11).** A module
  `Impl { function Max(a: int, b: int): int { a } }` with no `refines` verifies with `UsesImpl`, and
  `Max`'s contract is then never checked. That is why the exercise freezes the line
  `module Impl refines Spec {` and Max's signature: with `refines`, the contract is inherited and
  every body is checked against it.
- **The checker cannot make you write `refines` or the imports yourself.** They are frozen (see the
  trap above), so the exercise's only hole is the body. Writing the modules is what R1's objects and
  probes show; read them before or after the exercise.
- **A concrete module must give every bodiless function a body.** An empty `module Impl refines
  Spec { }` is rejected before verification ("This ensures clause is part of a bodyless function"),
  because warnings are errors. That is why the stub has the placeholder `0`.
- **Same signature, same parameter names.** `function Max(x: int, y: int): int` in `Impl` is a
  resolution error. A refining function may not add a `requires` or turn into a `ghost function`.
- **Resolution errors cannot be experiments.** Removing `import S = R1_Impl`, renaming a parameter,
  or adding a `requires` stops the whole file from resolving, so the guide describes them in
  *Reading the verifier output* instead of toggling them.
- **The guide's `x` / `+ 1` split is only for the toggle.** The body is the single expression
  `x + 1`; a function body is one expression, so it cannot lose a line any other way.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an interface: a function known only by its contract | `abstract module A { function F(x: int): int ensures Q }` | R1 |
| a lemma that holds for every implementation | a lemma inside `A`, proved from the `ensures` only | R1 |
| an implementation | `module B refines A { function F(x: int): int { body } }` (same parameter names) | R1 |
| what the body must satisfy | `A`'s `ensures`; errors point there ("Related location") | R1 |
| a client of any implementation | `abstract module C { import S : A  … S.F(x) … }` | R1 |
| plug an implementation into the client | `module D refines C { import S = B }` | R1 |
| an abstract method and its implementation | `method M(..) returns (r: T) ensures Q` in `A`; signature + body in `B` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
