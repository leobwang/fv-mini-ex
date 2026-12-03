# E069 · Use only what is exported: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with an expression body, lemmas with `requires`/`ensures`,
calling a lemma (E032). **New here:** `module`, `import X = M` with qualified names `X.F`, and the
export set `export provides … reveals …`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E069` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the lemma, what the verifier knows does not imply that `ensures`; with an imported function that is only *provided*, usually because no exported lemma was called at the right argument | call the module's lemma once for each fact the goal needs |
| assertion might not hold | the asserted fact is not known there; for a provided function, any fact about its value that no exported lemma has supplied | a lemma call above the assert |
| a precondition for this call could not be proved (+ related location: the `requires`) | the lemma's `requires` at this argument is not known; for a provided constant such as `G.Width()`, its value is hidden too | reveal it in the export set (the library author's choice), or get the fact from an earlier call |
| unresolved identifier: Hidden | a resolution error, not a verification error: `Hidden` is not in the module's export set, so other modules cannot name it at all. The whole file stops checking, which is why the guide has no probe for it | use only exported names |

---

## Part 1 · `TwoSteps`

Statement: module `Counter` has `Zero() = 0`, `Next(x) = x + 1` and the lemma `NextGrows`:
`Next(x) > x`. Its export set reveals `Zero` and provides `Next` and `NextGrows`. Module `Client`
imports it as `C`. Prove, inside `Client`, that `C.Next(C.Next(C.Zero())) > 0`.

### What another module may see

**R1 · `export provides F reveals G` and `import X = M`.** A `module M { … }` groups declarations.
Its **export set** `export provides F reveals G` lists what other modules may use: a **revealed**
`G` with its body, a **provided** `F` with only its signature and its `requires`/`ensures`.
Anything not listed cannot be named outside `M` at all. In another module, `import X = M` makes
the exported names usable as `X.F` and `X.G`. That changes the **context**: `X.G`'s body is known
as for a local function, while `X.F` is a function the verifier knows nothing about except its
contract. A fact about `X.F`'s value comes from a provided lemma: its call adds its `ensures` at
that argument to the context and makes its `requires` a goal. Placeholders: module `Grid` with
`Side() = 3` revealed, `Width() = 4` and `Area(s) = s * s` provided, the provided lemma `AreaPos`:
`requires s > 0 ensures Area(s) > 0`; imported as `G`.

| Experiment | Verifier |
|---|---|
| probe `assert G.Side() == 3;` | ✓ known |
| probe `assert G.Area(3) == 9;` | ✗ unknown |
| probe `reveal G.Area(); assert G.Area(3) == 9;` | ✗ assertion `assert G.Area(3) == 9;` |
| probe `G.AreaPos(G.Width());` | ✗ precondition `requires s > 0` |
| off R1 `G.AreaPos(G.Side());` | ✗ postcondition `ensures G.Area(G.Side()) > 0` |
| probe `assert G.Area(G.Side()) == 9;` | ✗ unknown |

`Side` is revealed, so `G.Side() == 3` is known and `AreaPos`'s precondition `3 > 0` holds. `Width`
is only provided: its value is hidden, so the same call at `G.Width()` fails its precondition. After
the call, the verifier knows `G.Area(G.Side()) > 0` and nothing more: not that it is 9. A `reveal`
on a provided function is accepted but does not reveal it (`reveal` is for `opaque` functions,
E049).

### Worked combinations

**W1 · R1 twice, nested:** `Area` applied to its own result. Each application of the provided
function needs its own lemma call, the inner one first: the first call's `ensures`
(`G.Area(G.Side()) > 0`) is exactly the second call's `requires`.

| Experiment | Verifier |
|---|---|
| off W1 `G.AreaPos(G.Side());` | ✗ precondition `requires s > 0` |
| off W1 `G.AreaPos(G.Area(G.Side()));` | ✗ postcondition `ensures G.Area(G.Area(G.Side())) > 0` |
| probe `assert G.Area(G.Area(G.Side())) > G.Area(G.Side());` | ✗ unknown |

The probe is true of `s * s` for these values, but the body is hidden, and `AreaPos` says only
"positive".

The exercise combines the two: `Zero` is revealed (so `C.Zero() == 0`, like `Side`), `Next` and
`NextGrows` are provided (like `Area` and `AreaPos`), and the goal applies `Next` twice, so it
needs two `NextGrows` calls, inner argument first (W1). `NextGrows` has no `requires`; the second
call's result `C.Next(C.Next(C.Zero())) > C.Next(C.Zero())` chains with the first one's
`C.Next(C.Zero()) > C.Zero()` and with `C.Zero() == 0`.

## Traps

- **One call per application.** `C.Next(C.Next(C.Zero()))` mentions `Next` twice. One `NextGrows`
  call, at either argument, leaves "a postcondition could not be proved on this return path".
- **`reveal C.Next();` does nothing here.** It is accepted, with no warning, but `Next` is not
  `opaque`; a provided body stays hidden from every other module.
- **Inside the library everything is visible.** `NextGrows` (like the guide's `AreaPos`) is proved
  with an empty body inside its own module. The export set changes only what *other* modules see.
- **Names not in the export set are resolution errors.** `G.Hidden()` gives "unresolved
  identifier: Hidden" and stops the whole file before any verification. That is why such a line
  cannot be a `// ?` probe.
- **Qualified names.** With `import C = Counter`, write `C.Next`, `C.NextGrows`; a bare `Next` is
  unresolved. (`import opened Counter` would allow bare names; the frozen spec uses the alias.)
- **The checker cannot force the order of the two calls.** Since `NextGrows` has no `requires`,
  the outer call written first verifies too; W1 shows a case where the order matters.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a module | `module M { … }` | R1 |
| export a function with its body | `export … reveals G` | R1 |
| export only a function's signature and contract | `export provides F` | R1 |
| use another module's exports | `import X = M`, then `X.F(…)`, `X.L(…);` | R1 |
| a fact about a provided function's value | call the module's lemma at that argument: `X.L(a);` | R1 |
| a provided function applied twice | two lemma calls, inner argument first | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
