# E087 · The reads clause is the frame: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics, plus a `class` with `var` fields, `modifies o` on a method (it may write
the object `o`), and `opaque function` (E049: outside its own body the verifier does not see an
opaque function's definition, only its signature). **New here:** a function's `reads` clause as a
**frame**, the set of objects its value may depend on, and what a caller learns from it.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a frame error is quoted instead |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E087` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| assertion might not hold | the asserted fact is not known there; after a write, a function's value is known unchanged only if its frame excludes the written object | narrow the function's `reads` clause, or make the caller know the objects differ (`requires c != a`) |
| insufficient reads clause to read field | the function's body reads a field of an object its `reads` clause does not list | list that object (or that field ``o`f``) in `reads` |
| A 'reads' clause that contains '*' is not allowed to contain any other expressions | `reads *` was combined with other objects (a resolution error, before verification) | keep one of the two |

---

## Part 1 · `Total`

Statement: `Total(a, b)` is `a.val + b.val`. It is `opaque`, and its body is frozen; only its frame
is yours. `Client` saves `t := Total(a, b)`, writes `c.val`, and asserts `Total(a, b) == t`, where
`requires c != a && c != b` says `c` is a third cell. Client never sees Total's body: it must get
the assert from Total's frame alone.

### The reads clause

**R1 · `reads p` on a function** changes the **goal list**. The function's body may read fields of
only the objects listed. With no `reads` clause it reads no object, so a body mentioning `p.v` is an
error. `reads *` means every object, so it also lets the body read `p.v`. The body alone does not
decide between `reads p` and `reads *`; the callers do (R2, R3). Placeholders:
`class Box { var v: int }`, the function body `2 * p.v`.

| Experiment | Verifier |
|---|---|
| probe `opaque function NoFrame(p: Box): int { 2 * p.v }` | ✗ "insufficient reads clause to read field" |
| probe `opaque function StarFrame(p: Box): int reads * { 2 * p.v }` | ✓ known (it verifies) |

### What a caller learns from the frame

**R2 · `reads p` (what callers learn)** changes the **context**. Even with the body hidden, a caller
knows the function's value depends only on the objects in its frame (Dafny's *frame axiom*). After a
write to an object `q` that the verifier knows is not `p`, `Twice(p)` keeps its value. Without
`q != p`, `q` might be `p` itself, and the value is forgotten. Placeholders: `opaque function
Twice(p: Box): int reads p`, a second box `q`, `modifies q`, the write `q.v := 5;`.

| Experiment | Verifier |
|---|---|
| off R2 `requires q != p` | ✗ assertion `assert Twice(p) == t;` |

**R3 · `reads *` (what callers learn)** changes the **context**: the function may depend on every
object, so after **any** write its value is forgotten, even a write to an object known to differ
from `p`. A transparent (not opaque) body hides this: the verifier unfolds `TwiceOpen(p)` to
`2 * p.v`, sees that `p.v` did not change, and never consults the frame. Placeholders:
`TwiceAll` (opaque, `reads *`) and `TwiceOpen` (not opaque, `reads *`), both with body `2 * p.v`.

| Experiment | Verifier |
|---|---|
| probe `assert TwiceAll(p) == t;` | ✗ assertion `assert TwiceAll(p) == t;` |
| probe `assert TwiceOpen(p) == w;` | ✓ known |

### Worked combinations

**W1 · R1 + R2:** `W1_Scaled(p, a)` is `p.v * a[0]` for a box `p` and an array `a`; its frame lists
both, `reads p, a`. The client writes a third box `q`, known to differ from `p` (and from `a`, which
has another type), and keeps the value. Writing an object in the frame (`a[0]`) forgets it.
`modifies q, a` only permits writes: `a` is not written unless the probe runs, so it costs nothing.

| Experiment | Verifier |
|---|---|
| off W1 `requires q != p` | ✗ assertion `assert W1_Scaled(p, a) == t;` |
| probe `a[0] := 3;` | ✗ assertion `assert W1_Scaled(p, a) == t;` |

The exercise is W1 with two cells: list the objects the body reads (R1), and Client's
`c != a && c != b` does the rest (R2), where the stub's `reads *` gave nothing (R3).

## Traps

- **A caller sees the frame, not the body.** Total's body reads only `a` and `b`, yet with `reads *`
  Client must assume Total may depend on `c`. The stub fails with one error, "assertion might not
  hold", on Client's assert.
- **Listing only one cell** (`reads a`) gives "insufficient reads clause to read field" in Total's
  body; Client itself then verifies. No `reads` line at all gives that error twice, once per cell.
- **`reads *` cannot be combined** with other objects: adding `reads a, b` under `reads *` is a
  resolution error. Replace the line.
- **`opaque` is what makes the frame matter.** With a transparent body the verifier unfolds
  `Total(a, b)` to `a.val + b.val` and needs no frame (the R3 probe on `TwiceOpen`). That is also
  why `ensures` is banned here: `reads *` plus an `ensures` restating the body verifies, but only
  by putting the hidden body back into the contract.
- **Other spellings of the same frame also pass:** `reads {a, b}` (a set of objects) and
  ``reads a`val, b`val`` (field frames, E068).
- **Frames are about objects that may be equal.** `reads a, b` helps Client only because it knows
  `c != a` and `c != b`; drop either `requires` and the assert fails again (R2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a function whose body reads fields of `p` | `reads p` | R1 |
| a function that reads two objects | `reads p, a` (or `reads {p, a}`) | R1, W1 |
| callers keep `F(p)` across a write to `q` | `reads p` on `F`, and `q != p` known (`requires`, or `q` fresh) | R2 |
| a function that may read anything | `reads *`: callers forget its value after every write | R3 |
| a function that depends on one field only | ``reads p`f`` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
