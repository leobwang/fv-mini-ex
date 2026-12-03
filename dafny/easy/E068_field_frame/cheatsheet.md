# E068 · Modify one field only: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics, plus a `class` with `var` fields, `modifies o` on a method (it may write
the object `o`), and `old(e)` (the value of `e` when the method started). **New here:** a frame that
names one field of an object, ``modifies o`f``.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E068` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures`; after a call it knows only the callee's `ensures` and that everything outside the callee's frame is unchanged | narrow the callee's frame, or add the missing fact to its `ensures` |
| assignment might update an object not in the enclosing context's modifies clause | the method writes a field (object, field pair) that its `modifies` clause does not list | list that object, or that field ``o`f``, in `modifies` |
| call might violate context's modifies clause | the callee's frame is not inside the caller's frame | call a method with a narrower frame, or widen the caller's frame |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `SetVal`

Statement: `SetVal(c, v)` sets `c.val` to `v`. Its body and `ensures` are frozen; only its frame is
yours. `Client` calls `SetVal(c, 5)` and must conclude both `c.val == 5` and that `c.tag` kept its
value. A **frame** is the set of things a method may change; a caller may assume that everything
outside it is unchanged.

### The field frame

**R1 · ``modifies p`x``** (a field frame) changes the **goal list**. Inside the method, only the
field `x` of `p` may be written: `p.y := v;` is an error. A caller then knows that every other field
of `p`, and every field of every other object, kept its value. With `modifies p` the frame is all of
`p`'s fields, so a caller knows nothing about `p.y` after the call. The frame is a set of
(object, field) pairs: writing `p.x` can change `q.x` for another `Point q` unless the verifier knows
`q != p`, because `q` might be `p` itself. The same backtick form names one field in a function's
`reads` clause (``reads p`y``). Placeholders: `class Point { var x: int  var y: int }`, the setter
`R1_SetX(p, v)` with frame ``modifies p`x``, `SetAll(p, v)` with frame `modifies p`, and a second
point `q`.

| Experiment | Verifier |
|---|---|
| probe `p.y := v;` | ✗ "assignment might update an object not in the enclosing context's modifies clause" |
| off R1 `requires p != q` | ✗ postcondition `q.x == old(q.x)` |
| probe `assert p.y == old(p.y);` | ✓ known |
| probe `SetAll(p, 3); assert p.y == old(p.y);` | ✗ assertion `assert p.y == old(p.y);` |

After `R1_SetX(p, 3)`, `p.y == old(p.y)` is known from the frame alone; `R1_SetX` has no `ensures`
about `p.y`. After `SetAll(p, 3)` it is unknown, though `SetAll`'s body never writes `p.y`: a caller
sees only the contract, never the body. Without `requires p != q`, `q.x == old(q.x)` fails because
`q` may be `p`.

### Worked combinations

**W1 · R1 in the caller and in the callee:** `W1_Bump(p)` has the frame ``modifies p`x`` and adds 1
to `p.x` by calling `R1_SetX`, whose frame is inside its own. Calling `SetAll` instead is an error,
because `SetAll` may write any field of `p`.

| Experiment | Verifier |
|---|---|
| off W1 `R1_SetX(p, p.x + 1);` | ✗ postcondition `ensures p.x == old(p.x) + 1` |
| probe `SetAll(p, p.x);` | ✗ "call might violate context's modifies clause" |

The exercise uses R1 once: `SetVal`'s body writes only `c.val`, so its frame can be that one field,
and `Client` then gets `c.tag == old(c.tag)` from the frame, as `R1_Client` gets `p.y == old(p.y)`.

## Traps

- **A caller sees the contract, not the body.** `SetVal`'s body never touches `tag`, yet with
  `modifies c` the call may (for all `Client` knows) change it. The stub fails with one
  postcondition error, on `c.tag == old(c.tag)` in `Client`.
- **Naming the wrong field** (``modifies c`tag``) gives "assignment might update an object not in
  the enclosing context's modifies clause" at `c.val := v;`, plus the same `Client` error.
- **No `modifies` line at all** means SetVal may change nothing: only the assignment error is left.
- **Another route also verifies, and the checker accepts it:** keep `modifies c` and add
  `ensures c.tag == old(c.tag)` in the gap. That promises the same fact one field at a time; a field
  frame says it for every other field at once (and for fields added to the class later). The
  exercise is about the frame, so H3 gives the frame.
- **Frames are (object, field) pairs.** ``modifies p`x`` says nothing about `q.x` for another
  parameter `q` unless `q != p` is known.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a method that may write one field of `o` only | ``modifies o`f`` | R1 |
| a method that may write any field of `o` | `modifies o` | R1 |
| callers know the other fields are unchanged | nothing: it follows from ``modifies o`f`` | R1 |
| another object `q` keeps field `f` | `requires q != o` (or `q` is fresh) | R1 |
| a function that depends on one field only | ``reads o`f`` | R1 |
| call a method from one with a field frame | the callee's frame must be inside the caller's | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
