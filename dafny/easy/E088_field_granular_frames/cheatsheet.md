# E088 · Frames that name a field: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** classes with `var` fields, `reads` and `modifies` naming whole objects, the field frame
of one object (``modifies p`x``, E068), `opaque` functions, and the aggregate `forall` statement (E034:
`forall i | R(i) { a[i] := e; }`; here `forall n | n in s { n.f := e; }` writes field `f` of every
object in `s` at once). **New here:** a field frame over a **set** of objects (``s`f``) in a
function's `reads` and in a method's `modifies`, and what each one tells a caller.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a probe that is a whole statement lists its errors instead |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E088` checks that. A frame error is quoted
in full, since it has no short kind.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | after a write or a call, the verifier forgot a fact the `ensures` needs: the write may touch something the fact's function reads | narrow the function's `reads` or the callee's `modifies` to the field really used (R1, R3), or prove the objects differ (R2, R4) |
| assertion might not hold | the asserted fact is not known there; after a call, only the callee's `ensures` and frame are known | as above |
| call might violate context's modifies clause | the callee's `modifies` frame is not inside the caller's (here: whole objects inside a one-field frame) | give the callee a frame that names the field (R3) |
| assignment might update an object field not in the enclosing context's modifies clause | the method writes an (object, field) pair its `modifies` does not list | list that field: ``modifies s`f`` |
| insufficient reads clause to read field | a function body reads an (object, field) pair its `reads` does not list | list that field: ``reads s`f`` |

---

## Part 1 · `Closed`

Statement: a `Node` has a successor `next` (`null` for none) and a flag `marked`. `Closed(s)` says
every node in `s` whose `next` is not `null` has its `next` in `s`. Its body is frozen; its frame,
the line in the first gap, is yours. The stub's `reads s` names whole nodes. `Closed` is `opaque`:
`Client` never sees its body, so after `MarkAll(s)` it knows `Closed(t)` only through the frame.

### A field frame in `reads`

**R1 · ``reads ls`watts``** (a set, a backtick, one field) changes the **goal list** of the
function: its body may read the field `watts` of the lamps in `ls`, and nothing else. It also
changes every caller's **context**: `Low(ls)` keeps its value across any write that does not touch
the field `watts` of a lamp in `ls`. Writing `l.on` keeps `Low(ls)` whether or not `l` is in `ls`,
so no `requires l !in ls` is needed. Placeholders: `class Lamp { var watts: int  var on: bool }`,
the opaque predicate `Low(ls)` ("every lamp in `ls` draws at most 60 watts"), a lamp `l`.

| Experiment | Verifier |
|---|---|
| probe `l.watts := 40;` | ✗ postcondition `ensures Low(ls)` |

`40 <= 60`, yet `Low(ls)` is forgotten: `l` may be in `ls`, the write touches a field `Low` reads,
and the opaque body cannot be re-evaluated.

**R2 · `reads ls`** (whole objects) changes the **context** less: `LowWide(ls)`, with the same body
and the frame `reads ls`, keeps its value only across writes to objects known to be outside `ls`.
Writing **any** field of a lamp that may be in `ls`, even `l.on`, which the body never reads, makes
the verifier forget it. Placeholders: as R1, with `LowWide` for `Low`.

| Experiment | Verifier |
|---|---|
| off R2 `requires l !in ls` | ✗ postcondition `ensures LowWide(ls)` |

R1 and R2 have the same body `l.on := !l.on;`; only R2 needs the `requires`. In the exercise, `t`
may share nodes with `s`, so `Client` cannot have a `requires` like this one: the frame must name
the field.

## Part 2 · `MarkAll`

Statement: `MarkAll(s)` sets `marked` on every node in `s`, with a frozen aggregate `forall`. Its
frame, the line in the second gap, is yours; the stub's `modifies s` names whole nodes. `Client`'s
own frame is ``modifies s`marked``, and it must still know `Closed(t)` after the call.

### A field frame in `modifies`

**R3 · ``modifies ls`on``** changes the **goal list** of the method: it may write the field `on` of
the lamps in `ls`, and nothing else. Its callers learn that every other field of every object kept
its value, the field `watts` of the lamps in `ls` included. Placeholders: `R3_AllOn(ls)` switches on
every lamp in `ls`.

| Experiment | Verifier |
|---|---|
| probe `forall l \| l in ls { l.watts := 0; }` | ✗ "assignment might update an object field not in the enclosing context's modifies clause" |

**R4 · `modifies ls`** (whole objects) changes a caller's **context** more: after the call, every
field of every lamp in `ls` is forgotten, `watts` included. A fact that reads ``ms`watts`` survives
only when the verifier knows the two sets share no lamp: `ls !! ms` (disjoint). Placeholders:
`AllOnWide(ls)`, the same method with the frame `modifies ls`; a second set `ms` with `Low(ms)`.

| Experiment | Verifier |
|---|---|
| off R4 `requires ls !! ms` | ✗ postcondition `ensures Low(ms)` |

### Worked combinations

**W1 · R1 + R3:** a caller whose own frame is ``modifies ls`on`` calls `R3_AllOn(ls)` and keeps
`Low(ms)` for **any** set `ms`, overlapping `ls` or not: the callee writes no `watts` field, and
`Low` reads nothing else. The callee's frame must lie inside the caller's; `AllOnWide`'s does not.

| Experiment | Verifier |
|---|---|
| off W1 `R3_AllOn(ls);` | ✗ postcondition `ensures forall l :: l in ls ==> l.on` |
| probe `assert forall l :: l in ls ==> l.watts == old(l.watts);` | ✓ known |
| probe `AllOnWide(ls);` | ✗ "call might violate context's modifies clause" (at the call), and ✗ "a postcondition could not be proved on this return path" (on `ensures Low(ms)`) |

The second probe is the exercise's stub in miniature: a whole-object callee inside a one-field
caller is rejected, and the fact read through the field frame is forgotten. The exercise is W1 with
`Closed` for `Low`, `next` for `watts` and `marked` for `on`.

## Traps

- **`Closed` must be opaque for the lesson to bite.** With a visible body, `Client` re-evaluates
  `Closed(t)` after the call from the `next` fields, which ``modifies s`marked`` keeps, and
  `reads s` passes too. That is why `opaque` is in the frozen spec.
- **Narrowing one frame is not enough.** Only `Closed`'s frame narrowed: both stub errors stay
  (`modifies s` may write every `next`). Only `MarkAll`'s frame narrowed: the assertion
  `Closed(t)` still fails (`reads s` covers `marked`).
- **Both fields in `reads`** (``reads s`next, s`marked``) is the same as `reads s` here: the
  assertion fails. So does `reads *`.
- **A promise is not a frame.** Keeping `modifies s` and adding
  `ensures forall n :: n in s ==> n.next == old(n.next)` gives `Client` the fact `Closed(t)`, but
  the call is still rejected: "call might violate context's modifies clause". A caller with a
  field frame can call only a method whose frame is inside it.
- **An empty gap** is an error in the method or function itself, not in `Client`: "insufficient
  reads clause to read field" in `Closed`, "assignment might update an object field not in the
  enclosing context's modifies clause" in `MarkAll`.
- **A field frame needs no disjointness.** ``s`marked`` and ``t`next`` never overlap, whatever
  `s` and `t` share, because the fields differ. With whole objects you would need `s !! t` (R2, R4).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a function that reads one field of every object in a set | ``reads s`f`` | R1 |
| its value survives writes to other fields | nothing: it follows from ``reads s`f`` | R1 |
| a function frame with whole objects | `reads s` (survives only writes to objects outside `s`) | R2 |
| an object is not in a set | `requires l !in s` | R2 |
| a method that writes one field of every object in a set | ``modifies s`f`` | R3 |
| callers know every other field is unchanged | nothing: it follows from ``modifies s`f`` | R3 |
| two sets share no object | `requires s !! t` | R4 |
| call a method from one with a field frame | the callee's frame must be inside the caller's | W1 |
| a function whose callers see only its frame | `opaque ghost predicate P(…) reads …` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
