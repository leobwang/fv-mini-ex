# E066 · Class invariant Valid(): cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `nat` (an `int` that is `>= 0`), and
classes (E064): fields, a constructor, `modifies this`, `old(field)`. **New here:** a
`ghost predicate Valid()` as a class invariant, and the `reads this` clause it needs.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E066` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| insufficient reads clause to read field; Consider adding 'reads this' … | a function or predicate body mentions a field of an object its `reads` clause does not list (with no `reads` clause it may read no object at all) | add `reads this` to the declaration, before its `{` |
| insufficient reads clause to invoke function | a `requires` or body calls a function that reads more than the caller's own `reads` clause allows (for example `Valid()` with `reads *`, called from `Width()` with `reads this`) | give the callee the smaller frame: `reads this` |
| value does not satisfy the subset constraints of 'nat' | a result declared `nat` (here `hi - lo`) is not known to be `>= 0` | a `requires` that implies it; here, a `Valid()` whose body says `lo <= hi` |
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and for `Valid()` also "this proposition could not be proved" on Valid's body) | at the end of the method or constructor, the fields do not satisfy that `ensures`; for `ensures Valid()`, the related location points at the part of Valid's body that fails | assign the fields so they do, or `requires Valid()` so the method starts from a valid object |

---

## Part 1 · `Valid`

Statement: `Valid()` is the class invariant of `Range`: the constructor must establish it from
`a <= b`, `Widen` assumes and keeps it, and `Width()` uses it to know that `hi - lo` is a `nat`.
Write its `reads` clause (on its own line after `// END SPEC`, before the `{`) and its body.

### A predicate over the object's fields

**R1 · `ghost predicate Inv() reads this`** gives a name to a fact about this object's fields.
A function or predicate may read **no** object unless its `reads` clause lists it, so without
`reads this` its body cannot mention `level` or `cap`: Dafny reports "insufficient reads clause to
read field". That is a verification error, not a resolution error, so a file whose predicate lacks
the clause still type-checks. `ghost` means the predicate exists for proofs only and is erased
from the compiled program. Using it: `requires Inv()` changes the **context** of a method: Inv's
body is known at the start, so everything that follows from `0 <= level <= cap` is known too.
Placeholders: the class `Tank` with fields `level, cap: int` and the invariant
`0 <= level <= cap`; the method `R1_room` returning `r := cap - level` with `ensures r >= 0`.

| Experiment | Verifier |
|---|---|
| probe `ghost predicate NoFrame() { 0 <= level }` | ✗ unknown: insufficient reads clause to read field |
| off R1 `requires Inv()` | ✗ postcondition `ensures r >= 0` |
| probe `assert level <= cap;` | ✓ known |

The first probe is the broken version of the predicate: the same kind of body with no `reads`
clause. The other two show what `requires Inv()` buys: without it, `cap - level` is just some
int; with it, `level <= cap` is known and `r >= 0` follows.

In the exercise, `Width()` is the client: it has only `requires Valid()` to go on, and its
result `hi - lo` must be a `nat`. So `Valid()` must say `lo <= hi`, and it may say no more than
the constructor's `a <= b` gives (`lo < hi` fails the constructor's `ensures Valid()`).

## Part 2 · `Widen`

Statement: from a valid range, move `lo` down by `d` and `hi` up by `d`; the range must still be
valid at the end.

### Keeping the invariant

**W1 · R1 + `modifies this`:** a method that changes fields must give the invariant back.
`requires Inv()` says the old field values satisfied it. `ensures Inv()` is a goal about the
**new** values, and the verifier unfolds Inv's body to prove it by itself: no lemma, no assert.
Placeholders: `W1_pour(x: nat)`, which adds `x` to `level` when `level + x <= cap`.

| Experiment | Verifier |
|---|---|
| off W1 `requires Inv()` | ✗ postcondition `ensures Inv() && level == old(level) + x` |
| probe `assert 0 <= level;` | ✓ known |
| probe `assert Inv();` | ✓ known |

Without `requires Inv()`, the level might start negative, and the related location points at
the part of Inv's body that fails (`0 <= level <= cap`). The first probe (at the start) is Inv's
body, known from the `requires`; the second (after the assignment) is the `ensures` goal, already
true for the new values.

The exercise is W1 with two fields: `requires Valid()` gives `lo <= hi` at the start, and after
`lo` goes down and `hi` goes up, `lo <= hi` still holds.

## Traps

- **A predicate reads nothing by default.** Without `reads this`, the body `lo <= hi` gets
  "insufficient reads clause to read field". Because that is a verification error, the stub
  (body `true`, no `reads`) type-checks, and the error appears only once the body reads a field.
- **`true` is not an invariant here.** With the stub's body `true`, `Width()` fails: "value does
  not satisfy the subset constraints of 'nat'" on `hi - lo`. Valid must imply `lo <= hi`.
- **Too strong fails too.** `lo < hi` makes the constructor fail its `ensures Valid()` when
  `a == b`. The invariant must hold for every object the constructor can make.
- **`reads *` is not a shortcut.** Width's frame is `reads this`, so a `Valid()` that reads
  everything cannot be called from Width's `requires`: "insufficient reads clause to invoke
  function". A finer frame, ``reads this`lo, this`hi``, also verifies; ``reads this`lo`` alone fails
  on `hi`.
- **Where the clause goes.** `reads this` goes on its own line between `// END SPEC` and the `{`:
  a declaration's clauses come before its body, and the frozen region ends after the signature.
- **Order of the two assignments in Widen does not matter.** Each `ensures` speaks about the
  final values and `old(...)`, and both orders verify.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a class invariant | `ghost predicate Valid() reads this { … }` inside the class | R1 |
| let a function body read this object's fields | `reads this` before the `{` | R1 |
| read only some fields | ``reads this`lo, this`hi`` | R1 |
| assume the invariant in a method | `requires Valid()` | R1 |
| keep the invariant across a method that writes fields | `requires Valid()`, `modifies this`, `ensures Valid()`; assign the fields | W1 |
| the constructor establishes it | `ensures Valid()` on the constructor; assign every field it mentions | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
