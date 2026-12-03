# M042 · Counter class: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is entry **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, assignment, `nat`.
**New here:** classes with fields, constructors and `new`, methods that write fields
(`modifies this`), calls on objects, aliasing between two objects, and `fresh`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M042` checks that. A probe that is a
statement rather than an `assert` shows whether that statement is allowed there.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the assignment or call that establishes it; for two objects, `requires a != b` |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | at the call `t.M(…)`, the caller does not know M's `requires` about `t` | a `requires` of the caller, or an earlier call whose `ensures` gives it |
| assignment might update an object not in the enclosing context's modifies clause | the method writes a field of an object its `modifies` clause does not list | add the object to `modifies` (`modifies this` in a class method) |
| out-parameter 'b' … might be uninitialized at this return point | an object-typed result was never assigned | assign it, usually from `new` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| value does not satisfy the subset constraints of 'nat' | a value assigned to a `nat` field or variable may be negative (`count - 1` with `count` possibly 0) | a `requires` or guard that keeps it `>= 0` (`requires count > 0`) |
| in the first division of the constructor body (before 'new;'), 'this' can only be used to assign to its fields | a resolution error (rejected before verification, like a type error): the constructor body reads a field of the object it is making | assign the field from the parameters only (`count := start;`) |

---

## Part 1 · `constructor`

Statement: `new Counter(start)` makes a counter whose `count` is `start`. R1 is the constructor's
side, R2 the caller's side (used again in Part 5).

**R1 · `class C { var f: T  constructor (…) ensures … { f := e; } }`** changes the **goal list**: a
class is a type of objects, each with its own copy of every field. The constructor's `ensures` are
goals about the new object's fields, and its body assigns them (`f := e` is short for
`this.f := e`). A field the body does not assign has an arbitrary value, so its `ensures` fails.
Placeholders: the class `Clock` with fields `hours`, `minutes`.

| Experiment | Verifier |
|---|---|
| off R1 `minutes := m;` | ✗ postcondition `ensures minutes == m` |

**R2 · `var c := new C(args);`** changes the **context** of the caller: the constructor's `ensures`
hold of `c`, and `fresh(c)`: `c` was allocated after the current method started, so it differs from
every object that existed before. The caller sees only the `ensures`, never the constructor's body: drop an `ensures` and the caller loses the fact,
although the body still sets the field. Placeholders: `Clock`, a parameter `t: Clock`.

| Experiment | Verifier |
|---|---|
| off R2 `ensures minutes == m` | ✗ postcondition `ensures u.minutes == 30` |
| probe `assert u.hours == 9;` | ✓ known |
| probe `assert fresh(u);` | ✓ known |
| probe `assert u != t;` | ✓ known |
| probe `assert t.hours == 9;` | ✗ unknown |

The last probe: `u` is new, so making it tells nothing about the older object `t`.

## Part 2 · `Inc`

Statement: `Inc` adds one to `count`.

**R3 · a method that writes a field: `modifies this` and `old(f)`** changes the **goal list**:
`modifies this` lets the body assign the fields of the object the method runs on (`level` means
`this.level`), and no other existing object may change. Without it, a field assignment is an error.
In the `ensures`, `old(level)` is the value when the method started and `level` the value at the
end. `modifies this` lets every field of `this` change, so a field that stays the same must be
promised (`ensures cap == old(cap)`): drop it, and the callers no longer know `cap` after a `Fill`.
Placeholders: the class `Tank` with `level`, `cap`, the method
`Fill(k)`.

| Experiment | Verifier |
|---|---|
| probe `assert level == old(level);` | ✓ known |
| off R3 `level := level + k;` | ✗ postcondition `ensures level == old(level) + k` |
| off R3 `ensures cap == old(cap)` | ✗ precondition `t.Fill(1);` (the second call in `R4_call`) · ✗ postcondition `ensures fresh(t) && t.level == c && t.cap == c` (in `W2_full`) |
| probe `assert cap == old(cap);` | ✓ known |
| probe `level := 0;` | ✗ (in Peek, which has no modifies clause) assignment might update an object not in the enclosing context's modifies clause |

The first probe is before the assignment: at the start, `level` and `old(level)` are the same value.

## Part 3 · `Dec`

Statement: `Dec` subtracts one from `count`, when `count > 0`.

`Dec` has the shape of `Inc` and uses R3 again: `modifies this`, one assignment, `old(count)` in the
`ensures`. The new point is the type: `count` is a `nat`, and `count - 1` is a `nat` only because
`Dec` requires `count > 0`. Without that `requires`, the assignment fails "value does not satisfy
the subset constraints of 'nat'" (see *Traps*).

## Part 4 · `Transfer`

Statement: given two different counters, move one unit from `from` to `to`.

**R4 · a call `t.M(args)`** changes the **goal**, then the **context**. First, M's `requires` with
`t` for `this` is a goal at the call. Afterwards M's `ensures` are known, with `old(…)` meaning the
value just before this call. In the caller's own `ensures`, `old(t.level)` is the value when the
caller started. Placeholders: `t: Tank`, two calls `t.Fill(1)`.

| Experiment | Verifier |
|---|---|
| off R4 `requires t.level + 2 <= t.cap` | ✗ precondition `requires level + k <= cap` (at both calls) |
| probe `assert t.level == old(t.level) + 1;` | ✓ known |

**R5 · two objects: `modifies a, b`, and aliasing** changes the **context**. Two parameters of a
class type may be the same object, and then writing `a.level` also changes `b.level`.
`requires a != b` adds "different objects", so a write to one leaves the other alone.
`modifies a, b` lets the method write both. Placeholders: `a b: Tank`; the method `R5_move` sets
`b`'s level to `a`'s and empties `a`, by assigning the fields directly.

| Experiment | Verifier |
|---|---|
| off R5 `requires a != b` | ✗ postcondition `ensures b.level == old(a.level)` |
| probe `assert b.level == old(a.level);` | ✓ known |

**W1 · R4 + R5:** add one unit to each of two tanks. Each call's `requires` must be known at that
call. The first call changes only `a`, and `b` keeps its level only because `a != b`. If `a == b`,
the second call's `requires` can fail as well: the first call used up the room.

| Experiment | Verifier |
|---|---|
| off W1 `requires a != b` | ✗ postcondition `ensures a.level == old(a.level) + 1` · ✗ precondition `b.Fill(1);` |
| probe `assert b.level == old(b.level);` | ✓ known |

## Part 5 · `MakeTwo`

Statement: return two new, different counters, starting at 0 and 10.

**R6 · `ensures fresh(t)`** on a factory (a method that returns new objects) changes the
**context** of its callers. `fresh(t)` means `t` was allocated after the method started. A caller sees only the `ensures`, so it knows the result is new (and differs from all its
own objects) only when the method promises `fresh(t)`. A caller may change a fresh object without a
`modifies` clause. Placeholders: the factory `R6_make(c)`, a caller with a parameter `u: Tank`.

| Experiment | Verifier |
|---|---|
| off R6 `ensures fresh(t)` | ✗ postcondition `ensures t != u` |
| probe `t.Fill(1);` | ✓ known |

**W2 · R2 + R4 + R6:** a factory that fills the tank it made. The constructor's `ensures` give
`Fill`'s `requires`, and `t` is fresh, so the factory may call `Fill` on it with no `modifies`
clause.

| Experiment | Verifier |
|---|---|
| probe `assert t.level + c <= t.cap;` | ✓ known |
| off W2 `t.Fill(c);` | ✗ postcondition `ensures fresh(t) && t.level == c && t.cap == c` |

`MakeTwo` itself needs only R2: results from `new` are fresh and different without any extra step.
R6 is what its `ensures fresh(a) && fresh(b)` gives the methods that call it.

## Traps

- **Aliasing.** Two parameters of a class type may be the same object. Without `from != to` in its
  `requires`, `Transfer` would fail "a postcondition could not be proved on this return path" on
  `ensures from.count == old(from.count) - 1`: if `from == to`, the two calls cancel out (R5).
- **The caller sees only `ensures`.** What a constructor or method body does is invisible to its
  callers; a fact they need must be in an `ensures` (R2, R6).
- **`modifies this` lets every field change.** With more than one field, a field that stays the same
  needs `ensures f == old(f)`, or callers lose it (R3: off R3 `ensures cap == old(cap)`).
- **Before `new;` a constructor body only assigns fields.** (`new;` splits a constructor body in two;
  this problem never needs one.) Reading `count` before it (`count := count + start;`, even after
  `count := 0;`) is a resolution error, rejected before verification like a type error: "in the
  first division of the constructor body (before 'new;'), 'this' can only be used to assign to its
  fields" (R1).
- **`nat` fields.** `count - 1` is a `nat` only when `count > 0`; that is why `Dec` requires it.
  Without that `requires`, the assignment fails "value does not satisfy the subset constraints of
  'nat'".
- **`old` in a caller is the caller's start.** Between two calls, `old(t.level)` still means the value
  when the caller began, not before the latest call (R4).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| set a field in a constructor | `f := e;` (short for `this.f := e;`) | R1 |
| make an object | `var c := new C(args);` | R2 |
| what a caller knows after `new` | the constructor's `ensures`, and `fresh(c)` | R2 |
| a method that writes its own fields | `modifies this`, then `f := e;` | R3 |
| the value of a field at the start | `old(f)`, `old(c.f)` | R3 |
| keep a field the method does not change | `ensures f == old(f)` | R3 |
| call a method on an object | `c.M(args);` (its `requires` must be known first) | R4 |
| a method that writes two objects | `modifies a, b` | R5 |
| writing `a` cannot change `b` | `requires a != b`, or both fresh | R5 |
| promise a returned object is new (a factory) | `ensures fresh(c)` | R6 |
| change an object made in this method | no `modifies` needed (it is fresh) | R6 |
