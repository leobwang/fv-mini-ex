# E065 · A cell object: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, assignment, and `old(e)` in an `ensures`
(the value of `e` when the method started). **New here:** a `class` with a field, a `constructor`,
making an object with `new C(args)`, and a method that changes a field of its object
(`modifies this`, `old(f)` on a field).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E065` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the constructor or method, the field does not have the promised value | the assignment to the field that gives it that value |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| assignment might update an object not in the enclosing context's modifies clause | the method writes a field of an object its `modifies` clause does not list | `modifies this` on a method of the class; `modifies c` on a method that writes `c.f` |
| call might violate context's modifies clause | the caller calls `c.M()`, where `M` has `modifies this`, but may not change `c` itself | list `c` in the caller's `modifies`, or allocate `c` in the caller with `new` |
| in the first division of the constructor body (before 'new;'), 'this' can only be used to assign to its fields (a **resolution** error: nothing is verified until it is gone) | the constructor body reads a field (`val := val + v;`) or calls a method of the object (`Add(v);`) | assign each field from the parameters only |
| when allocating an object of type 'Cell', one of its constructor methods must be called (resolution) | `new Cell` without arguments, when the class has a constructor | `new Cell(3)`: the arguments go to the constructor |

---

## Part 1 · the constructor of `Cell`

Statement: `Cell` is a class whose objects each hold one integer field `val`. The constructor makes
a new Cell whose `val` is the argument `v`.

### Making an object

**R1 · `class C { var f: int  constructor (x: int) ensures f == x { f := x; } }` and `new C(args)`.**
A class declares a type of **objects**: each object has its own copy of every field, and a field's
value can change over time. A constructor makes one object. Its `ensures` are the **goal list**,
about the new object's fields, and its body assigns them: `f := e` is short for `this.f := e`,
where `this` is the object being made. A field not yet assigned has no known value. The body may
only *assign* fields: reading one, or calling a method of `this`, is a resolution error (table
above), so it cannot be a probe. In a caller, `var a := new C(args);` runs the constructor and
changes the **context**: the constructor's `ensures` hold of `a`, and `a` is fresh, so it is a
different object from every object that existed before. Placeholders: the class `Meter` with the
field `reading`, the argument `start`.

| Experiment | Verifier |
|---|---|
| off R1 `reading := start;` | ✗ postcondition `ensures reading == start` |
| probe `assert a.reading == 3;` | ✓ known |
| probe `assert a != b;` | ✓ known |
| probe `assert a.reading == b.reading;` | ✓ known |

Two calls `new Meter(3)` give two different objects (`a != b`) whose fields happen to be equal.
Objects are compared by identity, not by their fields.

## Part 2 · `Add`

Statement: `c.Add(x)` adds `x` to the field `val` of the object `c`; `old(val)` is `val` when the
call started.

### Changing a field

**R2 · a method that writes a field: `modifies this` and `old(f)`.** A method of the class runs on
an object, `this`: in the call `m.Double()`, `this` is `m`, and `reading` in the body means
`this.reading`. Its `ensures` are the **goal list**, as for any method. `modifies this` lets the
body assign the fields of `this` (without it: "assignment might update an object not in the
enclosing context's modifies clause"; try it by commenting out `modifies this` in the guide), and it
tells every caller that no other object changed. `old(reading)` is the field's value when the call
started; plain `reading` is its value now (at the end, in an `ensures`). After the call
`m.Double()`, the caller knows the `ensures` with `m` for `this`. Placeholders: `Meter`, the method
`Double` with `ensures reading == 2 * old(reading)`.

| Experiment | Verifier |
|---|---|
| probe `assert reading == old(reading);` | ✓ known |
| off R2 `reading := 2 * reading;` | ✗ postcondition `ensures reading == 2 * old(reading)` |
| probe `assert reading == old(reading) + old(reading);` | ✓ known |
| probe `assert m.reading == 6;` | ✓ known |
| probe `assert m.reading == 3;` | ✗ unknown |

At the start of the body nothing has changed, so `reading == old(reading)`. After the assignment
`old(reading)` still means the start value. On the right-hand side of `reading := 2 * reading;`,
`reading` is the value before this assignment. The caller of `m.Double()` knows `m.reading == 6`
and no longer `m.reading == 3`.

### Worked combinations

**W1 · R2 seen from a caller with two objects.** `modifies a` lets `W1_frame` change `a`, and the
call `a.Double()` changes only its `this`, which is `a`. So `b` keeps its value, but only if `b` is a
different object. For two parameters, `requires a != b` says so.

| Experiment | Verifier |
|---|---|
| off W1 `requires a != b` | ✗ postcondition `ensures b.reading == old(b.reading)` |
| probe `assert a.reading == 2 * old(a.reading);` | ✓ known |

**W2 · R1 + R2 on fresh objects.** No `requires` and no `modifies` are needed: a method may always
change objects it allocated, and two objects from `new` are different (R1), so a call on one leaves
the other alone.

| Experiment | Verifier |
|---|---|
| probe `assert b.reading == 5;` | ✓ known |
| probe `assert a.reading + b.reading == 7;` | ✓ known |

The exercise combines them: the constructor assigns the field (R1), Add assigns it from its own
value (R2), and the frozen `TestCell` is W2's situation: `new Cell(3)` gives `c.val == 3`, and
Add's `ensures` then gives `c.val == 7`.

## Traps

- **A constructor may only assign fields.** `val := val + v;` or `Add(v);` in the constructor body
  is a resolution error ("in the first division of the constructor body (before 'new;'), 'this'
  can only be used to assign to its fields"). Write `val := v;`. (A body may continue after a line
  `new;`, where `this` is complete and its methods may be called; this exercise does not need it.)
- **An empty constructor body still type-checks.** An `int` field gets some value, but not a known
  one, so the `ensures` fails, not the resolver.
- **On the right-hand side, a field is its current value.** In `val := val + x;` the `val` on the
  right is the value before the assignment, which at the start of `Add` is `old(val)`.
- **`modifies this` is what allows the write.** It is frozen here; without it a field assignment
  fails with "assignment might update an object not in the enclosing context's modifies clause".
- **Two objects with equal fields are still two objects.** `==` on objects compares identity. A
  call on `a` can change `b` when `a == b`, which is why two parameters need `requires a != b` (W1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a type of objects with a field | `class C { var f: int … }` | R1 |
| make an object | `var c := new C(args);` (runs the constructor; `c` is fresh) | R1 |
| a constructor | `constructor (x: int) ensures f == x { f := x; }` (assign fields only) | R1 |
| read or write a field | `c.f`, `c.f := e;`; inside the class `f` means `this.f` | R1, R2 |
| a method that changes its object | `method M() modifies this ensures f == … old(f) …` | R2 |
| call it | `c.M();` (the caller must be allowed to change `c`) | R2 |
| the field's value at the call's start | `old(f)` in the method; `old(c.f)` in a caller | R2, W1 |
| a call on `a` leaves `b` alone | `requires a != b`, or both from `new` | W1, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
