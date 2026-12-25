# M052 · Shapes trait: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or class **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, classes with fields, `new`, `modifies`,
`reads`, `old`. **New here:** constructor bodies, a trait (an interface whose members may have no
body) and a class that `extends` it, the override check on a restated `ensures`, calls through the
trait (dynamic dispatch) with an upcast `x as T`, and the frame of `modifies this`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M052` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the body, what the verifier knows does not imply that `ensures` | the assignment that makes it true (a field the constructor never set, a field Grow should change) |
| the method must provide an equal or more detailed postcondition than in its parent trait | the override check (R3): the class method's `ensures` do not imply the trait's | restate the trait's `ensures` in the override |
| assertion might not hold | the asserted fact is not known there | in the Client: a `Perimeter` body or a `Grow` body that does not give the right numbers; in `AnySize`: a `Perimeter` body that is wrong for some size |
| class 'C' does not implement trait function 'T.F' (a resolution error) | a bodyless member of the trait has no body in the class | write the member in the class, with the trait's signature |
| member 'x' does not exist in trait 'T' (a resolution error) | the receiver's static type is the trait, which has no `x` | give the variable the class type: `var o: C := new C(…);` |

---

## Part 1 · `constructor (Square)`

Statement: `new Square(s)` must give an object with `side == s`.

**R1 · a constructor's body** changes the **context** at the end of the constructor: each field
holds what the body assigned. A field the body never assigns holds an arbitrary value of its type
(not `0`, not `false`), so an `ensures` about it cannot be proved. A caller of `new C(…)` knows
only the constructor's `ensures`, never its body. Placeholders: `R1_Lamp` with `watts: nat`,
`on: bool`.

| Experiment | Verifier |
|---|---|
| off R1 `watts := w;` | ✗ postcondition `ensures watts == w && !on` |
| off R1 `on := false;` | ✗ postcondition `ensures watts == w && !on` |
| probe `assert l.watts == 60;` | ✓ known |

## Part 2 · `Perimeter (Square)`

Statement: Square's body for the trait's bodyless `Perimeter()`.

**R2 · `class C extends T` with a body for T's function** changes the **context**: inside `C`, and
for any receiver the verifier knows is a `C` (from `new C`, or a variable of type `C`),
`Reading()` unfolds to `C`'s body. So the trait's `ensures` on `Tick`, restated in `C`, becomes a
plain fact about `C`'s fields before and after, and the body's assignments prove it. Every bodyless
member of the trait needs a body in the class, with the trait's signature (Dafny reports a missing
one as "does not implement"). Placeholders: the trait `Meter` (`Reading()`, `Tick(d)` raising the
reading by `2 * d`) and the class `R2_Odometer` with `km: nat`, `Reading() = 2 * km`.

| Experiment | Verifier |
|---|---|
| probe `assert Reading() == 2 * km;` | ✓ known |
| off R2 `km := km + d;` | ✗ postcondition `ensures Reading() == old(Reading()) + 2 * d` |

## Part 3 · `Grow (Square)`

Statement: Square's `Grow` keeps the trait's promise: the perimeter grows by exactly `4 * d`.
Inside Square, `Perimeter()` is your Part 2 body (R2).

**R3 · the override's `ensures`** changes the **goal list**: besides proving its own body, a class
method must show that its `ensures` imply the trait's `ensures` (the *override check*), so a caller
who sees only the trait is never misled. Restating the trait's `ensures` passes it, which is why
the exercise's `Grow` repeats it. An override may add more `ensures` (R3's `calls` counter); only
callers that know the class can use them (R4). Placeholders: `R3_Pedometer` with `steps`, `calls`.

| Experiment | Verifier |
|---|---|
| off R3 `ensures Reading() == old(Reading()) + 2 * d` | ✗ postcondition `method Tick(d: nat)` |

## Part 4 · `constructor (Rect)`

As Part 1 (R1), with two fields: set both. Leaving them out gives one postcondition error per
conjunct of the `ensures`.

## Part 5 · `Perimeter (Rect)`

As Part 2 (R2): Rect's body for the trait's function, from `w` and `h`.

## Part 6 · `Grow (Rect)`

Statement: as Part 3, for two fields. Then the frozen `AnySize` (both perimeters, for every size)
and the frozen Client must verify; R4 and R5 say what it uses.

**R4 · a call through the trait** (`m.Tick(1)` with `m: Meter`, or `shapes[1].Grow(1)` with
`shapes: seq<Shape>`) changes the **context** by the **trait's** `ensures` only: which class's body
runs is decided at run time, so the verifier uses the one contract every class meets. An extra
`ensures` of the class is not known after it; a direct call on a variable of the class type knows
both. The trait's function still unfolds to the class body for an object the verifier knows is of
that class (R2), which is how the Client gets from the trait's `ensures` to `r.Perimeter() == 18`.
Placeholders: `p: R3_Pedometer`, `m: Meter := p`.

| Experiment | Verifier |
|---|---|
| off R4 `m.Tick(1);` | ✗ postcondition `ensures p.Reading() == old(p.Reading()) + 2` |
| probe `assert p.calls == old(p.calls) + 1;` | ✗ unknown |
| probe `assert old(p.calls) + 1 == p.calls;` | ✓ known |

The first probe follows the call through the trait (R4_dispatch); the second follows a direct call
`p.Tick(1)` (R4_direct). Same fact, different call.

**R5 · the frame of `modifies this` and `reads this`** changes the **context** after a call on
`a`: every object other than `a` keeps its fields, so `b.Reading()`, which reads only `b`, keeps its
value. That needs `a != b` to be known: for parameters, say so in `requires`; objects from two
`new`s are known to differ. This is how the Client keeps `sq.Perimeter() == 12` after growing `r`.
Placeholders: `a b: Meter`, `modifies a`.

| Experiment | Verifier |
|---|---|
| off R5 `requires a != b` | ✗ postcondition `ensures b.Reading() == old(b.Reading())` |

### Worked combinations

**W1 · R1 + R2 + R3:** a class `W1_Taxi` with two fields, `base` and `km`, and
`Reading() = base + 2 * km`. The constructor sets both (R1). `Tick` restates the trait's `ensures`
(R3) and moves only `km`, by exactly as much as the reading must grow (R2).

| Experiment | Verifier |
|---|---|
| off W1 `base := b;` | ✗ postcondition `ensures base == b && km == 0` |
| off W1 `km := km + d;` | ✗ postcondition `ensures Reading() == old(Reading()) + 2 * d` |

**W2 · R4 + R5:** a taxi and an odometer, put in a `seq<Meter>` with upcasts `t as Meter`,
`o as Meter`, and the odometer ticked through the seq. The verifier knows which object `ms[1]` is,
uses only the trait's `ensures` at the call (R4), and keeps the taxi's reading because the two come
from different `new`s (R5).

| Experiment | Verifier |
|---|---|
| probe `assert ms[1] == o;` | ✓ known |
| probe `assert ms[0] != ms[1];` | ✓ known |
| off W2 `ms[1].Tick(4);` | ✗ postcondition `ensures t.Reading() == 5 && o.Reading() == 8` |
| probe `assert o.km == 4;` | ✓ known |

The last probe is R2 at work after a dispatched call: the trait's `ensures` says the reading is now
`8`, and `o` is an odometer, so `Reading()` unfolds to `2 * km`.

## Traps

- **An unassigned field is not 0.** A constructor that skips a field leaves it arbitrary; the
  `ensures` about it fails (R1).
- **The override repeats the signature and the `ensures`.** Dropping or weakening the override's
  `ensures` gives "the method must provide an equal or more detailed postcondition than in its
  parent trait" (R3). In the exercise the `ensures` are frozen; you write only the bodies.
- **Every bodyless trait member needs a body in the class.** A missing one is a resolution error,
  "class 'Rect' does not implement trait function 'Shape.Perimeter'", before any verification.
- **A dispatched call knows only the trait's contract** (R4). A fact that only a class's own
  `ensures` gives is unknown after `shapes[1].Grow(1)`.
- **A local from `new` can get the trait's type.** `var o := new C(…);` used both in
  `[o as T]` and as `o.F()` can be inferred as `T`; then `o.x` for a field of `C` is "member 'x'
  does not exist in trait 'T'". Write `var o: C := new C(…);`.
- **`Rect.Grow` is checked through the perimeter only.** `w, h := h + d, w + d;` also verifies: the
  trait does not say how the sides change.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a constructor that meets `ensures f == x` | `f := x;` in its body, every field the `ensures` names | R1 |
| implement a trait's function in a class | the trait's signature (with its `reads`) and a body `{ e }` | R2 |
| implement a trait's method in a class | the trait's signature and `ensures` restated, then a body | R2, R3 |
| an override with more guarantees | extra `ensures` after the restated ones (only class-typed callers see them) | R3 |
| put class objects in a seq of the trait | `var xs: seq<T> := [a as T, b as T];` | W2 |
| what a call through the trait gives | the trait's `ensures` only | R4 |
| another object is unchanged by `x.M()` with `modifies this` | `requires x != y`, or both from different `new`s | R5 |
| use a class-only field of a local | `var o: C := new C(…);` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
