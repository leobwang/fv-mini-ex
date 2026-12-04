# M053 · Composite accumulator through a trait: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the class or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, constructors, methods, `requires`/`ensures`, `modifies`,
`old(e)`, `fresh(o)`; M052's traits (`extends`, a body for every trait member, calls through the
trait use only the trait's contract); and M044/M045's dynamic-frames shape: a ghost footprint
`Repr`, an invariant `Valid()` that reads only `this, Repr`, ghost updates, and a mutator's
`fresh(Repr - old(Repr))`.
**New here:** an invariant that calls the invariant of objects it owns through a trait, the
termination measure of that call, forwarding a method call to an owned object and taking its
grown footprint back, a constructor that takes ownership of objects it is given, and disjoint
footprints of two owned objects.

**Terms.** The **footprint** `Repr` is a ghost `set<object>` holding the object itself and every
object it owns. The **abstract state** here is the ghost `Total`, the sum of every int added: what a
client reasons about. An object **owns** another when the other is in its `Repr`; then only the
owner should change it. A **composite** is an object built from parts that have the same interface
as itself: a `Pair` is an accumulator made of two accumulators, each a `Leaf` or another `Pair`.
`A !! B` (disjoint sets) means `A` and `B` have no element in common. `A <= B` on sets means every
element of `A` is in `B`. A **termination measure** (`decreases e`) is a value that must get
strictly smaller at every recursive call; for sets, smaller means a proper subset. A call
`c.Valid()` with `c` of trait type is a call **through the trait** (dynamic dispatch): it runs the
body of whichever class `c` really is, so the verifier treats it as a call to the trait's `Valid()`,
which may call itself again on `c`'s parts.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M053` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" on one conjunct of `Valid()`) | at the end of the constructor or `Add`, that conjunct of the invariant is false or unknown | the assignment that re-establishes it (`Repr`, `Total`), or a `Valid()` conjunct that keeps it true across the child's `Add` |
| decreases clause might not decrease (at a call `c.Valid()` inside `Valid`, or `c.Add(x)` inside `Add`) | `c.Repr` is not known to be a proper subset of `Repr` | in `Valid`, before the call: `c.Repr <= Repr` and `this !in c.Repr` (R1) |
| insufficient reads clause to invoke function | `Valid` calls `c.Valid()` before its conjuncts have put `c` and `c.Repr` inside `Repr` | move the guards before the call (R1) |
| insufficient reads clause to read field | `Valid` reads `c.Repr` or `c.Total` before `c in Repr` | `c in Repr` first (R1) |
| call might violate context's modifies clause | `c.Add(x)` may write `c.Repr`, which is not known to lie inside `Add`'s `modifies Repr` | `c.Repr <= Repr` in `Valid` |
| a precondition for this call could not be proved (related: `requires Valid()` of the trait's `Add`) | the child is not known to be valid when `Add` calls it | `c.Valid()` in `Valid` |
| method's (possibly automatically generated) decreases clause must be below or equal to that in the trait | a class method dropped the trait method's `decreases` | restate it (R5); in the exercise it is frozen |
| field 'left', which is subject to definite-assignment rules, might be uninitialized at this point in the constructor body | the constructor never sets a `const` field | set it from the parameter |

---

## Part 1 · `Valid (Pair)`

Statement (frozen): the trait `Accumulator` declares `Total`, `Repr`, `Valid()` with
`reads this, Repr`, `decreases Repr, 1` and `ensures Valid() ==> this in Repr`, and `Add(x)` with
`modifies Repr`, `decreases Repr`, `ensures Valid() && fresh(Repr - old(Repr))` and
`Total == old(Total) + x`. `Leaf` is a finished class: its `Valid()` is `this in Repr && Total == t`.
`Pair` has two `const` fields `left` and `right`, both of type `Accumulator`, so each may be a leaf
or another pair. The hole is `Pair`'s `Valid()` body: you design it. The constructor (Part 2) must
make it true, and `Add` (Part 3) relies on it and must make it true again, together with `Add`'s own
extra promise `left.Valid() && right.Valid() && Total == left.Total + right.Total`.

**R1 · calling a sub-object's `Inv()` inside `Inv()`** changes the **goal list**. The call must stay
inside the frame (`reads this, Repr`), and it must terminate. So, before the call, earlier
conjuncts must say `inner in Repr` and `inner.Repr <= Repr` (`&&` is read left to right, and each
conjunct may assume the ones before it), and `this !in inner.Repr` makes `inner.Repr` a proper
subset of `Repr`: `this` is in one and not the other. That is what `decreases Repr, 1` compares.
`inner` has the trait's type, so the call runs whichever class `inner` really is. Placeholders:
trait `Box` with ghost `Val`, `Repr` and `Inv()`; class `R1_Wrap` with `const inner: Box` and
`Val == inner.Val`.

| Experiment | Verifier |
|---|---|
| probe `inner.Inv() &&` | ✗ unknown: two errors at the call, "insufficient reads clause to invoke function" and "decreases clause might not decrease" |
| off R1 `this !in inner.Repr &&` | ✗ termination `inner.Inv() &&` · ✗ postcondition `this in Repr &&` · ✗ postcondition `inner.Inv() &&` · ✗ postcondition `Val == inner.Val` · ✗ postcondition `ensures Inv() && fresh(Repr - old(Repr)) && Val == old(Val) + 1` · ✗ termination `inner.Bump();` |

The probe puts the call before the guards: two errors at the call, "insufficient reads clause to
invoke function" and "decreases clause might not decrease". Turning R1 off gives six errors, and
only the first is in `Inv`. The other five are in `R1_Wrap.Bump`: `this !in inner.Repr` also tells
`Bump` that `inner.Bump()` cannot write the wrap's own fields. Without it, `Inv()` fails at the end
of `Bump` on three conjuncts (`this in Repr`, `inner.Inv()`, `Val == inner.Val`), so does
`fresh(Repr - old(Repr))`, and the call `inner.Bump()` itself may not terminate. In `Pair`
the same conjunct does both jobs too, with one difference: removing `this !in left.Repr` gives a
termination error at `left.Valid()` but none at `left.Add(x)`. The full `Valid()` already makes
`left.Repr` a proper subset of `Repr` there, because `right` is in `Repr` but not in `left.Repr`
(`right in right.Repr` by `right.Valid()`, and `left.Repr !! right.Repr`). Inside `Valid`, at
the call `left.Valid()`, `right.Valid()` is not yet known, so only `this !in left.Repr` gives it.

**R4 · disjoint footprints, `requires a.Repr !! b.Repr`,** change the **context** after
`a.Bump()`: `a.Bump()` may write only `a.Repr`, and `b.Inv()` reads only `b` and `b.Repr`, so
`b.Inv()` and `b.Val` keep their values. `b in b.Repr` (from `b.Inv()`'s `ensures`) puts `b`
itself out of `a`'s reach too. Without `!!` the two may share an object, and `b` is forgotten.
Placeholders: `a b: Box`, both with `Inv()`, `modifies a.Repr`.

| Experiment | Verifier |
|---|---|
| off R4 `requires a.Repr !! b.Repr` | ✗ postcondition `ensures b.Inv() && b.Val == old(b.Val)` |
| probe `a.Bump();` | ✓ known |

Turning R4 off gives two errors, one on each conjunct of the `ensures`. The probe is a second
`a.Bump()`: it is allowed, because every object that joined `a.Repr` in the first call is new, and
a method may write new objects; and `b` still survives it.

In `Pair`, `left.Repr !! right.Repr` is R4 inside `Valid()`: `Add` hands `x` to one child, and the
other child's `Valid()` and `Total` must survive. Its partner is `right.Valid()`, even though `Add`
never calls `right`: only `right.Valid()` gives `right in right.Repr` (by the trait's `ensures`), so
without it the object `right` itself could lie in `left.Repr`, where `left.Add(x)` may write it. In
a scratch copy of the solution, replacing `right.Valid()` by `right in right.Repr` leaves one
error, on `Add`'s last `ensures`, which asks for `right.Valid()` by name.

## Part 2 · `constructor (Pair)`

Statement: `requires l.Valid() && r.Valid() && l.Repr !! r.Repr`; `ensures Valid()`,
`fresh(Repr - l.Repr - r.Repr)`, `left == l && right == r` and `Total == l.Total + r.Total`. The
pair takes ownership of `l` and `r`: their footprints become part of its own, and everything else
in it must be new.

**R3 · a constructor that takes ownership of a given object `i`,** with
`ensures fresh(Repr - i.Repr)`, changes the **goal list**: `Repr` must hold `this` and everything
`i` owns, and no other old object. `Repr := {this} + i.Repr;` does it: `this` is the only new
object. `this !in i.Repr` holds with no step, because `this` is being allocated now and `i.Repr`
existed before. `i.Inv()` still holds at the end, because the constructor writes no object it was
given. Placeholders: class `R3_Wrap`, a box `i` with `i.Inv()`.

| Experiment | Verifier |
|---|---|
| off R3 `Repr := {this} + i.Repr;` | ✗ postcondition `this in Repr &&` · ✗ postcondition `inner in Repr &&` · ✗ postcondition `inner.Repr <= Repr &&` · ✗ postcondition `ensures Inv() && fresh(Repr - i.Repr) && inner == i` |

Without the assignment `Repr` is an arbitrary set: three conjuncts of `Inv()` fail, and so does
`fresh(Repr - i.Repr)` (the fourth error). In `Pair` there are two owned objects:
`Repr := {this} + l.Repr + r.Repr;`.

## Part 3 · `Add (Pair)`

Statement: `requires Valid()`, `modifies Repr`, `decreases Repr`; `ensures Valid()`,
`fresh(Repr - old(Repr))`, `Total == old(Total) + x`, and Pair's extra
`left.Valid() && right.Valid() && Total == left.Total + right.Total`. An override may add `ensures`
to the trait's (M052 R3); only callers that know the object is a `Pair` see them. So
the children's totals must really go up by `x` in sum: keeping the sum only in the pair's own
ghost `Total` breaks the last `ensures`. Handing all of `x` to one child is the simplest way; any
split whose parts add up to `x` (say `x + 1` to one child and `-1` to the other) also verifies,
since only the sum of the totals is promised.

**R2 · `inner.Bump();` on an owned object** changes the **context** by the trait's `ensures`:
`inner.Inv()` again, `inner.Val` one higher, and `fresh(inner.Repr - old(inner.Repr))`, so every
object that joined `inner.Repr` is new; in particular `this` is still not in it. But `inner.Repr`
may have grown, so `inner.Repr <= Repr` is lost until the owner adds `inner.Repr` to its own
`Repr`. Only new objects join, so the owner's `fresh(Repr - old(Repr))` still holds.
Placeholders: class `R2_Wrap`.

| Experiment | Verifier |
|---|---|
| probe `assert this !in inner.Repr;` | ✓ known |
| probe `assert inner.Repr <= Repr;` | ✗ unknown |
| off R2 `Repr := Repr + inner.Repr;` | ✗ postcondition `inner.Repr <= Repr &&` |

Both probes sit right after `inner.Bump();`. The first is known from the trait's
`fresh(Repr - old(Repr))`; the second is the conjunct the R2 step restores.

**R5 · `decreases Repr` on the trait's method** changes the **goal list** of every call through
the trait: `inner.Bump()` inside a `Bump` must have a smaller `inner.Repr`, which R1's conjuncts
give. Each class repeats the clause, because a class method's measure must be at most the trait's;
without it the class method gets a default measure that is not. Placeholders: class `R5_Slot`, a
box with one field `v`.

| Experiment | Verifier |
|---|---|
| off R5 `decreases Repr` | ✗ termination `method Bump()` |

The message is "method's (possibly automatically generated) decreases clause must be below or equal
to that in the trait". In the exercise every `decreases` is frozen; R5 says why the call
`left.Add(x)` needs `left.Repr` to be a proper subset of `Repr`. In `Pair` the full `Valid()`
gives that: `left.Repr <= Repr`, and `this` and `right` are in `Repr` but not in `left.Repr`.

### Worked combination

**W1 · R3 + R4:** a wrap `w` around a slot `x`, and a second slot `s` made after it, both bumped
through a `seq<Box>`, then `w` bumped directly. `s.Repr` is fresh when `s` is made, so it is
disjoint from `w.Repr` (R3, R4), and `Bump`'s `fresh(Repr - old(Repr))` keeps them disjoint after
every bump.

| Experiment | Verifier |
|---|---|
| probe `assert w.Repr !! s.Repr;` | ✓ known |
| off W1 `bs[1].Bump();` | ✗ postcondition `ensures w.Inv() && w.Val == 2 && s.Inv() && s.Val == 1` |
| probe `x.Bump();` | ✗ postcondition `inner.Repr <= Repr &&` · ✗ postcondition `Val == inner.Val` |

The last probe bumps the owned slot `x` directly, behind its owner's back. The call itself is
allowed (`x` is new in this method), but `w.Inv()` breaks on two conjuncts: `x.Repr` may have
grown, and `x.Val` no longer equals `w.Val`. Change an owned object only through its owner.

The frozen `Client` is W1 with two levels: `b` is `Pair(Pair(a, c), d)`, `s` a leaf made after
`b`, both reached through `xs: seq<Accumulator>` and then directly. The dispatched calls use only the
trait's contract. `b.Total` starts at `0` (each constructor's `Total == l.Total + r.Total`, over
leaves at `0`), and `b.Valid() && b.Total == 8` follows from `Total == old(Total) + x` twice: `5`
through `xs[0]` and `3` directly. `s` keeps its own `Total` (`2 + 4`) by R4, as in W1.

## Traps

- **Order inside `Valid`.** `&&` is read left to right, so `c in Repr` and `c.Repr <= Repr` must come
  before anything that reads `c`'s fields or calls `c.Valid()`. The other order is rejected with
  "insufficient reads clause to invoke function" (or "… to read field") (R1).
- **`this !in c.Repr` does double duty.** Inside `Valid` it is what makes the call `left.Valid()`
  terminate, and in `Add` it keeps the pair's own fields and the child's footprint apart: the
  child's `Add` never writes the pair's fields, and the pair's writes to its own `Repr` and
  `Total` never change `c.Valid()`. Without it on `left`, the solution gets six errors; without
  it on `right`, one, on `left.Valid() && right.Valid()` at the end of `Add` (R1).
- **`right.Valid()` is needed even though `Add` never calls `right`.** It is the only source of
  `right in right.Repr`; without it `left.Add(x)` may write `right` (Part 1).
- **Put the grown footprint back.** After `left.Add(x)`, `left.Repr` may contain new objects;
  without `Repr := Repr + left.Repr;` `Valid()` fails on `left.Repr <= Repr` (R2).
  `Repr := {this} + left.Repr + right.Repr;` also verifies.
- **Change an owned object only through its owner.** Calling `Add` on a leaf that a pair owns is
  allowed when the leaf is new, but the pair's `Valid()` is lost (W1's `x.Bump()` probe).
- **`decreases Repr, 1` is not what makes this exercise terminate.** In a scratch copy of the
  solution, deleting it from all three `Valid` declarations still verifies: by default a
  function's measure starts with its `reads` frame, here also `Repr`. The `, 1` matters when the
  trait also has a function `F` with `decreases Repr` and `requires Valid()`, and `Valid` calls
  `F` on its children: then `F` calling `Valid()` on the same object must go down, and `Repr, 1` is
  below plain `Repr` (measured in a scratch file: without the `, 1`, two "decreases clause might
  not decrease" errors). The topic writes it in every trait-level `Valid` for that reason.
- **The frozen `Client` needs `fresh(Repr - old(Repr))` on `Add`.** In a scratch copy, deleting it
  from every `Add` gives seven errors: two postcondition errors in `Pair.Add`, "call might violate
  context's modifies clause" and "a precondition for this call could not be proved" at both
  `b.Add(3);` and `s.Add(4);`, and "assertion might not hold" on `b.Valid() && b.Total == 8`.
- **`const` fields are set only in the constructor**, and must be: leaving `left` unset is "field
  'left', which is subject to definite-assignment rules, might be uninitialized".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a predicate that calls an owned object's predicate | `c in Repr && c.Repr <= Repr && this !in c.Repr && … && c.Valid()`, guards first | R1 |
| two owned objects that cannot touch each other | `left.Repr !! right.Repr`, plus both `Valid()`s | R4 |
| take ownership of `l` and `r` in a constructor | `Repr := {this} + l.Repr + r.Repr;` (gives `fresh(Repr - l.Repr - r.Repr)`) | R3 |
| forward a call to an owned object | `c.Add(x);` (needs `c.Valid()`, `c.Repr <= Repr`, and `c.Repr` a proper subset of `Repr`) | R2, R5 |
| take back the child's grown footprint | `Repr := Repr + c.Repr;` | R2 |
| keep the ghost abstraction in step | `Total := Total + x;` | |
| a class method that implements a trait method with `decreases` | restate the trait's `decreases Repr` | R5 |
| put two composites side by side in a client | make the second after the first: its `Repr` is fresh, so disjoint | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
