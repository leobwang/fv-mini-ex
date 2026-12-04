# M051 · Subject and observers: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the class or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, constructors, methods, `requires`/`ensures`, `modifies`,
`old(e)`, `fresh(o)`, sequences, `for` loops with invariants; the field frame of one object
(``modifies p`x``); and M044/M045's dynamic-frames shape: a ghost set of objects that an invariant
`reads`, ghost updates. **New here:** an invariant over objects the class does not own, growing
that set, a loop's own `modifies` clause, an invariant for a field the loop never writes, a
per-element update in a loop (done part and untouched part, with `old`), and why the elements must
be distinct.

**Terms.** The **observer pattern**: a *subject* holds a value; *observers* register with it, and
every change of the value is pushed to each of them. Here an observer keeps a copy `cache` of the
value, a counter `notified` (how many changes it has been told of) and a **back pointer**
`subject` (the subject it is registered with). `Obs` is a ghost `set<Observer>`: the observers the
invariant `Valid()` talks about. Unlike a **footprint** `Repr` (M044, M045), which holds objects
the class owns and nobody else writes, `Obs` holds objects that anyone holding them may write: the
subject reads them but does not own them. `(set o | o in list)` (a set comprehension) is the set of
the elements of `list`. ``o`cache`` (a **field frame**) is the one field `cache` of `o`: Register's
``modifies this, o`cache, o`subject`` lets it write those two fields of `o` and no other.
`old(e)` inside a method (also in a loop invariant) is the value of `e` when the **method**
started. In a loop over a sequence, the **done part** is the elements before index `i`, the
**untouched part** those from `i` on.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` / the errors listed (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M051` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" on one conjunct of `Valid()`) | at the end of the method that conjunct is false or unknown | the write or ghost update that re-establishes it: o's fields (R1), the `list`/`Obs` updates (R3), a loop invariant (R5, R6) |
| the same error reported at the `for` line | the facts left after the loop (invariants at `i = \|list\|`, plus what the loop could not touch) do not give that `ensures` | a loop `modifies` clause (R4) or a missing invariant (R5, R6) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass, do not give the invariant again | another invariant it depends on: the untouched part for the done part (R6); distinctness for the untouched part (R6) |
| index out of range (in a loop invariant) | the loop head forgot the sequence, so its length too | a loop `modifies` clause that leaves `this` alone (R4) |
| target object might be null (in a loop invariant) | the loop head forgot `list`, so `list[k]` is any value of the field's heap slot | the same: the loop's `modifies Obs` (R4) |
| assignment might update an object not in the enclosing context's modifies clause | a write outside the method's frame: in `Register`, a field of `o` other than `cache` and `subject` | write only what the frame lists; Register never touches `o.notified` |
| a precondition for this call could not be proved (related: `requires Valid()`) | the caller lost a subject's `Valid()`, e.g. after registering one of its observers with another subject | keep observers apart in the caller: each observer with one subject (W1) |
| assertion might not hold | the asserted fact is not known there | in a client: the contract that tells which objects an invariant covers (W1) |

---

## Part 1 · the constructor `Subject(v)`

Statement (frozen): `Valid()` says `Obs == (set o | o in list)`, that `list` has no duplicates
(`forall i, j :: 0 <= i < j < |list| ==> list[i] != list[j]`), and that every observer in `Obs` has
`cache == value` and `subject == this`. The hole is the constructor: `Valid()`, `value == v` and
`Obs == {}`.

Three assignments: `value`, an empty `list`, an empty `Obs`. With no observers, the
no-duplicates and caching conjuncts hold with nothing to check, and the empty sequence's set of
elements is the empty set (R3's link, at size 0). Measured on a scratch copy of the solution:
without `value := v;` one postcondition error, on `value == v`; without `list := [];` two, on
`Obs == (set o | o in list)` and on the no-duplicates conjunct; without `Obs := {};` one, on
`Obs == (set o | o in list)`.

## Part 2 · `Register(o)`

Statement: `requires Valid() && o !in Obs`, ``modifies this, o`cache, o`subject``, and afterwards
`Valid()`, `value == old(value)`, `Obs == old(Obs) + {o}`.

### The new member's fields

**R1 · an invariant over a ghost set of objects** (`reads this, Lit` with
`forall l :: l in Lit ==> P(l)`) changes the **goal list** of every method that grows the set:
after `Lit := Lit + {l};` the new member must satisfy `P` too, so its fields must be written as
well. The order does not matter: `Inv()` is a postcondition, checked only when `Add` returns, not
between statements (moving `Lit := Lit + {l};` above the two writes still verifies). Writing a lamp that is not yet in `Lit` leaves `Inv()` as it was, since `Inv` reads only `this`
and `Lit`. Placeholders: class `Lamp` (`watts`, `on`); `R1_Panel` with a `level` and a ghost
`Lit: set<Lamp>`, whose `Inv()` says every lamp in `Lit` is on at the panel's level.

| Experiment | Verifier |
|---|---|
| off R1 `l.watts := level;` | ✗ postcondition `forall l :: l in Lit ==> l.on && l.watts == level` |
| off R1 `l.on := true;` | ✗ postcondition `forall l :: l in Lit ==> l.on && l.watts == level` |
| probe `assert Inv();` | ✓ known |

The probe sits after both writes and before `Lit` grows: `l` is not a member yet, so `Inv()` still
holds. In `Register` the two writes are `o`'s cache and back pointer.

### Writing a non-member

**R2 · `requires l !in Lit`** (the written object is not a member) changes the **context**:
`Inv()` reads only `this` and the members of `Lit`, so a write to `l` keeps `Inv()` exactly when
`l` is not one of them. Placeholders: `R2_Panel`, as `R1_Panel`; `Unplug(l)` switches `l` off.

| Experiment | Verifier |
|---|---|
| off R2 `requires l !in Lit` | ✗ postcondition `forall l :: l in Lit ==> l.on && l.watts == level` |
| probe `l.watts := level + 1;` | ✓ known |

The probe writes `l` a second time: any write to a non-member keeps `Inv()`. In `Register`,
`o !in Obs` is why writing `o` disturbs none of the observers already registered. The same fact
serves the frozen `Client` (W1).

### A sequence and its set, in step

**R3 · `Wired == (set l | l in lamps)`** (a sequence and a ghost set kept in step) changes the
**goal list** of every method that appends: both fields change, the sequence by `+ [l]` and the
set by `+ {l}`. If `l` is not in `Wired` it is not in `lamps` either, so appending it keeps the
elements pairwise distinct with no step. Placeholders: `R3_Panel` with `lamps: seq<Lamp>` and a
ghost `Wired`; `Hook(l)` appends `l`.

| Experiment | Verifier |
|---|---|
| probe `assert l !in lamps;` | ✓ known |
| off R3 `lamps := lamps + [l];` | ✗ postcondition `Wired == (set l \| l in lamps)` |
| off R3 `Wired := Wired + {l};` | ✗ postcondition `Wired == (set l \| l in lamps)` |

`Register` is R1 and R3: write `o`'s two fields, append it to `list` and add it to `Obs`, in any
order.
`value` is never assigned, so `value == old(value)` needs no step. Measured on a scratch copy of
the solution: writing `o.notified` in `Register` gives "assignment might update an object not in
the enclosing context's modifies clause", because the frame names only `` o`cache `` and
`` o`subject ``.

## Part 3 · `SetValue(v)`

Statement: `requires Valid()`, `modifies this, Obs`, and afterwards `Valid()`, `value == v`,
`Obs == old(Obs)`, and `forall o :: o in Obs ==> o.notified == old(o.notified) + 1`: every
observer told exactly once.

The loop writes `list[i].cache` and `list[i].notified`. Each `list[i]` is in `Obs` by `Valid()`'s
first conjunct, so the writes are inside `modifies this, Obs`; no assert is needed. After the loop
the done part covers all of `list`, and `Obs == (set o | o in list)` turns that into a fact about
every observer in `Obs`, again with no assert.

### The loop's own frame

**R4 · `modifies Wired` on a loop** changes the **context** at the loop head. A loop with no
`modifies` clause may write everything the method may (here `this` and every lamp in `Wired`), so
at the loop head Dafny forgets every field of those objects: `this.lamps`, `this.Wired` and
`this.level` too, although the loop never assigns them. The loop's own `modifies Wired` says it
writes only the lamps, so every field of `this` keeps its value. Placeholders: `R4_Panel`, whose
`Dim(v)` sets the level and every lamp's watts; `ls` is a local copy of `lamps`, which the loop
cannot forget.

| Experiment | Verifier |
|---|---|
| off R4 `modifies Wired` | ✗ postcondition `Wired == (set l \| l in lamps)` · ✗ postcondition `(forall l :: l in Wired ==> l.watts == level)` · ✗ postcondition `ensures Inv() && level == v` |
| probe `assert lamps == ls && level == v;` | ✓ known |

The probe, inside the loop body, shows the fields of `this` are remembered. In `SetValue` the loop
indexes `list` itself, so without `modifies Obs` the loop head forgets `list` and the errors land
in the invariants instead: measured on a scratch copy of the solution, five of them (Traps).

### A field the loop never writes

**R5 · `invariant forall l :: l in Wired ==> l.on`** (an invariant for a field the loop may write
but never does) changes the **context** at the loop head. The loop's frame is whole lamps (R4), so
at the loop head Dafny forgets every field of every lamp in `Wired`, the switch `on` included,
although the loop writes only `watts`. The invariant carries `on` across. Placeholders:
`R5_Panel`, as `R4_Panel` with `Inv()` also saying every lamp is on.

| Experiment | Verifier |
|---|---|
| off R5 `invariant forall l :: l in Wired ==> l.on` | ✗ postcondition `(forall l :: l in Wired ==> l.on && l.watts == level)` |

In `SetValue` the forgotten field is the back pointer `subject`. A narrower loop frame works too:
in a scratch copy of the solution, ``modifies Obs`cache, Obs`notified`` on the loop, in place of
both `modifies Obs` and the back-pointer invariant, verifies.

### Done part, untouched part

**R6 · a per-element update in a loop** (each lamp's watts goes up by one) changes the **goal
list** of the loop: two invariants, one for the done part (`== old(..) + 1`) and one for the
untouched part (`== old(..)`). `old(e)` in a loop invariant is the value of `e` when the method
started. The untouched part stays untouched only if `q[i]` is none of the later elements, so the
elements must be pairwise distinct; with a duplicate, one lamp would be bumped twice.
Placeholders: `q: seq<Lamp>`, `modifies q` (a sequence of objects is a frame too).

| Experiment | Verifier |
|---|---|
| off R6 `requires forall i, j :: 0 <= i < j < \|q\| ==> q[i] != q[j]` | ✗ invariant maintained `invariant forall k :: i <= k < \|q\| ==> q[k].watts == old(q[k].watts)` |
| off R6 `invariant forall k :: i <= k < \|q\| ==> q[k].watts == old(q[k].watts)` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> q[k].watts == old(q[k].watts) + 1` |

In `SetValue` the distinctness comes from `Valid()`; the done part also says `cache == v`.

### Why the frozen Client works

**W1 · R1 + R2 from the caller's side:** two panels, each with its own lamps, then interleaved
calls. `q.Inv()` survives `p.Add(z)` because `z` is not one of `q`'s lamps (R2). `Inv()` alone says
nothing about any particular lamp: the caller learns which lamps it covers from `Add`'s
`ensures Lit == old(Lit) + {l}`, so `q.Lit` is exactly `{y}`, and only then does `q.Inv()` give
`y.watts == 2`. The panel does not own its lamps, so the caller has to keep them apart.

| Experiment | Verifier |
|---|---|
| off W1 `ensures Lit == old(Lit) + {l}` | ✗ assertion `assert q.Inv() && y.watts == 2;` · ✗ assertion `assert p.Inv() && x.watts == 1 && z.watts == 1;` |
| probe `q.Add(x); assert p.Inv();` | ✗ assertion `q.Add(x); assert p.Inv();` |

With W1 off, `q.Inv()` and `p.Inv()` themselves still verify (the new lamp `z` is off, so it was in
no panel's set); only the lamps' values are lost: three errors, `y.watts`, `x.watts`, `z.watts`.
The probe adds `x` to `q` while it is still in `p`: `x` moves to `q`'s level and `p.Inv()` is
false.

The frozen `Client` is this client with subjects for panels. `b.SetValue(5)` may write `b` and
`b.Obs`, which `Register`'s contract pins to `{a}`; `s.Valid()` reads `s` and `s.Obs == {c}`, all
different objects, so `s.Valid()` and `c`'s fields survive. Measured on a scratch copy of the
solution: dropping `Obs == old(Obs) + {o}` from `Register`'s `ensures` gives four "assertion might
not hold", on `a.cache == 6`, `a.notified == 2`, `c.cache == 7` and `c.notified == 1` (the
`Valid()` and `value` conjuncts still verify).

## Traps

- **A loop with no `modifies` clause forgets the fields of `this`.** In `SetValue`, without the
  loop's `modifies Obs` (invariants kept) there are five errors, all in the two `list` invariants:
  in the done part "index out of range" at both `list[k]` and "target object might be null" at both
  `list[k]`; in the untouched part "target object might be null" at `old(list[k].notified)`. Add
  `modifies Obs` to the loop (R4).
- **The loop's frame is whole observers, so it forgets `subject`.** Without
  `invariant forall o :: o in Obs ==> o.subject == this` there is one postcondition error, on
  `Valid()`'s `forall o :: o in Obs ==> o.cache == value && o.subject == this` (R5). Or give the
  loop the field frame ``modifies Obs`cache, Obs`notified`` instead.
- **The done part needs the untouched part.** Without the untouched-part invariant, the done-part
  invariant "could not be proved to be maintained by the loop": nothing says `list[i].notified`
  still has its starting value when the pass bumps it (R6).
- **`old` in a loop invariant is the method's start,** not the start of the pass. That is why
  `old(list[k].notified)` works in both parts.
- **Distinctness is what makes "exactly once" true.** `Valid()` forbids duplicates in `list`; in a
  scratch copy of the solution with that conjunct deleted, the untouched-part invariant cannot be
  maintained. `Register`'s `requires o !in Obs` keeps the list duplicate-free: without it, one
  postcondition error, on the no-duplicates conjunct.
- **`Obs` is not owned.** Nothing stops a client from registering one observer with two subjects.
  In a scratch copy of the frozen `Client`, adding `s.Register(a);` right after `s.Register(c);`
  gives "a precondition for this call could not be proved" at `b.SetValue(5);`, on `b`'s
  `Valid()` (`a` now points back to `s`). The verifier stays sound; the client simply loses `b`.
- **Register may not touch `o.notified`.** Its frame names only `` o`cache `` and `` o`subject ``;
  writing `o.notified` gives "assignment might update an object not in the enclosing context's
  modifies clause".
- **Every conjunct of `Valid()` is a goal at the end of every method.** The "this proposition could
  not be proved" location names the conjunct that fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| no observers yet | `list := []; Obs := {};` | R3 |
| make a new member satisfy the invariant | write its fields too, in any order (`Valid()` is checked at exit) | R1 |
| write an object without disturbing an invariant | it must not be in the set the invariant reads (`o !in Obs`) | R2 |
| keep a sequence and its set in step | `list := list + [o]; Obs := Obs + {o};` | R3 |
| keep `this`'s fields across a loop | `modifies Obs` on the loop | R4 |
| keep a field the loop never writes | `invariant forall o :: o in Obs ==> o.f == …`, or a field frame ``modifies Obs`g`` on the loop | R5 |
| a per-element update | done part `old(..) + 1`, untouched part `== old(..)`, distinct elements | R6 |
| let a client know which objects an invariant covers | `ensures Obs == old(Obs) + {o}` (frozen here) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
