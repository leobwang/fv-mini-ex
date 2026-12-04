# M045 · Snapshot keeps its own frame: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the class or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, constructors, methods, `requires`/`ensures`, `modifies`,
`old(e)`, `fresh(o)`, arrays, sequences and slices `s[..k]`; and M044's dynamic-frames shape: a
ghost footprint `Repr`, an invariant `Valid()` that reads only `this, Repr`, ghost updates.
**New here:** arrays with an initializer, what a constructor's `fresh(Repr)` gives its callers,
writing the fields of an object made in the method, a deep copy, and why a mutator's
`fresh(Repr - old(Repr))` keeps two objects apart in a client.

**Terms.** The **footprint** `Repr` is a ghost `set<object>` holding the object itself and every
object it owns (here its array `data`). The **abstract state** `Contents` is a ghost sequence: what
a client reasons about. `Valid()` is the class invariant that ties both to `data`. `fresh(X)` (in a
method's `ensures`) means every object in `X` was allocated during the method, so it is none of the
objects the caller already had. `seq(n, f)` (a sequence comprehension) is the sequence
`[f(0), …, f(n-1)]`; `_ => 0` is the function that ignores its argument and returns 0, so
`seq(n, _ => 0)` is `n` zeros. A **deep copy** owns new copies of everything; a shallow copy
shares the original's array.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M045` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" on one conjunct of `Valid()`) | at the end of the method, that conjunct of the invariant is false or unknown | the assignment that re-establishes it: the initializer (R1), a `Repr` update (R2), the copy (R4) or a ghost update (R3) |
| the same, pointing at `fresh(s.Repr)` | the returned object's footprint contains an object that already existed | make a new object with the constructor and copy into it (R2); never share the original's array |
| assignment might update an array element not in the enclosing context's modifies clause | the method writes an array that is not in its `modifies` and not known to be new | write only objects made in this method, or whose footprint is known fresh (R3) |
| index out of range | the verifier does not know the index is below the array's length | a fact that gives the length; in `Snapshot`, `s.data.Length == data.Length` follows from the constructor's `Contents == seq(n, _ => 0)` and `s.Valid()`'s `Contents == data[..]` |
| call might violate context's modifies clause | a called method may write an object the caller may not write (in the `Client`: one that is not new) | the callee's `fresh(Repr - old(Repr))` (R5) |
| in the first division of the constructor body (before 'new;'), 'this' can only be used to assign to its fields | the constructor reads a field of `this` (`data[..]`) before its `new;` line, even a field already set; with no `new;` line the whole body is the first division | write the value directly (`seq(n, _ => 0)`), read a local variable, or end the first division with `new;` and read after it |
| out-parameter 's', which is subject to definite-assignment rules, might be uninitialized at this return point | the method returns without assigning `s` | assign it, here with `new` |

---

## Part 1 · `Valid` and the constructor

Statement (frozen): `Valid()` says `this` and `data` are in `Repr` and `Contents == data[..]`. The
hole is the constructor `Buffer(n)`: it must make `Valid()` true, with `fresh(Repr)` and
`Contents == seq(n, _ => 0)`, the sequence of `n` zeros.

**R1 · `a := new int[n](_ => e);`** (an array with an initializer) changes the **context**: every
element is known to be `e`, so `a[..] == seq(n, _ => e)` holds. A plain `new int[n]` gives
elements with no known value (not 0). `seq(n, f)` is `[f(0), …, f(n-1)]`, so `seq(n, _ => e)` is
`n` copies of `e`: the matching ghost sequence, for a model that must equal the new array's
contents. Placeholders: `n: nat`, `e = 1`.

| Experiment | Verifier |
|---|---|
| probe `a := new int[n];` | ✗ postcondition `ensures fresh(a) && a[..] == seq(n, _ => 1)` |

The probe replaces the array by one without an initializer: its elements are unknown, so the
postcondition fails.

**R2 · `ensures fresh(Repr)` on a constructor** changes the **context** of every caller: after
`r := new C(..)`, the whole footprint `r.Repr` is new, so none of it is an object the caller
already had. That is what lets a method promise `fresh(r.Repr)` about an object it returns, and
what lets the caller write into `r`'s array (R3). Without it the caller knows only `fresh(r)` (the
object itself), not its array. The constructor earns `fresh(Repr)` by setting
`Repr := {this, cell};` with `cell` from `new`. Placeholders: class `R2_Box` with a one-slot array
`cell` and ghost `Val == cell[0]`; `o` is a box the caller already had.

| Experiment | Verifier |
|---|---|
| off R2 `ensures fresh(Repr)` | ✗ postcondition `ensures fresh(r.Repr)` |
| probe `r := o;` | ✗ postcondition `ensures fresh(r.Repr)` |

The probe returns the caller's own box instead of a new one: a "copy" that is the original fails
`fresh(r.Repr)`, as `s := this` fails in `Snapshot`.

## Part 2 · `Set`

Statement: write `v` at index `i`. Afterwards `Valid()`, `fresh(Repr - old(Repr))`, and
`Contents == old(Contents)[i := v]`. Set allocates nothing and keeps `Repr`, so
`fresh(Repr - old(Repr))` holds (the difference is empty). The only construct is the ghost update
after the write, as `Val := Val + 1;` after the write in `W1_Box.Bump` (Part 3): the verifier never
updates `Contents` by itself, and `Contents == data[..]` fails without it.

## Part 3 · `Snapshot`

Statement: return a new buffer `s` with `s.Valid()`, `fresh(s.Repr)` and `s.Contents == Contents`.
Snapshot has no `modifies` clause, so it may write only objects it allocates.

The copy's writes `s.data[k]` for `k < data.Length` need `s.data.Length == data.Length`. No line
says it, but it follows: after `s := new Buffer(data.Length);` the constructor gives
`s.Contents == seq(data.Length, _ => 0)`, and `s.Valid()` gives `s.Contents == s.data[..]`, so the
two sequences, and hence the array and `data`, have the same length. In a scratch copy of the
solution, `assert s.data.Length == data.Length;` right after the constructor call verifies, so no
extra assert is needed.

### Writing a new object's fields

**R3 · writing the fields of an object made in this method** (`c.cell[0] := 7;`, `c.Val := 7;`)
changes the **context** and needs no `modifies` clause: `c` is fresh, and `c.cell` is fresh too,
because `c.Inv()` puts it in `c.Repr` and the constructor promises `fresh(c.Repr)` (R2). Ghost
fields of `c` are written the same way, and the verifier never updates them by itself. A write to
an object the method was given is rejected unless the method's `modifies` names it.
Placeholders: class `R3_Box` like `R2_Box`; `o` is a box the caller gave.

| Experiment | Verifier |
|---|---|
| probe `assert fresh(c.cell);` | ✓ known |
| probe `o.cell[0] := 7;` | ✗ unknown |
| off R3 `c.cell[0] := 7;` | ✗ postcondition `Val == cell[0]` |
| probe `assert c.Inv();` | ✗ unknown |
| off R3 `c.Val := 7;` | ✗ postcondition `Val == cell[0]` |

The probe `o.cell[0] := 7;` fails with "assignment might update an array element not in the
enclosing context's modifies clause": `o` is the caller's box and `R3_seven` has no `modifies`.
The probe `assert c.Inv();` stands between the two writes: after the slot changes and before the
ghost update, the box's invariant is broken. That is fine inside a method; it must hold again at
the end.

### Copying a whole array

**R4 · `forall k | 0 <= k < n { b[k] := a[k]; }`** (a forall *statement*) changes the
**context**: all the writes happen at once, and afterwards `b[k] == a[k]` is known for every `k` in
the range. No loop and no invariant. `b` is fresh, so `a` is unchanged. Placeholders:
`a: array<int>`, a fresh `b` of the same length.

| Experiment | Verifier |
|---|---|
| off R4 `forall k \| 0 <= k < a.Length { b[k] := a[k]; }` | ✗ postcondition `ensures fresh(b) && b[..] == a[..]` |
| probe `assert a[..] == old(a[..]);` | ✓ known |

In `Snapshot` the target is `s.data`, the array of the object you just made, which is writable by
R3.

### Why the frozen Client keeps its snapshot

**R5 · `ensures fresh(Repr - old(Repr))` on a mutator** changes the **context** of its callers:
every object that joined the footprint is new. So if `b`'s and `s`'s footprints were disjoint before
`b.Grow()`, they still are after it, and the caller may call `b.Grow()` again knowing `s` is out of
reach. Without it the footprint could have swallowed `s`'s objects. One call alone never reaches
`s`, because a call's `modifies` clause is read before the call; the second call is the danger.
Placeholders: class `R5_Box`
whose `Grow` swaps in a new array and adds it to `Repr`; `b`, `s` two boxes with disjoint
footprints (`b.Repr !! s.Repr`).

| Experiment | Verifier |
|---|---|
| off R5 `ensures fresh(Repr - old(Repr))` | ✗ postcondition `ensures b.Repr !! s.Repr` |
| probe `b.Grow(); assert s.Inv() && s.Val == old(s.Val);` | ✓ known |

The probe calls `b.Grow()` a second time and asks whether `s` is untouched: with R5 it is. Now
uncomment the probe with R5 off as well: the second call gives "call might violate context's
modifies clause" (`b.Repr` may now hold objects `R5_keep` may not write), the `assert` fails
("assertion might not hold" on `s.Inv()` and on `s.Val == old(s.Val)`), and the `!!` postcondition
fails as before.

The frozen `Client` uses both halves. `fresh(s.Repr)` from `Snapshot` makes `s`'s footprint disjoint
from `b`'s, and `Set`'s `fresh(Repr - old(Repr))` keeps it disjoint after each write, so `s.Valid()`
and `s.Contents` survive both writes to `b`. In a scratch copy of the solution, deleting
`fresh(Repr - old(Repr))` from `Set`'s `ensures` gives "call might violate context's modifies
clause" at `b.Set(1, 7);` and at `b.Set(0, 9);`, and "assertion might not hold" on
`s.Valid() && s.Contents == [5, 0, 0]`. Both promises are frozen; your job is to make `Snapshot`
keep the first one, by a deep copy.

### Worked combination

**W1 · R2 + R5:** a box with a mutator `Bump`, then a client with two boxes. `Bump` writes the
slot, then the ghost update; `Repr` does not change, so `fresh(Repr - old(Repr))` holds. The client
makes `b` and `s` with the constructor, so both footprints are fresh and hence disjoint (R2), bumps
`b` twice, and `s` keeps its value (R5).

| Experiment | Verifier |
|---|---|
| off W1 `Val := Val + 1;` | ✗ postcondition `Val == cell[0]` |
| probe `assert s.Inv() && s.Val == 1 && b.Val == 3;` | ✓ known |

The frozen `Client` is this client with `Set` for `Bump`, except that `s` comes from `Snapshot`, so
`Snapshot` has to promise the fresh footprint that the constructor promises here.

## Traps

- **`new int[n]` does not give zeros.** Its elements have no known value; the constructor needs
  `new int[n](_ => 0)` (R1), or `Contents == data[..]` fails.
- **Before `new;`, a constructor may only assign the fields of `this`, never read them.** The body
  up to a `new;` line (the whole body, if it has none) is the *first division*. `Contents := data[..];`
  there is rejected before verification ("in the first division of the constructor body (before
  'new;'), 'this' can only be used to assign to its fields"), even when every field is already set.
  Write `seq(n, _ => 0)`, allocate into a local variable first and read that, or set `data` and
  `Repr`, then a line `new;`, then `Contents := data[..];` (after `new;` the object exists and
  `this` may be read).
- **A shallow copy fails `fresh(s.Repr)`.** `s.data := data;` (with `data` added to `s.Repr`), or
  `s := this`, gives "a postcondition could not be proved on this return path" on `fresh(s.Repr)`.
  If it were allowed, the `Client`'s writes to `b` would change `s`.
- **Copy with a forall statement, not a `for` loop.** A `for` loop that writes `s.data` forgets, at
  its head, what it knew about the fields of `s` (the loop may write any object made in the method):
  without invariants it gives five errors. At `s.data[k] := data[k]`: "assignment might update an
  array element not in the enclosing context's modifies clause" and "index out of range" (with
  `s.data` forgotten, so is its length). At the return: three postcondition errors, on `s.Valid()`'s
  `this in Repr` and `data in Repr`, and on `fresh(s.Repr)`. The forall statement has no loop head
  (R4).
- **Ghost fields are never updated for you,** on `this` or on `s` (R3). Forgetting
  `s.Contents := Contents;` fails `Contents == data[..]` inside `s.Valid()`.
- **Every conjunct of `Valid()` is a goal at the end of every method.** The "this proposition could
  not be proved" location names the conjunct that fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an array of n zeros | `data := new int[n](_ => 0);` | R1 |
| the ghost sequence of n zeros | `seq(n, _ => 0)` | R1 |
| set the footprint in a constructor | `Repr := {this, data};` (gives `fresh(Repr)`) | R2 |
| a new object whose footprint is fresh | `s := new Buffer(k);` (the constructor's `fresh(Repr)`) | R2 |
| write a new object's array or ghost field | `s.data[k] := …;` / `s.Contents := …;`, no `modifies` needed | R3 |
| copy a whole array without a loop | `forall k \| 0 <= k < a.Length { b[k] := a[k]; }` | R4 |
| keep two objects apart across a mutator | the mutator's `ensures fresh(Repr - old(Repr))` | R5 |
| keep the model in step after a write | `Contents := Contents[i := v];` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
