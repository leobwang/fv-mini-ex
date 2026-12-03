# M044 · Growable stack: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the class or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, constructors, methods, `requires`/`ensures`, `modifies`,
`old(e)`, `fresh(o)`, arrays, sequences and slices `s[..k]`. **New here:** the dynamic-frames
shape (a ghost footprint `Repr` and an invariant `Valid()` that reads only `this, Repr`), ghost
fields as the abstract state, growing `Repr` by a fresh object, and the forall statement.

**Terms.** The **footprint** `Repr` is a ghost `set<object>` holding the object itself and every
object it owns (here its array). The **abstract state** `Contents` is a ghost sequence: what a
client reasons about. `Valid()` is the class invariant that ties the two to the concrete fields
`data` and `size`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M044` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" on one conjunct of `Valid()`) | at the end of the method, that conjunct of the invariant is false or unknown | the assignment that re-establishes it: a ghost update (R2), a `Repr` update (R1, R3), or the copy (R4) |
| index out of range | `data[size]` with `size` not known to be below `data.Length` | grow the array first, and point `data` at the new one |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| assignment might update an array element not in the enclosing context's modifies clause | the method writes an array that is not in `Repr` (and not fresh) | write only `this`, objects in `Repr` (known from `Valid()`), or objects made with `new` in this method |

---

## Part 1 · `Valid` and the constructor

Statement (frozen): `Valid()` says `this` and `data` are in `Repr`, `0 < data.Length`,
`size <= data.Length`, and `Contents == data[..size]`. The hole is the constructor: it must make
`Valid()` true, with `fresh(Repr)` and `Contents == []`.

**R1 · `Repr := {this, a};` in a constructor** changes the **context** for the constructor's
`ensures`. A ghost field starts with no known value, so the constructor must set `Repr`. `this`
(the new object) and every array made with `new` are fresh, so `fresh(Repr)` holds, and the
invariant's `this in Repr && a in Repr` hold. Ghost fields are assigned like any other field and
are erased at run time. Placeholders: class `R1_Pair` with two arrays `a`, `b` and invariant `Inv()`.

| Experiment | Verifier |
|---|---|
| off R1 `Repr := {this, a, b};` | ✗ postcondition `this in Repr` · ✗ postcondition `a in Repr` · ✗ postcondition `b in Repr` · ✗ postcondition `ensures Inv() && fresh(Repr)` |
| probe `Repr := {this, a};` | ✗ postcondition `b in Repr` |

The probe leaves `b` out of the footprint: every owned object must be in `Repr`, or the invariant
(which reads `b` only through `Repr`) fails.

## Part 2 · `Push`

Statement: add `x` on top; when `data` is full, move to an array twice as long first. Afterwards
`Valid()`, `fresh(Repr - old(Repr))`, and `Contents == old(Contents) + [x]`.

### The ghost model

**R2 · a ghost update** (`Items := Items[..k];`, `Items := Items[i := v];`, `Items := Items + [x];`)
changes the **context**: the ghost model now describes the new concrete state. The verifier never
updates a ghost field by itself. In the guide the abstraction is `Items == a[..n]`, as in the
exercise: the first `n` slots of `a` are the model. After changing `n` or a slot, the matching ghost
update keeps it, and the verifier compares the two sequences by itself. Placeholders: class
`R2_Tape` with `a: array<int>`, `n: nat`, ghost `Items`.

| Experiment | Verifier |
|---|---|
| probe `assert Items == a[..n];` | ✗ unknown |
| off R2 `Items := Items[..k];` | ✗ postcondition `ensures Inv() && Items == old(Items)[..k]` |
| probe `assert Items[0] == a[0];` | ✗ unknown |
| off R2 `Items := Items[0 := v];` | ✗ postcondition `ensures Inv() && Items == old(Items)[0 := v]` |

The two probes stand before their ghost updates: right after the concrete change, the model and
the array disagree. Push's ghost update has the shape `Contents := Contents + [x];`, Pop's
`Contents := Contents[..size];`.

### Swapping in a bigger array

**R3 · `Repr := Repr + {c};`** after `a := c;` with `c` fresh changes the **context**, and
`ensures fresh(Repr - old(Repr))` changes the **goal list**. When a method replaces an owned array
by a new one, the new array must join `Repr`, or the invariant's `a in Repr` fails. A caller knows
that only objects in `Repr` can change (`modifies Repr`). `fresh(Repr - old(Repr))` promises that
everything that joined `Repr` is new, so it is none of the caller's other objects. Adding an object
that already existed breaks that promise. Writing `c`'s elements needs no `modifies`: `c` is
fresh. The old array may stay in `Repr`; nothing reads it any more. Placeholders: class `R3_Slot`
with a one-element array `a` and ghost `Val == a[0]`; `stranger` is an array the caller owns.

| Experiment | Verifier |
|---|---|
| off R3 `Repr := Repr + {c};` | ✗ postcondition `a in Repr` |
| probe `Repr := Repr + {stranger};` | ✗ postcondition `ensures Inv() && fresh(Repr - old(Repr)) && Val == old(Val)` |
| probe `assert old(a) in Repr;` | ✓ known |

### Copying without a loop

**R4 · `forall i | 0 <= i < n { b[i] := e; }`** (a forall *statement*) changes the **context**: it
does every assignment at once, and afterwards the verifier knows `b[i] == e` for every `i` in the
range, and that the other elements of `b` kept their values. It needs no loop and no invariant. The
right-hand sides read the state from before the statement. Pointwise facts are enough for sequence
equalities: the verifier then proves `b[1..] == a[..]` by itself. A new `int` array's elements have
no known value. Placeholders: `a: array<int>`, a fresh `b` one slot longer.

| Experiment | Verifier |
|---|---|
| off R4 `forall k \| 0 <= k < a.Length { b[k + 1] := a[k]; }` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> b[k + 1] == a[k]` |
| probe `assert b[1..] == a[..];` | ✓ known |
| probe `assert b[0] == 0;` | ✗ unknown |

### Worked combination

**W1 · R1 + R4 + R3 + R2:** a row of numbers that grows at the front. Its model is the whole array,
`Vals == buf[..]`, so every `Prepend` needs a longer array. The constructor sets the ghost fields
(R1). `Prepend` allocates `nb`, writes `x` into slot 0, copies the old elements one slot to the
right with a forall statement (R4), swaps `nb` in and adds it to `Repr` (R3), then updates the
model (R2).

| Experiment | Verifier |
|---|---|
| off W1 `Repr := {this, buf};` | ✗ postcondition `this in Repr` · ✗ postcondition `buf in Repr` · ✗ postcondition `ensures Inv() && fresh(Repr) && Vals == []` |
| off W1 `forall i \| 0 <= i < buf.Length { nb[i + 1] := buf[i]; }` | ✗ postcondition `Vals == buf[..]` |
| probe `assert nb[1..] == buf[..];` | ✓ known |
| off W1 `Repr := Repr + {nb};` | ✗ postcondition `buf in Repr` |
| off W1 `Vals := [x] + Vals;` | ✗ postcondition `Vals == buf[..]` |

Push's grow branch has the same three moves (allocate, forall copy, swap in and add to `Repr`), without
the shift; its ghost update comes after the write, as in step 3 of its SKELETON.

## Part 3 · `Pop`

Statement: remove and return the top element. It allocates nothing, so `Repr` is unchanged and
`fresh(Repr - old(Repr))` holds (the difference is empty). The only construct is the ghost update
(R2): after `size := size - 1`, `Contents` keeps its first `size` elements, as in `R2_Tape.Truncate`.

## Traps

- **Every conjunct of `Valid()` is a goal at the end of every method.** A missing ghost update, a
  missing `Repr` update and a missing copy all give the same message, "a postcondition could not
  be proved on this return path"; the "this proposition could not be proved" location names the
  conjunct.
- **Ghost fields are never updated for you** (R2). Change `size` or `data` and forget `Contents`, and
  `Contents == data[..size]` fails.
- **`0 < data.Length` is what makes doubling grow.** `2 * 0 == 0`: without it, the grown array could
  still be full, and `data[size] := x` is "index out of range".
- **Point `data` at the new array.** Copying into `nd` and adding it to `Repr` without `data := nd`
  leaves `data` full: "index out of range" at the write.
- **Only fresh objects may join `Repr`** (R3). That is what `fresh(Repr - old(Repr))` checks, and what
  lets the frozen `Client` keep using `s` after every call.
- **`new int[n]` gives elements with no known value.** Every slot the model covers must be written
  (by the copy or the push) before the invariant can hold.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| set the footprint in a constructor | `Repr := {this, data};` | R1 |
| keep the model in step with the array | `Contents := Contents + [x];` / `Contents := Contents[..size];` | R2 |
| replace an owned array by a new one | `data := nd; Repr := Repr + {nd};` (nd from `new`) | R3 |
| promise that only new objects joined the footprint | `ensures fresh(Repr - old(Repr))` | R3 |
| copy many elements without a loop | `forall i \| 0 <= i < n { nd[i] := data[i]; }` | R4 |
| a slice equality from pointwise facts | nothing: the verifier proves `b[1..] == a[..]` by itself | R4 |
| grow, copy, swap in, update the model | allocate, forall copy, `Repr` update, ghost update | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
