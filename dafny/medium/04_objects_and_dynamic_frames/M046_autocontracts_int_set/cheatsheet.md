# M046 · Array-backed set with autocontracts: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the class or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, constructors, methods, `requires`/`ensures`, `modifies`,
`old(e)`, `fresh(o)`, arrays, `while` loops with invariants, forall statements; and M044/M045's
dynamic-frames shape: a ghost footprint `Repr`, an invariant `Valid()` that reads `this, Repr`,
the standard contracts, ghost updates, growing an array by copying into a new one.
**New here:** `{:autocontracts}` (what it writes for you, and when its `Repr` update runs),
designing `Valid()` yourself, a set comprehension over an array prefix, and the step that carries
such a comprehension across an array write.

**Terms.** The **footprint** `Repr` is a ghost `set<object?>` holding the object and every object it
owns (here the array `data`). The **abstract state** `Contents` is a ghost `set<int>`: what a
client reasons about. `Valid()` is the class invariant that ties `Contents` to `data` and `size`;
here you write its body. **`{:autocontracts}`** is a class attribute: Dafny declares `Repr` and
writes M044's frame contracts and `Repr` updates for every member (R1). A **query** is a method
that assigns only local variables and its out-parameters; autocontracts gives it only
`requires Valid()`. A **set comprehension** `(set i | 0 <= i < n :: a[i])` is the set of the
values `a[0], …, a[n-1]`; a **witness** for `y` in it is an index `t` with `a[t] == y`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M046` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, reported at the method's name (`method Add(x: int)`, `constructor ()`), related location "this proposition could not be proved" on a line of your `Valid()` body | a contract autocontracts wrote (`ensures Valid()`) fails: it has no source line of its own, so Dafny points at the member's name and at the conjunct of `Valid()` that is false or unknown | the assignment that re-establishes that conjunct: a ghost update (R1), the bridge after a write (R4), the copy when growing |
| the same, with the related location on one of your own `ensures` | at that return, what the verifier knows does not imply that `ensures` | the loop invariant (R5) or step that supplies it |
| index out of range, inside `Valid()` | a conjunct reads `data[i]` before anything bounds `i` | put `size <= data.Length &&` first (R3) |
| index out of range, in a method | the index is not known to be below the array's length | Valid's bound (R3), or grow first (in `Add`) |
| a precondition for this call could not be proved, related location `ghost predicate Valid()` | a method of the class was called where `Valid()` is false, typically after a field swap or a write in a mutator, before the generated `Repr` update at the end | move the call above the first assignment that changes what `Valid()` reads (R2) |
| a postcondition could not be proved on this return path, reported at the `{` of `StoredInData`, on one of its `ensures` | your `Valid()` does not imply that the elements are in `data`'s slots `0 .. size-1` | the bound and the comprehension in `Valid()` (R3) |
| a precondition for this call could not be proved, at `s.Add(i)` in `Client`, on a `requires` you added after `// END SPEC` | the frozen loop adds any number of elements; a capacity limit cannot be met | delete the `requires` and grow the array in `Add` |
| assertion might not hold | the asserted fact is not known there | in `Add`'s bridge: the forall copy is missing |
| out-parameter 'b', which is subject to definite-assignment rules, might be uninitialized at this return point | `Contains` returns without assigning `b` | assign it on every path |
| in the first division of the constructor body (before 'new;'), 'this' can only be used to assign to its fields | the constructor reads a field (`size`, `data`); autocontracts puts `new;` at the END of the body, so your whole body is the first division | write the value directly (`Contents := {};`) |
| first argument to && must be of type bool (instead got int) / arguments must have comparable types (got `set<int>` and `set<bool>`) | a set comprehension without parentheses swallowed the rest of the `&&` chain into its body | wrap it in parentheses (R3) |

---

## Part 1 · `Valid`

Statement: you write the body of `Valid()`. Autocontracts adds `reads this, Repr`,
`ensures Valid() ==> this in Repr` and the conjuncts `this in Repr && null !in Repr && data in Repr`
in front of it. Your body must say what `data` and `size` mean, so that `Contains` can answer from
the array and `Add` can keep it true. The frozen lemma `StoredInData(t)` checks this: from
`t.Valid()` alone, with an empty body, it proves `t.size <= t.data.Length` and that `y` is in
`t.Contents` exactly when some slot `i < t.size` holds `y`. With the two conjuncts of the
SKELETON it needs no step (membership in a comprehension is that `exists`). A `Valid()` that keeps
the elements anywhere else fails it.

### What autocontracts writes

**R1 · `class {:autocontracts} C`** changes the **goal list** of every member and the **context** of
every caller. Dafny declares `ghost var Repr: set<object?>` and writes M044's contracts:

| Member | What autocontracts adds |
|---|---|
| `ghost predicate Valid()` | `reads this, Repr`, `ensures Valid() ==> this in Repr`, and `this in Repr && null !in Repr && f in Repr` (one conjunct per array or object field `f`) in front of your body |
| constructor | `ensures Valid() && fresh(Repr)`; at the end of the body a `new;` line, then `Repr := {this}` plus each array field |
| a method that writes fields | `requires Valid()`, `modifies Repr`, `ensures Valid() && fresh(Repr - old(Repr))`; at the end of the body, each array field not yet in `Repr` is added |
| a query (assigns only locals and out-parameters) | `requires Valid()` |
| another function or predicate of the class | `requires Valid()`, `reads Repr` |

It never updates your own ghost fields (`Val` here, `Contents` in the exercise). It works only for an
invariant named exactly `Valid()`. Placeholders: class `R1_Box` with a one-slot array `cell` and
ghost `Val == cell[0]`; `b`, `s` two boxes.

| Experiment | Verifier |
|---|---|
| probe `assert this in Repr && cell in Repr;` | ✓ known |
| off R1 `Val := Val + 1;` | ✗ postcondition `Val == cell[0]` |
| probe `assert b.Repr !! s.Repr;` | ✓ known |
| probe `assert s.Valid() && s.Val == 1 && b.Val == 3;` | ✓ known |

The first probe stands at the top of `Bump`, which declares no `requires`: it holds because of the
generated `requires Valid()`. With R1 off, the error is reported at `method Bump()` (the generated
`ensures Valid()`), with the related location on `Val == cell[0]`; `ensures Val == old(Val) + 1` is
not reported, because the failed `Valid()` is assumed afterwards and implies it. The client probes
are M045's W1 client, with no contract written by hand: the constructors' `fresh(Repr)` makes the
footprints disjoint, and `Bump`'s `fresh(Repr - old(Repr))` keeps them so.

### A set comprehension over the used slots

**R3 · `(set i | 0 <= i < n :: a[i])`** (a set comprehension over an array prefix) changes the
**context**: `y` is a member exactly when `y == a[i]` for some `i` in the range. Proving `y in S`
needs a term `a[t]` with `a[t] == y` already in the proof (the witness): a `forall` fact about all
cells is not enough. Every `a[i]` it reads must be in range, so a bound such as `n <= a.Length` must
come before it in the same `&&` chain. Inside a longer `&&` chain the comprehension needs
parentheses; its body otherwise runs to the end of the chain. Placeholders: `a: array<int>`,
`n: nat`, `S: set<int>`; in `R3_members` both cells of `a` hold 7.

| Experiment | Verifier |
|---|---|
| off R3 `n <= a.Length &&` | ✗ index `S == (set i \| 0 <= i < n :: a[i])` |
| probe `assert a[1] in S;` | ✓ known |
| probe `assert 7 in S;` | ✗ unknown |
| probe `assert a[0] == 7 && 7 in S;` | ✓ known |
| probe `assert 8 !in S;` | ✓ known |

`7 in S` is true but unknown: the `requires` says every cell holds 7, yet no term `a[t]` is in the
proof. Mentioning `a[0]` supplies the witness. Non-membership needs no witness: every member is some
`a[i]` with `i < 2`, and each is 7. In `Valid()`, step 1 is this bound with `size` and `data`, and
step 2 the comprehension with `Contents` for `S`.

## Part 2 · the constructor

Statement: `ensures Contents == {}`; autocontracts adds `Valid() && fresh(Repr)`, a `new;` line and
`Repr := {this, data}` at the end. Allocate `data` (any length; no initializer, since no slot is in
use), set `size := 0` and `Contents := {}`. The comprehension over no slots is `{}` with no step.
Your whole body comes before the generated `new;`, so it may assign the fields of `this` but never
read them (M045's trap, now with the `new;` out of sight).

## Part 3 · `Contains`

Statement: return `b` with `b <==> x in Contents`. Contains assigns only locals and `b`, so
autocontracts treats it as a query and adds only `requires Valid()`. Every read `data[k]` with
`k < size` is in range with no step: `Valid()` gives `size <= data.Length`.

**R5 · a scan loop with `invariant forall k :: 0 <= k < i ==> a[k] != x`** changes the **goal list**:
after the loop (`i == n`) no cell of the prefix holds `x`, so `x` is not in the comprehension. A hit
returns early, and `x in S` follows with no step: `a[i]` is the witness (R3). Placeholders:
`a: array<int>`, `n: nat`, `S` the comprehension over `a[..n]`'s cells.

| Experiment | Verifier |
|---|---|
| off R5 `invariant forall k :: 0 <= k < i ==> a[k] != x` | ✗ postcondition `ensures b <==> x in S` |

The error is reported at `return false;`: without the invariant the verifier knows nothing about
the scanned cells after the loop.

## Part 4 · `Add`

Statement: `ensures Contents == old(Contents) + {x}`; autocontracts adds `requires Valid()`,
`modifies Repr`, `ensures Valid() && fresh(Repr - old(Repr))`, and adds `data` to `Repr` at the end
of the body.

After the grow branch, `size < data.Length` holds with no assert: if `data` was not full, from
`Valid()`'s `size <= data.Length` and `size != data.Length`; if it grew, the new array has
`2 * data.Length + 1 > size` slots.

### The generated `Repr` update runs at the end

**R2 · the generated `Repr` update at the end of a body** changes the **context**. When a method
points a field at a new array (`cell := c;`), you write no `Repr := Repr + {c};`: autocontracts adds
it, and since `c` is new, `fresh(Repr - old(Repr))` holds. But until the end of the body the new
array is not in `Repr`, so `Valid()` is false there, and a call that requires `Valid()` (any other
method of the class) fails. Make such a call before the swap `cell := c;` (allocating and filling
`c` changes nothing `Valid()` reads; a call there verifies). Placeholders: class `R2_Box` (as
`R1_Box`, with `cell.Length >= 1`), a query `Peek()`, and `Grow()`, which swaps in an array twice as
long.

| Experiment | Verifier |
|---|---|
| probe `var r0 := Peek();` | ✓ known |
| probe `assert cell in Repr;` | ✗ unknown |
| probe `var r1 := Peek();` | ✗ unknown |
| probe `assert b.Repr !! s.Repr && s.Valid() && s.Val == 1;` | ✓ known |

`var r0 := Peek();` stands at the top of `Grow`, where `Valid()` holds. The two probes after
`cell := c;` fail: the new `cell` is not in `Repr` yet, and the call gives "a precondition for this
call could not be proved" with the related location `ghost predicate Valid()`. The client probe
shows that two `Grow`s of `b` (each swapping in a new array) leave `s` untouched.

### The bridge after a write

**R4 · `assert forall i :: 0 <= i < n ==> a[i] == old(a[i]);`** (after writing `a[n]`) changes the
**context**. Dafny uses a comprehension's membership fact only at terms `a[i]` read in the current
heap. After a write, the old set is about the cells before the write, and the verifier does not
connect the two sets by itself, even though only one cell changed. This assert mentions every used
cell in both heaps and equates them; afterwards the new comprehension is the old one plus the
written value. Placeholders: `a: array<int>`, `n < a.Length`, `S` the comprehension over the first
`n` cells, `x` the value written at `n`.

| Experiment | Verifier |
|---|---|
| probe `assert a[n] == x;` | ✓ known |
| off R4 `assert forall i :: 0 <= i < n ==> a[i] == old(a[i]);` | ✗ postcondition `ensures R3_Holds(a, n + 1, S + {x})` |

The probe shows the write itself is known; what is missing is the link between the two sets. In
`Add` the bridge reads `data[i] == old(data[i])` with `size` for `n`. After a grow, `data` is the
new array and `old(data[i])` reads the old one: the forall copy gave the new array's slot `k` the
old array's value, so the bridge holds there too.

### Worked combination

**W1 · R1 + R2 + R3:** a row of lamps, where `Lit` is the set of the indices of the lamps that are
on: `Lit == (set i | 0 <= i < lamp.Length && lamp[i] == 1)`, a comprehension that filters indices.
`Light(k)` grows the array when `k` is past its end (copy, then swap the field, no `Repr` update),
writes 1 into lamp `k`, then updates `Lit`. The client makes two rows and interleaves calls.

| Experiment | Verifier |
|---|---|
| off W1 `forall i \| 0 <= i < lamp.Length { c[i] := lamp[i]; }` | ✗ postcondition `Lit == (set i \| 0 <= i < lamp.Length && lamp[i] == 1)` |
| off W1 `lamp := c;` | ✗ index `lamp[k] := 1;` |
| off W1 `Lit := Lit + {k};` | ✗ postcondition `Lit == (set i \| 0 <= i < lamp.Length && lamp[i] == 1)` |
| probe `assert b.Valid() && b.Lit == {1, 5};` | ✓ known |
| probe `assert s.Valid() && s.Lit == {0};` | ✓ known |

Both postcondition errors are reported at `method Light(k: nat)`, a generated `ensures Valid()`.
W1 needs no R4 bridge: membership of an index `i` reads `lamp[i]` directly, and the array-write
facts answer it. The exercise's `Contents` is a set of values, which needs an index as witness
(R3), so `Add` needs the bridge.

## Traps

- **The invariant must be named `Valid()`.** Autocontracts looks for that name. With another name
  (`Inv()`) it generates its own `Valid()` holding only the footprint conjuncts, and the methods
  require that one: nothing requires yours, so a write `cell[0]` in a method gives "index out of
  range".
- **Do not expect autocontracts to update `Contents`.** It maintains `Repr` only. Forgetting
  `Contents := Contents + {x};` fails `Valid()`'s `Contents` line, reported at `method Add(x: int)`.
- **The bound comes first in `Valid()`.** Without `size <= data.Length` before the comprehension:
  "index out of range" at `data[i]` in `Valid()`, and at every read of `data` in your methods.
- **Parenthesise the comprehension.** `Contents == set i | 0 <= i < size :: data[i] && …` parses the
  rest of the chain as part of the comprehension's body and is rejected before verification. As the
  very last conjunct it happens to parse; write the parentheses anyway.
- **A comprehension over array cells does not survive a write by itself** (R4), even when the write
  is past every used slot. Assert the used cells unchanged after the write.
- **Call `Contains` from `Add` only above the first assignment that changes what `Valid()` reads.**
  After `data := nd` the new array is not in `Repr` until the generated update at the end; after
  `data[size] := x` (or `size := size + 1`) the comprehension is not yet re-established. Either way:
  "a precondition for this call could not be proved". Allocating and filling `nd` breaks nothing: a
  call after the forall copy, before `data := nd`, verifies.
- **No `Repr` updates needed.** Writing `Repr := Repr + {nd};` yourself also verifies; it is
  redundant. The same goes for writing `this in Repr && data in Repr &&` in `Valid()`'s body.
- **A one-line `Contains` also verifies:** `b := x in data[..size];` (a slice copy) or
  `b := exists k | 0 <= k < size :: data[k] == x;` (Dafny compiles a bounded quantifier into a
  loop). Both skip the R5 lesson; the GOAL asks for the scan, so write the loop.
- **Store the elements in `data`.** A `Valid()` that ties `Contents` to some other field (a
  compiled `set<int>` next to `data`) fails the frozen `StoredInData` twice, once per `ensures`.
- **No fixed capacity, no added contracts.** Dafny checks only the text between `// BEGIN SPEC` and
  `// END SPEC`, so you could add `requires size < data.Length` to `Add` after its `// END SPEC`.
  The frozen `Client` loop adds `n` elements for an arbitrary `n`, so any such limit fails at its
  `s.Add(i)`: grow the array instead. Add no clauses between `// END SPEC` and a body's `{`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| frame contracts and `Repr` written for you | `class {:autocontracts} C { … ghost predicate Valid() { … } … }` | R1 |
| keep your ghost model in step | `Contents := Contents + {x};` (autocontracts never does) | R1 |
| swap in a grown array | `data := nd;` with no `Repr` update | R2 |
| call another method from a mutator | above the first assignment that changes what `Valid()` reads | R2 |
| the values in slots `0 .. n-1` | `(set i \| 0 <= i < n :: a[i])` | R3 |
| make the comprehension's reads safe | `n <= a.Length &&` before it | R3 |
| prove `y in` the comprehension | mention a witness cell: `assert a[t] == y;` | R3 |
| carry the comprehension across a write | `assert forall i :: 0 <= i < n ==> a[i] == old(a[i]);` | R4 |
| "x is in no scanned slot" | `invariant forall k :: 0 <= k < i ==> a[k] != x` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
