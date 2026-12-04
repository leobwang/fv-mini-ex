# H061 · Block allocator: one spec, two implementations: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the module or lemma marked **Rn**
there (R1's step is in `SwitchSpec`, R3's in `BoolSwitch`). Toggle its step and watch the same
errors appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** E102 (an interface as an `abstract module`, `refines`, bodiless functions, the
abstraction function), M108 (an `Inv` the implementation designs, recursion in a helper over the
concrete type, an induction lemma on a sequence, a lemma call inside a function body) and Dafny
basics: methods with several results, `for` loops with invariants, sets, sequences.
**New here:** two refinements of one interface, a bodiless **method** refined by a body, a
generic method written once inside the abstract module, facts about the sizes of sets, bit
operations on a `bv16` lifted to a set of positions, and an induction showing that a recursive
count is the size of a set.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H061` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, at a body in `Bitmap` or `FreeList` (+ related location: an `ensures` in `AllocatorSpec`) | that body does not meet the contract it inherited | fix the body, or supply the fact it needs (a lemma call, an invariant) |
| a postcondition could not be proved on this return path, at a `return` in `AllocPair` | the contracts of `Alloc` and `FreeCount`, as called, do not give that `ensures` | a missing call, or a missing size fact (R2) |
| value does not satisfy the subset constraints of 'nat' | an `int` result of `Alloc` goes into `x: nat` or `y: nat`, and nothing shows it is not `-1` | show that a block was free: `FreeCount` first, then the size fact before the second `Alloc` |
| a precondition for this call could not be proved (related location: a lemma's `requires`) | a lemma is called where its `requires` is not known | establish it first (in `AllocPair`: the `FreeCount` test) |
| cannot prove termination; try supplying a decreases clause | a recursive lemma goes up (`i + 1`), so the default measure does not shrink (R5) | `decreases 16 - i` on the lemma |
| Verification out of resource (Bitmap.Alloc, Bitmap.Release, Bitmap.SetBitFree, Bitmap.ClearBitFree) | the verifier gave up within `./check`'s 10 million resource units: a set equation about the bits of a `bv16`, asked directly (R4) | prove it per bit: a one-bit lemma, called in a forall statement, and call that set lemma |
| out-parameter 'ok', which is subject to definite-assignment rules, might be uninitialized at this return point | a method body that never assigns a result (an empty body) | assign every out-parameter, or end with `return …;` |
| there is a difference in name of out-parameter 0 ('b' versus 'a'') of method Alloc compared to corresponding method in the module it refines | a resolution error: the redeclared method renamed a result | keep `AllocatorSpec`'s names, `a'` and `r` included |
| a refining method is not allowed to add preconditions | a resolution error: a `requires` on a redeclared method | remove it: `Inv(a)` is already required |
| a method cannot be changed into a ghost method in a refining module: Alloc | a resolution error: `ghost method` or `lemma` where `AllocatorSpec` has `method` | keep plain `method` |
| Warning: This ensures clause is part of a bodyless method. Add the {:axiom} attribute … (related location: refining module) | a refining module left a method without a body; warnings fail `./check` | give the method its body |
| `./check`: banned for this problem: Axiom | an `@Axiom` attribute, which makes Dafny accept a lemma with no proof | prove the lemma |

---

## Part 1 · `AllocPair` (in `AllocatorSpec`)

Statement: `AllocatorSpec` is the interface of an allocator of the 16 blocks `0..15` of a small
disk. `type A` is how the allocator's state is stored, left open. `Free(a)` is the set of free
blocks (the **abstraction function**), `Inv(a)` an invariant. `Init()` has every block free.
`Alloc(a)` is a **method**: it returns a new state `a'` and a block `r`; `r == -1` only when no
block is free (then `a' == a`), otherwise `r` was free and is now taken. `Release(a, i)` frees a
taken block `i < 16`. `FreeCount(a)` is `|Free(a)|`, the number of elements of the set `Free(a)`.
`AllocPair(a)` takes two different blocks when at least two are free (`ok`), and otherwise
returns `a` unchanged. Its body is yours, and it lives inside `AllocatorSpec`.

### A method written once, in the interface

**R1 · a method with a body inside an abstract module** changes the **goal list** of the abstract
module: its body is verified there, once, against the contracts of the bodiless functions and
methods it calls (there are no bodies to see). Each call `var s1, w1 := Flip(s);` adds `Flip`'s
`ensures`, about `s`, `s1` and `w1`, to the context. Every refinement inherits the method already
proved, and an error in its body is reported once, in the abstract module. The step is the
`ensures` of `Flip` that `FlipTwice` relies on. Placeholders: `SwitchSpec` with `On(s)` (ghost
abstraction), `Off()`, `method Flip(s: S) returns (s': S, was: bool)`, and the generic
`FlipTwice(s)` (`ensures On(s2) == On(s)`).

| Experiment | Verifier |
|---|---|
| off R1 `ensures On(s') == !On(s)` | ✗ postcondition `ensures On(s2) == On(s)` |
| probe `assert On(s1) == !On(s);` | ✓ known |

In the exercise `AllocPair` is `FlipTwice`. `Free` is ghost, so compiled code cannot ask whether two
blocks are free; `FreeCount(a)` can, and its `ensures` says what it answers. Then two `Alloc`s.

### Sizes of sets

**R2 · `|F - {x}|`, `|A + {x}|`** change the **context** only when they are written: for `x in F`
the verifier knows `|F - {x}| == |F| - 1`, and for `x !in A` it knows `|A + {x}| == |A| + 1`. It
draws no further conclusion from a size unless the size is mentioned: that `F - {x}` is nonempty
when `|F| >= 2` needs the step `assert |F - {x}| >= 1;`. Placeholders: `F, A: set<int>`, `x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert \|F - {x}\| == \|F\| - 1;` | ✓ known |
| off R2 `assert \|F - {x}\| >= 1;` | ✗ postcondition `ensures F - {x} != {}` |
| probe `assert \|A + {x}\| == \|A\| + 1;` | ✓ known |

In the exercise this is the milestone `OneLeft(a, x)`, about `Free(a) - {x}`, called between
the two `Alloc`s: the second `Alloc` returns `-1` only if `Free(a1) == Free(a) - {r1}` is empty,
and `OneLeft(a, r1)` says it is not.

## Part 2 · `Init` (in `Bitmap`)

Statement: `Bitmap` stores one `bv16`, a 16-bit word. `1 << i` is the word with only bit `i`
set, `|` is bitwise or, `&` bitwise and, `!` bitwise not. `Used(b, i)`, bit `i` of `b` is 1, means
block `i` is taken, and `Free(a)` is the set of the `i < 16` with `!Used(a, i)` (given).
`FreeFrom(b, i)` is the same set restricted to `i .. 15`, and `CountFrom(b, i)` counts its
elements one bit at a time (given). `Inv` is `true`: every word is a valid bitmap. `FreeCount`
is given too: `CountSpec(a);` then `CountFrom(a, 0)`. `Init` is the word with every block free.
Nothing new to learn here.

## Part 3 · `Alloc` (in `Bitmap`)

Statement: find a free block, take it, and return the new word and the block; or return `-1` and
the word unchanged when every bit is 1.

### Refining a method

**R3 · a refining module giving a body to a bodiless method** changes the **goal list** of that
body: it must meet the method's inherited `ensures`, as a refined function's body does (E102). The
redeclaration repeats the whole signature, out-parameter names included (`s'`, `was`; in the
exercise `a'`, `r`), and adds no `requires`. Inside the refining module every body is visible.
Placeholders: `BoolSwitch` with `S = bool`, `On(s) = s`.

| Experiment | Verifier |
|---|---|
| probe `assert On(s) == s;` | ✓ known |
| off R3 `s' := !s';` | ✗ postcondition `ensures On(s') == !On(s)` |

The error is reported at `BoolSwitch`'s body, and its related location is the `ensures` in
`SwitchSpec`: the contract lives in the interface, the obligation in the implementation.

### From bits to a set of positions

**R4 · a one-bit lemma and a forall statement** change the **context**. A fact about one bit of a
bit-vector needs no proof steps: the verifier decides it bit by bit, so `R4_bit` has an empty
body. A fact about the **set** of positions (`Ones(b)`, the positions of `b`'s 1 bits) is
different: asked directly, the verifier works out the bits inside the set comprehension and runs
out of resources. The forall statement `forall j: nat | j < 8 { R4_bit(b, c, j); }` adds
"for every `j < 8`, `Bit(b ^ c, j) == (Bit(b, j) != Bit(c, j))`" (`^` is bitwise exclusive or), and
then the two sets agree element by element. Placeholders: `Bit(b, i)` (`(b >> i) & 1 == 1`, bit `i`
of `b` is 1), `Ones(b)`, `b, c: bv8`.

| Experiment | Verifier |
|---|---|
| off R4 `R4_bit(b, c, j);` | ✗ out of resource `lemma R4_xor(b: bv8, c: bv8)` |
| probe `assert Bit(b \| (1 << i), i);` | ✓ known |
| probe `assert !Bit(b & !(1 << i), i);` | ✓ known |

In the exercise the guide's byte becomes a `bv16`, and the one-bit fact is about
`Used(b | (1 << i), j)` (for `Release`, about `Used(b & !(1 << i), j)`). Asked directly, each set
equation runs out of the 10 million resource units `./check` allows: `Alloc` without the
`SetBitFree` call, `Release` without `ClearBitFree`, and either milestone with an empty body (or
with a forall statement whose body is empty, which also warns "Could not find a trigger"). Along
the R4 route the two set lemmas cost about 20 and 32 thousand units, the two one-bit lemmas about
460 thousand each (the verifier decides 16 bits), and `Alloc` about 57 thousand. A forall
statement with an `ensures` and an empty body in place of the one-bit lemma runs out too: the
one-bit fact must be a lemma of its own.

## Part 4 · `Release` (in `Bitmap`)

Statement: clear bit `i`. The set equation is R4 again, for `&` and `!` (the milestone
`ClearBitFree`), and the lemma is called inside the function body before the word (M108).
Nothing new to learn here.

## Part 5 · `CountSpec` (in `Bitmap`)

Statement: `CountSpec(b)` says `CountFrom(b, 0) == |Free(b)|`: the given bit-by-bit count is the
number of free blocks. `FreeCount`'s body is frozen as `CountSpec(a);` then `CountFrom(a, 0)`, so
this lemma is what makes the count right. (Why frozen: a compiled `FreeCount` could build the set
itself, since a set comprehension over `j < 16` with the non-ghost `Used` is compilable, and
return its size; that would satisfy `FreeCount(a) == |Free(a)|` without counting anything.)

### A count is the size of a set: induction

**R5 · a recursive lemma `ensures Count(i, n) == |S(i, n)|`** changes the **goal list** twice.
The induction goes up (`i + 1`), so the default measure (the parameters) does not shrink: the
step `decreases n - i` gives one that does. And the size of `S(i, n)` unfolds only after the set
is split into its first element and the rest: the step asserts the split (set extensionality),
and R2's `|A + {x}| == |A| + 1` does the rest, since `i` is not in the rest. The base case needs
nothing. Placeholders: `Mult3(i, n)` (the multiples of 3 in `i .. n - 1`), `Count3(i, n)` (their
count, a recursive function given with its own `decreases`), `Count3Size(i, n)` (the lemma).

| Experiment | Verifier |
|---|---|
| off R5 `decreases n - i` | ✗ termination `Count3Size(i + 1, n);` |
| off R5 `assert Mult3(i, n) == Mult3(i + 1, n) + (if i % 3 == 0 then {i} else {});` | ✗ postcondition `ensures Count3(i, n) == \|Mult3(i, n)\|` |

The recursive call `Count3Size(i + 1, n);` is not a step: once the lemma has `decreases n - i`,
Dafny's automatic induction supplies the fact at `i + 1` by itself, and the lemma verifies
without the call. Remove the `decreases` as well and the postcondition error comes back. Write
the call anyway: it says which induction you mean.

In the exercise this is the milestone `CountFromSize(b, i)` (`decreases 16 - i`; the split is of
`FreeFrom(b, i)` into `FreeFrom(b, i + 1)` and possibly `{i}`). Then `CountSpec(b)` is
`CountFromSize(b, 0)` after one more extensionality assert, `Free(b) == FreeFrom(b, 0)`: the two
sets are written two ways (`i < 16` against `0 <= j < 16`), and the verifier does not identify
them by itself.

### Worked combination

**W1 · R4 + R2:** the positions where two bytes differ are at most the 1 bits of one plus those
of the other. `R4_xor` turns `Ones(b ^ c)` into set operations on `Ones(b)` and `Ones(c)`; the
sizes of a difference and a union are then known, with no bit in sight.

| Experiment | Verifier |
|---|---|
| probe `assert Ones(b ^ c) == (Ones(b) - Ones(c)) + (Ones(c) - Ones(b));` | ✗ out of resource `lemma W1_differ(b: bv8, c: bv8)` |
| off W1 `R4_xor(b, c);` | ✗ postcondition `ensures \|Ones(b ^ c)\| <= \|Ones(b)\| + \|Ones(c)\|` |

The probe is R4's point again: the set equation asked directly runs out, called as a lemma it is
cheap. The exercise's `Bitmap` uses the same two moves, bits to sets (R4) and sets to sizes (R2,
R5).

## Part 6 · `Inv` (in `FreeList`)

Statement: `FreeList` stores a `seq<nat>`, a stack of the free block numbers, and `Free(a)` is the
set of its elements (given). `Inv` is yours (M108). `Alloc` will pop the first element, so what
is left must be `Free(a)` minus that element: true only when no number appears twice. And the
popped number is `Alloc`'s `r`, which must be below 16. Nothing new to learn here.

## Part 7 · `Init` (in `FreeList`)

Statement: the list of all 16 blocks. Nothing new to learn here.

## Part 8 · `Alloc` (in `FreeList`)

Statement: pop. An empty list means no block is free. R3 again; nothing new to learn here. No
assert is needed for `Free(a[1..]) == Free(a) - {a[0]}`: the verifier proves the set equation
element by element, where `x in a[1..]` gives a position `k >= 1` with `a[k] == x`, and `Inv`'s
no-repeats `forall` at the pair `(0, k)` gives `x != a[0]`.

## Part 9 · `Release` (in `FreeList`)

Statement: push `i` in front. `Release`'s `requires i !in Free(a)` keeps "no repeats". Nothing
new to learn here.

## Part 10 · `LengthSpec` (in `FreeList`)

Statement: `LengthSpec(a)` says `|Free(a)| == |a|` under your `Inv`; `FreeCount`'s body is frozen
as `LengthSpec(a);` then `|a|`. It is M108's size lemma: for a nonempty list split `Free(a)` into
`{a[0]}` and `Free(a[1..])` by an assert, call the lemma on `a[1..]` (shorter, so the default
measure works and no `decreases` is needed), and R2 adds one per level, since "no repeats" puts
`a[0]` outside `Free(a[1..])`. Without the split, or without the call, the postcondition fails at
`if |a| > 0 {`. Nothing new to learn here.

## Traps

- **Repeat the parent's signature exactly.** A refining method keeps every parameter and
  out-parameter name (`returns (b: A, r: int)` is rejected: "there is a difference in name of
  out-parameter 0"), adds no `requires` ("a refining method is not allowed to add
  preconditions"), and stays a compiled `method` ("a method cannot be changed into a ghost
  method"). The redeclarations are frozen anyway: write only the bodies.
- **`AllocPair` cannot read `Free`.** It is ghost. Test `FreeCount(a) < 2` first. Trying two
  `Alloc`s and returning `a` when one fails is legal (`a` is a value, nothing to undo), but then
  `ok == (|Free(a)| >= 2)` needs "two different elements of a set make its size at least 2", a
  subset-size fact the verifier does not know: that path fails with a postcondition error at
  `ok == (|Free(a)| >= 2)`.
- **`AllocPair` is verified once.** Its errors appear once, in `AllocatorSpec`, never again in
  `Bitmap` or `FreeList`: nothing there can fix them. Change `AllocPair`'s body, not an
  implementation.
- **`return a, -1;` is not wrong everywhere.** It is right exactly when no block is free, so the
  stub fails at the one `ensures` it breaks (`r == -1 ==> Free(a) == {} && a' == a`).
- **Bit facts are free, set facts are not** (R4). A one-bit lemma verifies with `{}`. A set
  equation over `Used` asked directly runs out of resources at `./check`'s limit, in `Alloc`,
  `Release` or the set lemma itself; a forall statement that calls the one-bit lemma makes it
  cheap.
- **`decreases` goes on your helper, never on a refined or frozen declaration.**
  `CountFromSize` inducts up from `i`, so it needs `decreases 16 - i`; without it, "cannot prove
  termination" at the recursive call.
- **Without the recursive call `CountFromSize` still verifies** (R5): with `decreases 16 - i`,
  Dafny's automatic induction supplies the step. That is not a bug in your proof; the split
  assert is the step it cannot find.
- **`Inv` in `FreeList` needs both halves.** Only "no repeats": `Alloc` may return a number 16 or
  more. Only "below 16": the rest of the list after a pop may still contain the popped number,
  and `LengthSpec` fails.
- **`@Axiom` is banned.** It makes Dafny accept a lemma without a proof; `./check` reports
  "banned for this problem: Axiom".
- **An out-parameter must be assigned on every path.** An empty method body gives "out-parameter
  … might be uninitialized"; end each path with `return …;`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a generic operation for every implementation | a `method` with a body inside the `abstract module`, calling only bodiless declarations | R1 |
| use a method's two results | `var a1, r1 := Alloc(a);`, then `Alloc`'s `ensures` hold of `a`, `a1`, `r1` | R1 |
| a compiled question about a ghost abstraction | a bodiless `function` whose `ensures` ties it to the ghost value (`FreeCount`) | R1 |
| "`F - {x}` is not empty" | `assert \|F - {x}\| >= 1;` (with `x in F`, `\|F\| >= 2`) | R2 |
| the body of a refined method | repeat the signature as given, write only `{ … }`, end each path with `return …;` | R3 |
| one bit after `\|`, `&`, `!` | a lemma about `Used(b \| (1 << i), j)` at one `j`, empty body | R4 |
| a set of positions after a bit operation | `forall j: nat \| j < 16 { OneBit(b, i, j); }` in the set lemma | R4 |
| call a lemma inside a function | `L(x); e` | M108 |
| a count over `i .. 15` is a set's size | `lemma L(b, i) requires i <= 16 ensures C(b, i) == \|S(b, i)\| decreases 16 - i` | R5 |
| one induction step | `if i < 16 { assert S(b, i) == S(b, i + 1) + (if … then {} else {i}); L(b, i + 1); }` | R5 |
| identify two ways of writing one set | `assert S == T;` (extensionality), then facts about `T` speak about `S` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
