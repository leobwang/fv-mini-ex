# M254 · Inode generations and stale handles: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or class **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, constructors, methods, `requires`/`ensures`, `modifies`,
`old(e)` (the value of `e` when the method started), `fresh(a)` (allocated during the call),
`while` loops with invariants, arrays, sets, datatypes. **New here:** a `ghost var` field and its
updates, a class invariant `Valid()` that you design yourself, an array with an initializer, a
`decreases` clause on a loop whose guard is not a comparison, and an existential loop invariant
for a search.

**The model.** `type Ino = nat` is an inode number and `NI = 8` is the number of slots. The table
has two arrays, both `const` fields: the constructor sets them once, and after that only their
cells change. `used[i]` says inode `i` is allocated. `gen[i]` is slot `i`'s **generation
number**, a counter the file system changes when the inode is reused. A file handle is
`Handle(ino, gen)`. An NFS (Network File System) server hands one to a client instead of a path, and the client sends
it back with every request. `Live(h)` says the handle still reaches a file: its slot is in use and
the slot's generation is the handle's. The ghost field `Issued` is every handle `Alloc` has ever
returned. It exists only for the verifier, which makes "a handle that was handed out once" a
statement the spec can make. The safety property: once inode `i` is freed and allocated again,
the handles of its old file must not reach the new file. NFS answers them with `ESTALE` ("stale
file handle"). In `Alloc`'s ensures, `old(Live(g))` is `Live` evaluated on the arrays as they were
when `Alloc` started.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M254` checks that. To try a step of the
exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return` (or the end of the method or predicate) the known facts do not give the `ensures` | the missing write or ghost update, or a stronger invariant |
| … + Related location: this proposition could not be proved, pointing into `Valid`'s body | the failing `ensures` is `Valid()`, and this is the conjunct of `Valid` that does not hold afterwards | the write that restores that conjunct (R2), or a `Valid` the code can keep |
| index out of range | `a[i]` with `i` not known to be below `a.Length` | a guard written before the access (`h.ino < NI && …`), or an invariant that bounds `i` (R5) |
| cannot prove termination; try supplying a decreases clause for the loop | the loop guard is not a comparison, so Dafny guessed no measure | `decreases e` with `e` going down on every pass (R4) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a stronger invariant, or a different one |
| a ghost field is allowed only in specification contexts | a compiled value (a result, a variable that code uses) is computed from a ghost field such as `Issued` (rejected before verification) | compute it from the arrays; update the ghost field separately (R1) |

---

## Part 1 · `Valid`

Statement: write the body of the class invariant `Valid()`. The constructor must make it true, and
`Free` and `Alloc` assume it (`requires Valid()`) and must make it true again
(`ensures Valid()`). Its frozen `ensures Valid() ==> used.Length == NI && gen.Length == NI` lets the
other contracts index the arrays after `Valid()`, and forces your body to say both lengths. The
rest is yours to design. Ask what `Alloc` needs: it returns `Handle(i, gen[i])` for a free slot
`i`, and that handle must not be in `Issued`. Nothing in the code can look at `Issued`, so `Valid`
must already say it. The first entry is the ghost field `Valid` talks about.

### Ghost state

**R1 · `Given := Given + {t};`** (an update of a `ghost var` field) changes the **context**:
afterwards the field is the old set plus `t`, like an ordinary field update. The verifier never
updates a ghost field by itself, so without the line `Given` keeps its old value. A ghost field
costs nothing at run time. A method may update it, but a compiled value (a method result) may not
be computed from it ("a ghost field is allowed only in specification contexts"). Placeholders: the
ticket roll `R1_Roll`, its counter `next`, the ghost set `Given`.

| Experiment | Verifier |
|---|---|
| off R1 `Given := Given + {t};` | ✗ postcondition `Given == old(Given) + {t}` |
| probe `assert t in Given;` | ✓ known |

### The class invariant

**R2 · a class invariant `Valid()`** changes the **goal list** of every method with
`requires Valid()` and `ensures Valid()`: `Valid`'s body is known on entry, and must be proved
again at every return. A useful invariant ties the ghost state to the real state. Here, every
ticket given out is below `next`. That is what makes the next ticket new: `t == next`, and no
ticket in `Given` equals `next` (the probe). Without the `requires`, the method knows nothing
about the old tickets, so both the freshness `ensures` and `Valid` afterwards fail. Without
`next := next + 1`, the new ticket equals `next` and breaks `Valid`: the error is the `ensures
Valid()`, with a related location pointing at the conjunct inside `Valid`'s body. Placeholders:
`R2_Roll`, `next`, `Given`.

| Experiment | Verifier |
|---|---|
| off R2 `requires Valid()` | ✗ postcondition `forall t: nat :: t in Given ==> t < next` · ✗ postcondition `t !in old(Given)` |
| probe `assert next !in Given;` | ✓ known |
| off R2 `next := next + 1;` | ✗ postcondition `forall t: nat :: t in Given ==> t < next` |

The exercise is this argument once per slot: `gen[i]` plays `next` for slot `i`. The difference is
that a slot in use may already have handed out its current handle `(i, gen[i])`, while a free slot
is about to hand it out and so must not have. So in your `Valid`, how tight the bound on an issued
handle's generation is depends on whether its slot is in use. Write the two cases with
`if used[h.ino] then … else …`, after `h.ino < NI &&` so the indices are in range.

## Part 2 · constructor (`InodeTable`)

Statement: allocate both arrays with `NI` cells, every slot free, and nothing issued. `Valid()`
must hold at the end. There are no issued handles, so its `forall` holds with nothing to check.

**R3 · `new bool[n](_ => false)`** (an array with an initializer) changes the **context**: every
element is known to be `false`. `new bool[n]` alone gives an array whose contents the verifier
does not know. The probe re-allocates without the initializer, and the `ensures` about the
contents fails. `gen` can be allocated without an initializer: `Valid` needs nothing about its
starting values. Placeholders: `n: nat`, the result `a`.

| Experiment | Verifier |
|---|---|
| probe `a := new bool[n];` | ✗ postcondition `forall k: nat :: k < n ==> !a[k]` |

### Worked combination

**W1 · R1 + R2 + R3:** the gauge panel. `Valid` ties every recorded reading to its sensor's cell of
`peak`: the reading is at most the peak. This is the per-slot shape of the exercise's invariant,
with no free/used distinction. The constructor makes the array and an empty `Seen`. `Record`
raises the peak when the new value is higher, then records the reading (R1). Writing `peak[s]`
changes no other cell, so the readings of the other sensors keep their bound with no step.

| Experiment | Verifier |
|---|---|
| off W1 `Seen := {};` | ✗ postcondition `forall r: Reading :: r in Seen ==> r.sensor < N && r.val <= peak[r.sensor]` · ✗ postcondition `Seen == {}` |
| off W1 `if v > peak[s] { peak[s] := v; }` | ✗ postcondition `forall r: Reading :: r in Seen ==> r.sensor < N && r.val <= peak[r.sensor]` |
| off W1 `Seen := Seen + {Reading(s, v)};` | ✗ postcondition `Seen == old(Seen) + {Reading(s, v)}` |

## Part 3 · `Free`

Statement: free slot `i`, which is in use, so that exactly the handles of slot `i` stop being live,
and keep `Valid`. Clearing `used[i]` kills the handles. `Valid` is the harder part. While slot `i`
was in use, its current handle `(i, gen[i])` may have been issued. Once the slot is free, your
`Valid` rules that out, so the generation must move: this is the NFS generation bump. No new
entry: it is R2's "the method must make `Valid` true again", and the error for a missing step
points into `Valid`'s body. The frame `ensures`
(handles of other slots keep their status, `Issued` unchanged) needs no step, because one cell of
each array changes.

## Part 4 · `Alloc`

Statement: find a free slot `i` (the `requires` says one exists), mark it used, and return
`Handle(i, gen[i])`, recorded in `Issued`. Your `Valid` says no issued handle of a free slot
carries the slot's generation, so the handle is new. The other two `ensures` follow with no step:
only `h` became live, so no dead issued handle came back.

### The search loop

**R4 · `decreases e` on a loop** changes the **goal list**: every pass must make `e` smaller while
keeping it `>= 0`. Dafny guesses a measure only from a comparison guard (`i < n` gives `n - i`).
For a guard such as `x % 2 == 0`, or the exercise's `used[i]`, it guesses none, and the loop
fails with "cannot prove termination". The exercise's loop counts `i` up towards `NI`, so its
measure is `NI - i`. Placeholders: `x: nat`, halved while even.

| Experiment | Verifier |
|---|---|
| off R4 `decreases x` | ✗ termination `while x % 2 == 0` |

**R5 · an existential invariant `exists k: nat :: i <= k < a.Length && a[k] == x`** changes the
**goal list**. It says "what we are looking for is still ahead of `i`". A loop whose guard is
`a[i] != x` never compares `i` with `a.Length`, so this invariant is the only thing that keeps
`a[i]` in range: a `k` with `i <= k < a.Length` makes `i < a.Length`. One pass keeps it, because
`a[i] != x` there, so the promised `k` lies past `i` (the probe: `i + 1` is still in range). The
`requires` gives it on entry, at `i = 0`. No `i < a.Length` invariant is needed beside it.
Placeholders: `a: array<int>`, the value `x`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant exists k: nat :: i <= k < a.Length && a[k] == x` | ✗ index `while a[i] != x` |
| probe `assert i + 1 < a.Length;` | ✓ known |

### Worked combination

**W2 · R4 + R5's job, from the right:** the last position of `x`. `i` counts down, so the measure
is `i` itself (R4). The bound is an ordinary invariant here. The work R5's `exists` did is done by
the other kind of invariant, "nothing found yet": no `x` to the right of `i`. The second `ensures`
needs it anyway, and it keeps `i >= 0`: at `i = 0` with `a[0] != x` the array would hold no `x` at
all, which the `requires` rules out.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall k: int :: i < k < a.Length ==> a[k] != x` | ✗ postcondition `ensures forall k: int :: i < k < a.Length ==> a[k] != x` · ✗ invariant maintained `invariant 0 <= i < a.Length` |
| off W2 `decreases i` | ✗ termination `while a[i] != x` |

The exercise can use either kind. With R5's `exists` and `while used[i]`, it needs the
`decreases`. With a comparison guard, `while i < NI && used[i]`, Dafny guesses the measure, and the
invariants `i <= NI` and "every slot before `i` is used" verify too.

## Traps

- **`Valid` is the exercise.** The placeholder `true` fails `Valid`'s own `ensures` (the two
  lengths), and nothing makes `Alloc`'s handle new. A `Valid` that holds but says too little shows
  up as "a postcondition could not be proved" in `Alloc` or `Free`, not in `Valid`.
- **The bound has two cases.** `h.gen <= gen[h.ino]` for every issued handle cannot show
  `h !in old(Issued)` in `Alloc` (the free slot may already have handed out `gen[i]`).
  `h.gen < gen[h.ino]` for every issued handle is broken by `Alloc` itself: the handle it returns
  carries `gen[i]`. The error is `Alloc`'s `Valid()`, with the related location in `Valid`'s body.
- **Guard order inside `Valid`.** `h.ino < NI` must come before `used[h.ino]` and `gen[h.ino]`, or
  `Valid` itself is "index out of range".
- **`new bool[NI]` has unknown contents.** Without the initializer `(_ => false)`, "every slot
  starts free" is unprovable (R3).
- **Forgetting the generation change in `Free`.** `used[i] := false` alone leaves the handle
  `(i, gen[i])` issued for a slot that is now free, so `Valid` fails. That is the stale-handle bug:
  the next `Alloc` of slot `i` would hand out that same handle again.
- **Bumping in `Alloc` instead also works.** A design that changes the generation when the slot is
  allocated, not when it is freed, verifies too, with a `Valid` that has no case split. The
  SKELETON follows the bump-on-free design.
- **`while used[i]` needs `decreases NI - i`**, and the "free slot ahead" invariant keeps `used[i]`
  in range (R4, R5). Without the invariant: "index out of range" on the guard.
- **The handle's generation comes from `gen`, not from `Issued`.** `Handle(i, |Issued|)` is
  rejected before verification: "a ghost field is allowed only in specification contexts".
- **`Client` is frozen.** Its `assert !t.used[0];` names a witness for `Alloc`'s
  `requires exists i: Ino :: …`. The verifier does not invent witnesses for an `exists`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| record something in ghost state | `Issued := Issued + {h};` | R1 |
| an invariant every method keeps | `ghost predicate Valid() reads …`, with `requires Valid()` and `ensures Valid()` | R2 |
| a fresh value from a counter | invariant "everything handed out is below the counter", then hand out the counter | R2 |
| a per-slot bound on ghost records | `forall r: T :: r in S ==> r.slot < N && r.val <= a[r.slot]` | W1 |
| a bound that depends on a flag | `if flag[x] then … <= … else … < …` inside the `forall` | R2 |
| an array with known contents | `new bool[n](_ => false)` | R3 |
| a loop whose guard is not a comparison | `decreases e` (here `NI - i`) | R4 |
| keep a search in range | `invariant exists k: T :: i <= k < n && P(k)` | R5 |
| search from the right | `invariant forall k: int :: i < k < n ==> !P(k)`, `decreases i` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
