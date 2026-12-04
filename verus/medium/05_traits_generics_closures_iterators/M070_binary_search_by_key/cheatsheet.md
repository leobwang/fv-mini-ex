# M070 · Binary search with a comparator closure: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and **Wn**
is **wn_…**. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants and `decreases`,
`Vec` and its view `v@`, `spec fn`; M042: binary search on a sorted `Vec` (the window `[lo, hi)`,
the two region invariants, the midpoint `lo + (hi - lo) / 2`); E091: a closure literal with
`requires`/`ensures`, `f.requires((x,))`, `f.ensures((x,), r)`; E092: `match` on an `Ordering`.
**New here:** a closure over a reference, `F: Fn(&T) -> Ordering`, called on `&v[k]`; a ghost
spec function `Ghost(key): Ghost<spec_fn(T) -> int>` and the tie between the closure's answers and
`key`; restating closure facts in a loop invariant; passing a spec closure as a ghost argument.

`Ordering` is `core::cmp::Ordering`, with the three values `Less`, `Equal` and `Greater`. A
`spec_fn(T) -> int` is a mathematical function from `T` to `int`, usable only in specs and proofs.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M070` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| Call to non-static function fails to satisfy `callee.requires(args)` (under a direct call `f(x)`) | the verifier does not know `f.requires((x,))` at this call | restate `f.requires` on the elements in the loop invariant (R4) |
| precondition not satisfied, pointing into `ask`'s `f.requires((x,))` (in the guide) | the same failure, for a call through the guide's helper `ask(&f, x)` | the same (R1, R4) |
| precondition not satisfied at a call of a generic fn, pointing at its tie `forall\|y, o\| f.ensures((y,), o) ==> …` | the closure passed in does not promise that its answers fit the key: no `ensures`, a different one, or a key that does not match it | give the closure literal the `ensures` the tie asks for (R5), and pass the matching key (R6) |
| invariant not satisfied at end of loop body, on a region invariant | after the call, the loop body does not know what the answer means | restate the tie (R4), and in the exercise sortedness |
| postcondition not satisfied, with ✘ `cmp3(…) is Less`, `… is Equal`, `… is Greater` | the tree expands the spec fn's three branches; it is not a pointer to one of them | the tie (R2) |
| postcondition not satisfied, at a `return` inside a `match` arm (`at this exit`) | that arm does not know enough to return this value | the tie (R2, R4) or the arm (R3) |
| error[E0282]: type annotations needed | an `ensures` (or `requires`) keyword on a closure with no clause after it | delete the keyword, or write the clause |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees, `old(w)(old(x))` is `w(*x)`: every parameter is written with `old`, a reference is
shown as its value, and a spec function value is applied like a function. `tmp%(y)` is the spec
closure passed as the key, applied to `y`.

---

## Part 1 · `bsearch_by`

Statement: `v` is sorted by a ghost key `key: spec_fn(T) -> int` (the number each element is
sorted by). `f` is a closure that, given `&x`, answers `ord_of(key(x), target)`: `Less` when
`key(x) < target`, `Equal` when they are equal, `Greater` otherwise. Return `Some(i)` with
`key(v[i]) == target`, or `None` when no element has key `target`. The body never sees `key` or
`target`: it learns about them only by calling `f`.

### Asking the closure

**R1 · a call `f(&v[k])` of a closure `F: Fn(&T) -> Ordering`** changes the **goal**, then the
**context**: first `f.requires((&v[k],))` must be known, "`f` may be called on `&v[k]`"; afterwards
`f.ensures((&v[k],), c)` is, "`c` is an answer `f` may give on `&v[k]`". `f.requires` takes the
argument *tuple*, here the one-element `(&v[k],)`. A `requires` about every element, written
`forall|k: int| 0 <= k < v.len() ==> #[trigger] f.requires((&v[k],))`, supplies the first at each
element the code reads, and at nothing else. The guide calls `f` through `ask(&f, x)`, whose
contract is exactly that of a call `f(x)`; its failure reads "precondition not satisfied", where a
direct `f(x)` (as in the exercise) reports "Call to non-static function fails to satisfy
`callee.requires(args)`". Placeholders: a generic element type `E`, `v: &Vec<E>`, `f: F`.

| Experiment | Verifier |
|---|---|
| off R1 `forall\|k: int\| 0 <= k < v.len() ==> #[trigger] f.requires((&v[k],)),` | ✗ precondition `ask(&f, &v[v.len() - 1])` |
| probe `assert(f.requires((&v[0],)));` | ✓ known |
| probe `assert(forall\|y: &E\| f.requires((y,)));` | ✗ unknown |

The second probe fails: the `requires` speaks only of the elements of `v`.

### The tie between the closure and the key

**R2 · a ghost spec function and a tie** change the **context**. `Ghost(w): Ghost<spec_fn(E) -> int>`
is a parameter that exists only for the proof: a caller passes a spec function, and exec code
cannot read it. The `requires`
`forall|y: &E, o: Ordering| #[trigger] f.ensures((y,), o) ==> o == cmp3(w(*y), goal)` says "every
answer `o` that `f` may give on `&y` is `cmp3(w(*y), goal)`". After `let c = ask(&f, x);` the
verifier knows `f.ensures((x,), c)`, and through the tie, `c == cmp3(w(*x), goal)`. `f.ensures` is a
relation, so the spec never assumes that `f` is deterministic: the tie says that *every* possible
answer is the right one. Placeholders: `cmp3(m, n)`, how the number `m` compares with `n`; `w` and
`goal` play the parts of `key` and `target`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|y: &E, o: Ordering\| #[trigger] f.ensures((y,), o) ==> o == cmp3(w(*y), goal),` | ✗ postcondition `c == cmp3(w(*x), goal),` · ✘ `cmp3(old(w)(old(x)), old(goal)) is Less` |
| probe `assert(f.ensures((x,), c));` | ✓ known |

Without the tie the call still gives `f.ensures((x,), c)` (the probe), but nothing connects that
to `w`.

### Each arm knows its case

**R3 · `match ask(&f, x) { Ordering::Greater => …, _ => … }`** changes the **context** in each arm:
the arm knows its variant, and the `_` arm knows that every earlier arm did not match. With the tie
that is a fact about `w(*x)`: in the `_` arm, `cmp3(w(*x), goal) != Greater`, so
`w(*x) <= goal`. An exec `==` on `Ordering` has no spec (E092), so its result tells the verifier
nothing. Placeholders: `r3_heavier` returns whether `w(*x) > goal`.

| Experiment | Verifier |
|---|---|
| probe `if ask(&f, x) == Ordering::Greater { return true; }` | ✗ postcondition `b == (w(*x) > goal),` · ✘ `old(w)(old(x)) > old(goal)` |
| off R3 `Ordering::Greater => true,` | ✗ postcondition `b == (w(*x) > goal),` · ✘ `old(w)(old(x)) > old(goal)` |
| probe `assert(w(*x) <= goal);` | ✓ known |

In the exercise the match has three arms, `Equal`, `Less` and `Greater`, and each one learns one
case of `ord_of(key(v[mid]), target)`.

### The loop forgets the closure facts

**R4 · loop isolation** changes the **context** inside a loop for closure facts too: the function's
`requires` are not known there. So `f.requires` on the elements and the tie are restated in the
invariant, each with its `#[trigger]`. Without the first the body may not call `f`; without the
second it learns nothing from the answer. Placeholders: `r4_none_heavier` checks that no element
has `w(v[k]) > goal`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|k: int\| 0 <= k < v.len() ==> #[trigger] f.requires((&v[k],)),` | ✗ precondition `match ask(&f, &v[i]) {` |
| off R4 `forall\|y: &E, o: Ordering\| #[trigger] f.ensures((y,), o) ==> o == cmp3(w(*y), goal),` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w(v[k]) <= goal,` |

### Worked combination

**W1 · R1 + R2 + R3 + R4:** the first position whose weight is not below `goal`, by a linear scan.
Invariant: `f.requires` on the elements and the tie, restated (R4), and a **left region**: every
position before `i` has weight below `goal`. Body: ask `f` (R1) and match (R3); `Less` goes on, and
anything else returns `i`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|y: &E, o: Ordering\| #[trigger] f.ensures((y,), o) ==> o == cmp3(w(*y), goal),` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w(v[k]) < goal,` · ✗ postcondition `p < v.len() ==> w(v[p as int]) >= goal,` · ✘ `old(w)(old(v).view().index(p)) >= old(goal)` |
| off W1 `forall\|k: int\| 0 <= k < i ==> w(v[k]) < goal,` | ✗ postcondition `forall\|k: int\| 0 <= k < p ==> w(v[k]) < goal,` · ✘ `old(w)(old(v).view().index(k)) < old(goal)` |

`bsearch_by` has M042's window instead of the scan: the `Less` arm moves `lo` past `mid`, so it
keeps a left region like W1's; the `Greater` arm moves `hi` to `mid`, so it keeps the mirror image
on the right. Sortedness by `key` carries the one answer at `mid` to a whole discarded half.

## Part 2 · `find_order`

Statement: an `Order { id: u64, lots: u32 }` is one entry of an order log: `id` is its order
number, `lots` its quantity in lots (fixed trading units). Ids are handed out in increasing order,
so the log `book: Vec<Order>` is sorted by `id`. Return
`Some(i)` with `book[i].id == id`, or `None` when no order has that id, by one call of
`bsearch_by`.

### A closure over a reference

**R5 · a closure literal `|q: &Parcel| -> (c: Ordering) ensures … { … }`** changes the
**context** where it is passed. Inside, `q.kg` reads the field through the reference. Its
`ensures` gives `forall|y, o| by_kg.ensures((y,), o) ==> o == cmp3(y.kg as int, 20)`, which is
the tie a generic fn asks for. It needs no `requires`: its body cannot fail, so `by_kg.requires`
holds for every argument. Placeholders: `Parcel { kg: u32, dest: u8 }`, the closure `by_kg`
comparing a weight with 20.

| Experiment | Verifier |
|---|---|
| off R5 `ensures c == cmp3(q.kg as int, 20),` | ✗ precondition `r3_heavier(p, by_kg, Ghost(\|q: Parcel\| q.kg as int), Ghost(20))` · ✘ `o == cmp3(tmp%(y), 20)` |
| probe `assert(forall\|y: &Parcel, o: Ordering\| by_kg.ensures((y,), o) ==> o == cmp3(y.kg as int, 20));` | ✓ known |

Without its `ensures` the closure's answers are unconstrained, so the callee's tie fails at the
call. (Deleting only the clause and leaving the keyword `ensures` is "type annotations needed".)

### The key as a spec closure

**R6 · `Ghost(|q: Parcel| q.kg as int)`** passes a **spec closure** as the ghost key: a
`spec_fn(Parcel) -> int` value, written in place. The verifier applies it by itself, so the
callee's `w(*y)` becomes `y.kg as int`, both in the `requires` the caller must prove and in the
`ensures` it gets back. A key that does not match the closure's `ensures` breaks the tie.
Placeholders: the same `by_kg`; `r6_light` returns whether `p.kg <= 20`.

| Experiment | Verifier |
|---|---|
| probe `assert((\|q: Parcel\| q.kg as int)(*p) == p.kg);` | ✓ known |
| probe `let bad = r3_heavier(p, by_kg, Ghost(\|q: Parcel\| q.dest as int), Ghost(20));` | ✗ precondition `let bad = r3_heavier(p, by_kg, Ghost(\|q: Parcel\| q.dest as int), Ghost(20));` · ✘ `o == cmp3(tmp%(y), 20)` |

### Worked combination

**W2 · R5 + R6:** a client of W1, the first parcel of at least 20 kg. A closure literal whose
`ensures` is the tie (R5), and the key `|q: Parcel| q.kg as int` as a ghost spec closure (R6). W1's
ensures, with the key applied, is the client's.

| Experiment | Verifier |
|---|---|
| off W2 `ensures c == cmp3(q.kg as int, 20),` | ✗ precondition `w1_first_not_below(ps, by_kg, Ghost(\|q: Parcel\| q.kg as int), Ghost(20))` · ✘ `o == cmp3(tmp%(y), 20)` |

`find_order` is the same shape, with `ord_of` and the order's id. `bsearch_by`'s sortedness
`requires` becomes, with the key applied, exactly `find_order`'s own.

## Traps

- **The body never runs `f`** (R2). It knows `f`'s answer only through `f.ensures`, and `key` only
  through the tie. Without the tie, `Equal` says nothing about `key(v[mid])`.
- **Loops forget closure facts** (R4). Restate `f.requires` on the elements and the tie in the
  invariant, each with its `#[trigger]`, and sortedness as in M042.
- **Match on the `Ordering`; never compare it with `==`** in exec code: that `==` has no spec, so
  its result is unknown (R3, E092).
- **A closure call's failure has its own message.** A direct `f(x)` whose `f.requires` is unknown
  reports "Call to non-static function fails to satisfy `callee.requires(args)`", not
  "precondition not satisfied".
- **The closure literal needs its `ensures`** (R5). Without it the call of `bsearch_by` fails on
  the tie, as "precondition not satisfied". An `ensures` keyword with no clause is "type
  annotations needed".
- **The key must match the closure.** A key of another field (`o.lots`) gives "precondition not
  satisfied" at the call, labelled on the sortedness `requires`; the expansion also highlights the
  tie and marks it ✘ (R6).
- **`key` and `target` are ghost.** Exec code cannot read them ("cannot access spec-mode place in
  executable context"): the body asks `f` instead.
- **`(lo + hi) / 2` can overflow** (M042). Write `lo + (hi - lo) / 2`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| ask the closure about element `k` | `f(&v[k])`, with `f.requires((&v[k],))` known | R1 |
| "f may be called on every element" | `forall\|k: int\| 0 <= k < v.len() ==> #[trigger] f.requires((&v[k],))` | R1 |
| a ghost key and target | `Ghost(w): Ghost<spec_fn(E) -> int>, Ghost(goal): Ghost<int>` | R2 |
| tie the closure's answers to the key | `forall\|y: &E, o: Ordering\| #[trigger] f.ensures((y,), o) ==> o == cmp3(w(*y), goal)` | R2 |
| branch on the answer | `match f(x) { Ordering::Less => …, Ordering::Equal => …, Ordering::Greater => … }` | R3 |
| closure facts inside a loop | restate both foralls in the invariant | R4 |
| a closure over a reference | `\|q: &Parcel\| -> (c: Ordering) ensures c == cmp3(q.kg as int, 20) { … }` | R5 |
| pass a spec function as the key | `Ghost(\|q: Parcel\| q.kg as int)` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
