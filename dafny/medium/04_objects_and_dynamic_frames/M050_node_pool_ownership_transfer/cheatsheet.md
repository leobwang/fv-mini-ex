# M050 · Node pool: ownership transfer: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the class or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, constructors, methods, `requires`/`ensures`, `modifies`,
`old(e)`, `fresh(o)`, sequences, sets and slices `s[..k]`; M044/M045's dynamic-frames shape: a
ghost footprint `Repr`, an invariant `Valid()` that reads only `this, Repr`, ghost updates; and a
recursive lemma with a recursive call.
**New here:** moving an object out of a footprint and into one (ownership transfer), the
"fresh or previously owned" promise of a method that hands out objects, why a list of owned
objects must hold no object twice, and a size lemma for a set built from a sequence.

**Terms.** The **footprint** `Repr` is a ghost `set<object>` holding the object itself and every
object it owns. Here the pool owns exactly the nodes on its free list `free`, so
`Repr == {this as object} + Elems(free)`, where `Elems(s)` is the set of nodes that occur in `s`
(`set x | x in s`, a set comprehension: every `x` with `x in s`). `Distinct(s)` says no node occurs
twice in `s`. **Ownership transfer**: `Alloc` hands a node to the caller and removes it from
`Repr`; `Release` takes a node back and adds it. `fresh(n)` (in an `ensures`) means `n` was
allocated during the call; `old(e)` is the value of `e` on entry. `|A|` is the size of a set `A`.
`this as object` turns the pool into a plain `object`, so that it can sit in a set with nodes. A
**free list** allocator keeps released objects and hands them out again before making new ones,
the pattern under arena and slab allocators.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M050` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" on one conjunct of `Valid()`) | at the end of the method, that conjunct of the invariant is false or unknown | on `Repr == {this as object} + Elems(free)`: the `Repr` update that matches your change to `free` (R1, R4); on `Distinct(free)` or the other conjuncts in the constructor: assign `free` and `Repr` |
| the same, pointing at `if old(Repr) == {this} then fresh(n) else n in old(Repr)` | `Alloc` allocated a new node although a free one existed (or returned something else) | reuse a free node when `free` is non-empty (R2) |
| the same, pointing at `n !in Repr` | the handed-out node is still in the footprint | `Repr := Repr - {n};` (R1) |
| the same, pointing at `k == \|Repr\| - 1` | the verifier does not know the size of `Elems(free)` | call a size lemma on `free` (R5, W1) |
| the same, pointing at a size lemma's `ensures \|Elems(s)\| == \|s\|` | the induction is missing a step | the extensionality `assert` and the recursive call (R5) |
| out-parameter 'n', which is subject to definite-assignment rules, might be uninitialized at this return point | the method returns without assigning `n` (an empty body) | assign it in both branches |
| assertion might not hold | in the `Client` (if you change a frozen contract in a scratch copy): a fact the contracts no longer give | see *The frozen Client* in Part 3 |
| assignment might update an object not in the enclosing context's modifies clause | a write to an object the method may not write; in the `Client`, a node not known to be new | the `fresh` half of `Alloc`'s promise (R2) |
| a precondition for this call could not be proved (on `n !in Repr`) | a `Release` of a node the pool already owns: a double free | release each node once |

---

## Part 1 · `Valid` and the constructor

Statement (frozen): `Valid()` says `this in Repr`, `Repr == {this as object} + Elems(free)` and
`Distinct(free)`. The hole is the constructor `Pool()`: it must make `Valid()` true, with
`fresh(Repr)` and `Repr == {this}`. Two assignments do it: `free := [];` (no free nodes) and
`Repr := {this};`. `Elems([])` is the empty set, so `Repr == {this as object} + Elems(free)` holds
with no assert, and `{this}` is new, so `fresh(Repr)` holds. No new entry is needed.

Without `free := [];` the field holds an unknown sequence: two postcondition errors, on
`Repr == {this as object} + Elems(free)` and on `Distinct(free)`. Without `Repr := {this};`: three,
on `this in Repr`, on `Repr == {this as object} + Elems(free)` and on `fresh(Repr)`.

## Part 2 · `Alloc`

Statement: return a node `n` with `Valid()`, `n !in Repr`, `Repr == old(Repr) - {n}`, and
`if old(Repr) == {this} then fresh(n) else n in old(Repr)`: reuse a free node when there is one
(`Repr` is more than `{this}` exactly when `free` is non-empty), otherwise make a new one. `Alloc`
writes only the pool (`modifies this`).

### Moving a node out of the footprint

**R1 · `Repr := Repr - {o};`** (an owned object leaves the footprint) changes the **context**:
afterwards `o !in Repr`, so the owner gives up its claim and nothing it does later may touch `o`.
The verifier never updates a ghost field by itself: without the line, `o` is still owned. And a
`Box` is never the shelf: objects of different classes differ, with no step. (Writing
`this != o` is rejected, "arguments must have comparable types"; the cast `this as object` makes
them comparable.) Placeholders: class `R1_Shelf` with only a ghost `Repr`; `o` a `Box` it owns.

| Experiment | Verifier |
|---|---|
| off R1 `Repr := Repr - {o};` | ✗ postcondition `ensures o !in Repr && Repr == old(Repr) - {o}` |
| probe `assert this as object != o;` | ✓ known |

In `Alloc` the reuse branch takes `n := free[|free| - 1];`, shortens `free` to
`free[..|free| - 1]`, then needs R1's line with `n`. That `n` is not the pool, so that
`Repr - {n}` still holds `this`, is the probe's fact.

### What the caller learns about a handed-out object

**R2 · `ensures fresh(o) || o in old(Repr)`** (fresh or previously owned) on a method that hands
out an object changes the **context** of its callers: the object is new, or it came out of the
owner's footprint. Either way it is none of the objects the caller holds that the owner did not
own. So two handouts differ (the first left `Repr`, so the second cannot be it), and a handout is
never a box the caller already had. Without it, `o !in Repr` alone allows handing back any object
at all, a box the caller already holds included. Placeholders: class `R2_Shelf` whose `Hand`
makes a new box; `t` a shelf, `x` a box the caller holds that `t` does not own.

| Experiment | Verifier |
|---|---|
| off R2 `ensures fresh(o) \|\| o in old(Repr)` | ✗ assertion `assert a != b;` |
| probe `assert a != x;` | ✓ known |

The exercise's promise `if old(Repr) == {this} then fresh(n) else n in old(Repr)` is R2 made
exact: it also says *which* case happens. That is what the `Client` needs to assert `c == a`
(Part 3), and what rules out the lazy `Alloc` that always allocates: with a free node on the list,
`n := new PNode();` fails that `ensures`.

### Why the free list holds no node twice

**R3 · `requires forall i, j :: 0 <= i < |s| && 0 <= j < |s| && i != j ==> s[i] != s[j]`** (no element twice) changes
the **context**: the last element does not occur in the rest, so dropping the last element of `s`
removes exactly that element from `Members(s)` (the guide's set of boxes in `s`). Without it, `s`
could hold the same box twice, and dropping one copy would leave it in the set. Placeholders:
`s: seq<Box>`, non-empty.

| Experiment | Verifier |
|---|---|
| off R3 `requires forall i, j :: 0 <= i < \|s\| && 0 <= j < \|s\| && i != j ==> s[i] != s[j]` | ✗ postcondition `ensures s[\|s\| - 1] !in s[..\|s\| - 1]` |
| probe `assert Members(s[..\|s\| - 1]) == Members(s) - {s[\|s\| - 1]};` | ✓ known |

The probe is the fact `Alloc`'s reuse branch needs: `Elems(free[..|free| - 1]) == Elems(free) - {n}`.
`Valid()`'s `Distinct(free)` gives it with no assert, because `Elems` is defined by membership
(`x in s`), so set equalities between `Elems` of a sequence and of its slices are checked member
by member.

## Part 3 · `Release`

Statement: given a node `n` the pool does not own (`n !in Repr`), afterwards `Valid()` and
`Repr == old(Repr) + {n}`. `Release` writes only the pool: the node itself is not written.

**R4 · `Repr := Repr + {o};`** (an object the caller already had joins the footprint) changes the
**context**: afterwards `o` is owned, `Repr == old(Repr) + {o}`. `o` is old (it existed before the
call), so the usual mutator promise `fresh(Repr - old(Repr))` is false here: a method that takes
ownership cannot make it. The shelf writes only itself (`modifies this`), so the caller keeps every
fact about `o`'s fields. Placeholders: class `R4_Shelf`; `o` a box the caller holds and sets to
`w == 5`.

| Experiment | Verifier |
|---|---|
| off R4 `Repr := Repr + {o};` | ✗ postcondition `ensures Repr == old(Repr) + {o}` |
| probe `assert fresh(Repr - old(Repr));` | ✗ unknown |
| probe `assert o.w == 5;` | ✓ known |

In `Release`, put `n` on the list (`free := free + [n];`; `[n] + free` verifies too) and write R4's
line with `n`. The other conjuncts of `Valid()` need no assert: `Distinct(free + [n])` follows from
the `requires n !in Repr` (`n` is not on the list yet, so it is not there twice), and
`Elems(free + [n]) == Elems(free) + {n}` is checked member by member. Without either line: one
postcondition error, on `Repr == {this as object} + Elems(free)`.

### The frozen Client

The `Client` makes two pools `p` and `q`, takes `a` and `b` from `p`, writes both, releases `a`,
asks `Available()`, takes `c` (which must be `a`: the node comes back), moves `b` into `q` by
`q.Release(b)` and takes it out again as `d`, then returns `d` to `q` and `c` to `p`. Every fact
it asserts comes from the contracts. Measured in a scratch copy of the solution at the learner
limit (`.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`, the limit the
editor and `tools/check-file` use). At a lower limit the verifier can report fewer failed
assertions (at `--resource-limit 5000000`: one and four instead of the three and five below):

- Weakening `Alloc`'s last `ensures` to R2's `fresh(n) || n in old(Repr)`: three "assertion might
  not hold", on `c == a`, on `d == b` and on `d.val == 2` (the pool may now hand out a new node).
- Deleting that `ensures`: five errors. "assertion might not hold" on `a != b`, on `c == a` and on
  `d == b`; and "assignment might update an object not in the enclosing context's modifies clause"
  at `a.val := 1;` and `b.val := 2;`: the `Client` has no `modifies`, so it may write only objects
  made since it started, and without the `fresh` half nothing says `a` and `b` are.
- Adding `modifies n` to `Release`: one "assertion might not hold", on `d.val == 2` (the call
  `q.Release(b)` may now change `b.val`). That is why `Release` writes only `this`.
- A second `p.Release(a);` at the end (a double free): "a precondition for this call could not be
  proved", on `n !in Repr`. That `requires` is what keeps `Distinct(free)` true.

## Part 4 · `Available`

Statement: a query (no `modifies`) returning `k == |Repr| - 1`, the number of free nodes. The code
is `k := |free|;`, but the verifier does not know `|Elems(free)| == |free|`: the size of a set built
from a sequence needs an induction. Write a helper lemma outside the class (R5 and W1), call it on
`free`, then return `|free|`. `|Repr| - 1 == |Elems(free)|` because `this` is not a node, so not in
`Elems(free)` (R1's probe); that needs no assert.

**R5 · a lemma `|Members(s)| <= |s|` proved by induction on `s`** changes the **context** of every
caller: the size fact holds for any `s`. Inside the proof, the verifier knows `|A + {x}|` from `|A|`
only for a set written as `A + {x}`, and it never splits `Members(s)` that way by itself. So the
proof drops the last element: an `assert` that writes `Members(s)` as `Members(prefix) + {last}`
(set extensionality: checked member by member, with no further step), then the recursive call on
the prefix, which gives the size fact for `Members(prefix)`. Placeholders: `s: seq<Box>`.

| Experiment | Verifier |
|---|---|
| off R5 `assert Members(s) == Members(s[..\|s\| - 1]) + {s[\|s\| - 1]};` | ✗ postcondition `ensures \|Members(s)\| <= \|s\|` |
| off R5 `R5_atMost(s[..\|s\| - 1]);` | ✗ postcondition `ensures \|Members(s)\| <= \|s\|` |

**W1 · R3 + R5:** with no element twice, the size of the set is the length of the sequence, here
on a sequence of ints (`IntsOf(s)` is the set of ints in `s`). The same two steps as R5; the
`requires` (R3) adds that the last element is new to the set, so the size goes up by exactly one
at each step. The exercise's lemma is this one for `seq<PNode>`, with `Distinct(s)` as its
`requires`: `Distinct(s[..|s| - 1])` for the recursive call follows from `Distinct(s)` with no
assert.

| Experiment | Verifier |
|---|---|
| off W1 `assert IntsOf(s) == IntsOf(s[..\|s\| - 1]) + {s[\|s\| - 1]};` | ✗ postcondition `ensures \|IntsOf(s)\| == \|s\|` |
| off W1 `W1_count(s[..\|s\| - 1]);` | ✗ postcondition `ensures \|IntsOf(s)\| == \|s\|` |

In the exercise: without the lemma call in `Available`, one postcondition error on
`k == |Repr| - 1`; in the lemma, without the `assert` or without the recursive call, one on its
`ensures |Elems(s)| == |s|`.

## Traps

- **Taking ownership cannot promise `fresh(Repr - old(Repr))`.** `Release` adds an old object to
  `Repr`, so the usual mutator line would be false (R4's probe). The contract names the deviation
  instead: `Repr == old(Repr) + {n}`, and `modifies this` so the node's fields survive.
- **`n !in Repr` is not enough for a handout.** It allows handing back a node the caller already
  holds. The caller needs "fresh or previously owned" (R2); the exercise's `if … then fresh(n)
  else n in old(Repr)` also forces reuse.
- **Always allocating is not a free list.** `n := new PNode();` in every case satisfies everything
  except the reuse `ensures`, which fails with "a postcondition could not be proved on this return
  path".
- **The ghost `Repr` is never updated for you.** Forgetting `Repr := Repr - {n};` in `Alloc` gives
  two postcondition errors (`Repr == {this as object} + Elems(free)` and `n !in Repr`); forgetting
  `Repr := Repr + {n};` in `Release` gives one.
- **A double free into the same pool breaks `Distinct(free)`.** `Release`'s `requires n !in Repr`
  rules it out; a `Client` that releases the same node twice into one pool fails that
  precondition.
- **`Repr` is ghost bookkeeping per object, not exclusive ownership.** Nothing links two pools'
  footprints, and nothing marks a released node as unusable. Both of these verify against this
  exercise's contracts (measured, appended to the solution): `p.Release(a); q.Release(a);` (now
  `a in p.Repr && a in q.Repr`, and `p.Alloc()` and `q.Alloc()` both hand out `a`), and keeping a
  released node (`p.Release(a); var b := p.Alloc(); b.val := 9; assert a.val == 9;`). Ruling these
  out needs more than `Repr`: a global owner field on each node, or linear (tracked) permissions as
  in Verus. This exercise only asks that each pool's own books stay consistent.
- **`this != n` does not type-check** ("arguments must have comparable types"): a `Pool` and a
  `PNode` share no type but `object`. Write `this as object != n` if you need it; the verifier
  already knows it.
- **The size of a set built from a sequence needs an induction** (R5, W1). Inside the lemma, write
  the set as `Elems(prefix) + {last}` with an `assert`, then recurse. A comprehension written
  directly over a slice, `set x | x in s[..k]`, has no trigger and gives a warning (an error here);
  go through a function such as `Elems`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| hand an owned object out | `Repr := Repr - {n};` | R1 |
| compare objects of two classes | `this as object != n` (known with no step) | R1 |
| tell callers a handout is new or was owned | `ensures fresh(n) \|\| n in old(Repr)` | R2 |
| drop the last element of a list with no duplicates | `free := free[..\|free\| - 1];` (`Distinct` keeps the sets in step) | R3 |
| take an object into the footprint | `Repr := Repr + {n};` (no `fresh(Repr - old(Repr))`) | R4 |
| keep a node's fields across a call | the callee says `modifies this`, not the node | R4 |
| split a sequence's set for an induction | `assert Elems(s) == Elems(s[..\|s\| - 1]) + {s[\|s\| - 1]};` | R5 |
| size of a duplicate-free sequence's set | a lemma `requires Distinct(s) ensures \|Elems(s)\| == \|s\|`, recursive | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
