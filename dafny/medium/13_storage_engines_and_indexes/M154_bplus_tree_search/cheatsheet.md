# M154 · B+-tree search (fan-out 3) refines a sorted map: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions and lemmas with `requires`/`ensures`, datatypes with
discriminators (`t.Int2?`), maps (`k in m`, `m[k]`), and the B+-tree words from E115 (leaf,
separator, copy-up). **New here:** a `match` function over a recursive datatype (whose `ensures`
call it on a child), map union `a + b`, an induction lemma written by hand under
`{:induction false}` whose recursive calls carry a *changed* range, and a helper lemma called on
the children a search skips.

**The B+-tree.** An index on disk is a tree of pages. Only the leaves hold (key, value) pairs; an
inner node holds separators: a key below separator `s` is in the subtree to the left of `s`, a key
equal to or above it in the subtree to the right (copy-up, E115, puts the separator in the right
leaf too). Fan-out 3 means an inner node has 2 or 3 children and a leaf 1 or 2 pairs. `InRange(t,
lo, hi)` is the B+-tree ordering invariant: every node owns a key range `[lo, hi)`, and its
separators cut that range into one sub-range per child. `Interp(t)` is what the index *means*: one
map from key to value. "Refines" means the fast operation, which reads one node per level, gives
the same answer as looking the key up in that map. PostgreSQL's nbtree and InnoDB both search this
way: binary search on a page's separators, then follow one child pointer.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M154` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (a `case`, an `if` branch) the context does not imply the `ensures`. An `ensures` that fails on several paths is reported on one of them | in a lemma: the call that supplies the missing fact on that path; in `Search`: descend the way its `ensures` say |
| a precondition for this call could not be proved (+ this proposition could not be proved) | a lemma call whose `requires` is not known at its arguments; the second location points into `InRange`, at the part that fails | call it with the child's own range, the one `InRange` names |
| missing case in match expression: Leaf2(_, _, _, _) | a `match` lacks a constructor (in `Search` this comes with a postcondition error in `SearchCorrect`'s `Leaf2` case) | add the case, even if its body is trivial |
| a call to a ghost function is allowed only in specification contexts | compiled code (`Search`) calls `Interp` or `InRange` | compute from the fields of `t`; `Interp` belongs in the lemma |
| element might not be in domain | `m[k]` where `k in m` is not known | guard it: `k in m ==> …`, or `if k in m then m[k] else …` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Search`

Statement: return `Some(v)` when the tree holds the pair `(k, v)`, and `None` when it holds no pair
with key `k`, by walking from the root to one leaf: at an inner node, compare `k` with the
separators and go into one child. `Search`'s two `ensures` pin that path: on an `Int2` or `Int3`
node it returns what `Search` returns on the one child the separators choose (an `ensures` may
call the function on a child: the child is smaller). `SearchCorrect` (Part 2) checks the leaves
and the answer. `Search` is compiled code, so it cannot call the ghost `Interp`.

### Walking down

**R1 · a `match` function on a recursive datatype** changes the **context**. Wherever the
constructor of `t` is known, `Find(t, k)` unfolds one level to that case's branch, with the fields
named by the pattern; the `if` inside then picks a side only when the comparison is known. On
literal values it computes all the way down. A recursive call on a field (`Find(l, k)`) needs no
`decreases`: a field is smaller than the value it came from. Placeholders: `Rack = Bin(tag, qty) |
Aisle(left, cut, right)`, `Lookup = Found(qty) | Missing`.

| Experiment | Verifier |
|---|---|
| off R1 `requires k < t.cut` | ✗ postcondition `ensures Find(t, k) == Find(t.left, k)` |
| probe `assert Find(Aisle(Bin(2, 7), 5, Bin(8, 1)), 8) == Found(1);` | ✓ known |
| probe `assert Find(t, k) == Find(t.right, k);` | ✗ unknown |

In the exercise the four constructors give four cases; Int3 needs two comparisons, `k < s1` first,
then `k < s2`. A key equal to a separator goes right. An inner case that does not descend this
way fails "a postcondition could not be proved on this return path" at that case's line, with
the `Int2` or `Int3` `ensures` as related location.

## Part 2 · `SearchCorrect`

Statement: for every tree with `InRange(t, lo, hi)` and every key `k`, `Search(t, k)` is `Some` of
`Interp(t)[k]` when `k` is a key of `Interp(t)`, and `None` otherwise. `{:induction false}` is on:
Dafny will not use the lemma at a child unless you call it there. You also need a helper lemma of
your own, "every key of `Interp(t)` lies in `[lo, hi)`".

### The map the tree stands for

**R2 · map union `a + b` and the display `map[x := v]`** change the **context**, with no step:
`a + b` has the keys of both, and on a key of `b` it has `b`'s value (the right map wins). On a key
that is not in `b` it has `a`'s value, but only once `k !in b` is known. Under `InRange` the
children's keys never overlap, so the order of the union does not matter, but the verifier still
needs `k !in` the other children (R4). Placeholders: `a b: map<int, int>`, `k v: int`.

| Experiment | Verifier |
|---|---|
| off R2 `requires k !in b` | ✗ postcondition `ensures k in a ==> (a + b)[k] == a[k]` |
| probe `assert k in a + b <==> k in a \|\| k in b;` | ✓ known |
| probe `assert map[k := v][k] == v && k + 1 !in map[k := v];` | ✓ known |

### Induction with a changing range

**R3 · `{:induction false}` and a recursive lemma call** change the **context**. The attribute
turns off automatic induction, so the lemma is known at a smaller tree only where you call it:
`R3_labels(l, lo, cut);` is the induction hypothesis for the left side. The call must prove the
lemma's `requires` at *its* arguments, so it takes the side's own range, `[lo, cut)` on the left
and `[cut, hi)` on the right: the range is a parameter that changes on the way down. Without the
attribute the same lemma verifies with an empty body (`R3_auto`): Dafny makes these calls by
itself. That is how to write the exercise's helper lemma; `SearchCorrect` has the attribute, so
there you write the calls. Placeholders: `Within(t, lo, hi)` (the guide's range invariant),
`Stock(t)` (the guide's map).

| Experiment | Verifier |
|---|---|
| off R3 `R3_labels(l, lo, cut);` | ✗ postcondition `ensures forall k :: k in Stock(t) ==> lo <= k < hi` |
| off R3 `R3_labels(r, cut, hi);` | ✗ postcondition `ensures forall k :: k in Stock(t) ==> lo <= k < hi` |
| probe `R3_labels(l, lo, hi);` | ✗ precondition `requires Within(t, lo, hi)` |

**R4 · a lemma call about the side the search skips** changes the **context**: it rules a key
out. A search that goes left never looks right, so nothing in the left-side facts says `k` is not
on the right. The R3 lemma for the right side does: every key there is `>= cut`, and `k < cut`.
Then R2 gives the left side's value. Placeholders: `t` a fork (`t.Aisle?`) in range `[lo, hi)`,
`k < t.cut`.

| Experiment | Verifier |
|---|---|
| probe `assert k !in Stock(t.right);` | ✗ unknown |
| off R4 `R3_labels(t.right, t.cut, hi);` | ✗ postcondition `ensures k in Stock(t) <==> k in Stock(t.left)` · ✗ postcondition `ensures k in Stock(t) ==> Stock(t)[k] == Stock(t.left)[k]` |

### Worked combination

**W1 · R1 + R2 + R3 + R4:** the first label, `First(t)` (always take the left side), is the
smallest label in stock. One case per constructor; the `Bin` case needs no step (both sides
unfold, R1, R2). On a fork, `First` goes left only: the induction hypothesis for the left side at
its own range (R3) puts `First(l)` in `Stock(l)` and below every left label; `R3_labels` on the
left side puts `First(l)` below `cut`; `R3_labels` on the side `First` skips (R4) puts every right
label at `cut` or above. Every step is needed.

| Experiment | Verifier |
|---|---|
| off W1 `W1_first(l, lo, cut);` | ✗ postcondition `ensures First(t) in Stock(t)` · ✗ postcondition `ensures forall k :: k in Stock(t) ==> First(t) <= k` |
| off W1 `R3_labels(l, lo, cut);` | ✗ postcondition `ensures forall k :: k in Stock(t) ==> First(t) <= k` |
| off W1 `R3_labels(r, cut, hi);` | ✗ postcondition `ensures forall k :: k in Stock(t) ==> First(t) <= k` |

`SearchCorrect` puts the same pieces together around a branch on `k`: branch as `Search` does; in
each branch, the induction hypothesis for the child searched, at its own range (R3), and the
helper for every child skipped (R4), after which R2 gives that child's value at `k`. The two leaf
kinds need no step. In `Int3` a branch skips *two* children, so it needs the helper for both, or
call the helper for every child at the top of the case.

## Traps

- **`{:induction false}` on `SearchCorrect`.** Without it Dafny would supply the induction
  hypothesis by itself and the exercise would only be the helper calls. With it, a fact about a
  child exists only where you call `SearchCorrect` on that child. Your helper lemma has no
  attribute, so automatic induction proves it with an empty body.
- **The child's range, not the node's.** `SearchCorrect(c1, k, lo, hi)` fails "a precondition
  for this call could not be proved": `InRange` gives `c1` the range `[lo, s1)`.
- **Rule out the skipped children.** Without `KeysInRange` on them the branch fails its
  postcondition: `Interp(t)` is a union, and the verifier does not know `k` is missing from the
  other parts.
- **A key equal to a separator goes right.** `if k <= s1` in `Search` sends it left, where it never
  is: "a postcondition could not be proved on this return path" at that line, related location the
  `Int2` `ensures`. If the proof branches with `k <= s1` too, `SearchCorrect` also fails, at that
  `if`.
- **The `ensures` of `Search` pin the path.** A `Search` that tries every child (right to left,
  `if Search(c2, k).Some? then … else …`) returns the right answer on a tree in range, but it reads
  every leaf, and it fails the `Int2` and `Int3` `ensures` ("a postcondition could not be proved on
  this return path"). A B+-tree search reads one node per level, which is what the separators are
  for.
- **`Interp` and `InRange` are ghost.** `Search` cannot call them ("a call to a ghost function is
  allowed only in specification contexts").
- **A failing `ensures` is reported on one path only.** Fix that branch and verify again: the
  next branch's error may appear.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one case per constructor | `match t case Leaf1(k1, v1) => … case Int2(c1, s1, c2) => …` | R1 |
| descend by a separator | `if k < s1 then Search(c1, k) else Search(c2, k)` | R1 |
| the value of a union at a key | `(a + b)[k]` is `b[k]` if `k in b`, else `a[k]` (needs `k !in b` known) | R2 |
| "every key of a subtree is in its range" | a lemma with no attribute: `requires` the range invariant, `ensures forall k :: k in M(t) ==> lo <= k < hi`, empty body | R3 |
| the induction hypothesis for a child | `SearchCorrect(c1, k, lo, s1);` with the child's range | R3 |
| rule `k` out of a skipped child | `KeysInRange(c2, s1, hi);` | R4 |
| a leaf case | `case Leaf2(_, _, _, _) =>` (empty: both sides unfold) | R1, R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
