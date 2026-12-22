# M285 · Quorum intersection: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `requires`/`ensures`, `spec fn`, `proof fn`, `nat`; a recursive `proof fn`
with `decreases` and `=~=` on sequences (M004); `contains`, `len` and `subset_of` on a `Set`
(E059). **New here:** induction on a `Set` (`choose`, `remove`, `insert`), `=~=` as the way to learn a
set's size, a pigeonhole argument that ends in a witness for an `exists`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M285` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures`) | what the verifier knows at the end does not imply the clause | the missing step: the induction call (R1), an `=~=` (R2, R3), a witness (R5) |
| assertion failed | the asserted fact is not known at that point | for `i.contains(i.choose())`: the facts that make `i.len() > 0` (W2) |
| precondition not satisfied, on `lemma_len_subset(…)` | the first set is not known to be a subset of the second | put the smaller set first (R4) |
| could not prove termination | the recursive call is not on a smaller set | call the lemma on `b.remove(x)`, not on `b` (R1) |
| recursive function must have a decreases clause | the lemma calls itself and has no `decreases`; nothing is verified | add `decreases b.len(),` after END SPEC, before `{` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `s.contains(x)` as `s.to_iset().contains(x)`; it means the same.

---

## Part 1 · `lemma_len_union_intersect`

Statement: for finite sets `a`, `b` of naturals, the size of the union plus the size of the
intersection is the size of `a` plus the size of `b`. (An element of both sets is counted twice on
each side; an element of one set is counted once on each side.)

### Induction on a set

**R1 · `s.choose()`, `s.remove(x)` and the lemma's own call** change the **context**. When
`s.len() != 0`, `s.choose()` is some element of `s`; which one is not known. `s.remove(x)` is `s`
without `x`, and it has one element fewer. The call on `s.remove(x)` gives the lemma's `ensures`
there: the induction hypothesis. `decreases s.len()` adds to the **goal list** that the call is on a
smaller set. Placeholders: `s: Set<nat>` without the element `0`, `total(s)` = the sum of its
elements.

| Experiment | Verifier |
|---|---|
| probe `assert(s.contains(x));` | ✓ known |
| probe `assert(s.remove(x).len() == s.len() - 1);` | ✓ known |
| probe `r1_induct(s);` | ✗ termination `r1_induct(s);` |
| off R1 `r1_induct(s.remove(x));` | ✗ postcondition `total(s) >= s.len()` |

### The size of a rebuilt set

**R2 · `assert(A =~= B);` on sets** changes the **context**. The verifier compares the two sets
element by element (is `x` in `A` exactly when it is in `B`?); afterwards `A == B` is known, so also
`A.len() == B.len()`. `s.insert(x)` is the set `s` with `x` added (`s` itself if `x` is already in
`s`). The verifier knows its size from the size of `s`: one more if `x` is new, the same if it was
there. It knows no such rule for a union or an intersection. So say
which `insert` (or which known set) the union is. Placeholders: `s: Set<nat>`, `x: nat` not in `s`;
`set![x]` is the set with the one element `x`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.insert(x).len() == s.len() + 1);` | ✓ known |
| probe `assert(s.union(set![x]).len() == s.len() + 1);` | ✗ unknown |
| probe `assert(s.union(set![x]) == s.insert(x));` | ✓ known |
| off R2 `assert(s.union(set![x]) =~= s.insert(x));` | ✗ postcondition `s.union(set![x]).len() == s.len() + 1` |

The third probe shows that `==` written directly in an `assert` is compared element by element too.
What the verifier does not do is think of the equation when only the sizes are mentioned.

### One set, two cases

**R3 · `if s.contains(x) { … } else { … }` in a proof** changes the **context**: each branch knows
its case. Use it when a set is one thing in one case and another thing in the other, so that neither
`=~=` is true without its case. After the `if`, what both branches gave is known. Placeholders:
`s: Set<nat>`, `x: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.intersect(set![x]) =~= set![x]);` | ✗ unknown |
| off R3 `assert(s.intersect(set![x]) =~= set![x]);` | ✗ postcondition `s.intersect(set![x]).len() <= 1` |
| off R3 `assert(s.intersect(set![x]) =~= Set::empty());` | ✗ postcondition `s.intersect(set![x]).len() <= 1` |

### Worked combination

**W1 · R1 + R2 + R3:** the even elements `evens(s)` and the odd elements `odds(s)` of `s` add up to
all of `s`. Induction on `s`. Base: both parts are empty. Step: take `x` out, use the hypothesis for
the rest `r`, and put `x` back into one part; the other part does not change. Every line is needed.

| Experiment | Verifier |
|---|---|
| off W1 `assert(evens(s) =~= Set::empty());` | ✗ postcondition `evens(s).len() + odds(s).len() == s.len()` |
| off W1 `assert(odds(s) =~= Set::empty());` | ✗ postcondition `evens(s).len() + odds(s).len() == s.len()` |
| off W1 `w1_parity(r);` | ✗ postcondition `evens(s).len() + odds(s).len() == s.len()` |
| off W1 `assert(evens(s) =~= evens(r).insert(x));` | ✗ postcondition `evens(s).len() + odds(s).len() == s.len()` |
| off W1 `assert(odds(s) =~= odds(r));` | ✗ postcondition `evens(s).len() + odds(s).len() == s.len()` |
| off W1 `assert(evens(s) =~= evens(r));` | ✗ postcondition `evens(s).len() + odds(s).len() == s.len()` |
| off W1 `assert(odds(s) =~= odds(r).insert(x));` | ✗ postcondition `evens(s).len() + odds(s).len() == s.len()` |

In the exercise the element leaves `b` while `a` stays fixed, and the two sets to rebuild are the
union and the intersection.

## Part 2 · `quorums_intersect`

Statement: `q1` and `q2` are sets of node ids below `n` whose sizes add up to more than `n`. Then
some node `x` is in both.

### A subset is not larger

**R4 · `lemma_len_subset(small, big);`** changes the **context**: it requires
`small.subset_of(big)` and gives `small.len() <= big.len()`. The verifier never compares two set
sizes by itself. `Set::range(lo, hi)` is the set `{lo, …, hi - 1}`; its elements and its size are
known by default. Placeholders: `s: Set<nat>` inside `Set::range(lo, hi)`, with `lo <= hi`.

| Experiment | Verifier |
|---|---|
| probe `assert(Set::range(lo, hi).len() == hi - lo);` | ✓ known |
| probe `assert(s.len() <= Set::range(lo, hi).len());` | ✗ unknown |
| probe `lemma_len_subset(Set::range(lo, hi), s);` | ✗ precondition `lemma_len_subset(Set::range(lo, hi), s);` |
| off R4 `lemma_len_subset(s, Set::range(lo, hi));` | ✗ postcondition `s.len() <= hi - lo` |

### From a positive size to an element

**R5 · `assert(d.contains(d.choose()));`** changes the **context**: from `d.len() > 0` it names an
element of `d`, and that element is the witness of an `exists`. The verifier does not search for a
witness. It also does not use the definition of `d` for `d.choose()` until `d.contains(…)` is
written down: that is why the first probe fails. Placeholders: `s t: Set<nat>`, and
`d = s.difference(t)`, the elements of `s` that are not in `t`.

| Experiment | Verifier |
|---|---|
| probe `let x = d.choose(); assert(s.contains(x) && !t.contains(x));` | ✗ assertion `assert(s.contains(x) && !t.contains(x));` · ✘ `s.to_iset().contains(x)` |
| probe `assert(exists\|x: nat\| d.contains(x));` | ✗ unknown |
| off R5 `assert(d.contains(d.choose()));` | ✗ postcondition `exists\|x: nat\| s.contains(x) && !t.contains(x)` |

### Worked combination

**W2 · W1 + R4 + R5:** a pigeonhole. The odd elements of `s` fit in `lo .. hi - 1`, and `s` has more
elements than that range, so some element of `s` is even. First the count (W1), then the bound on
one part (R4): the other part then has a positive size, by arithmetic alone. Last, its witness (R5).

| Experiment | Verifier |
|---|---|
| off W2 `w1_parity(s);` | ✗ assertion `assert(e.contains(e.choose()));` |
| off W2 `lemma_len_subset(odds(s), Set::range(lo, hi));` | ✗ assertion `assert(e.contains(e.choose()));` |
| probe `assert(evens(s).len() > 0);` | ✓ known |
| probe `assert(exists\|x: nat\| s.contains(x) && x % 2 == 0);` | ✗ unknown |
| off W2 `assert(e.contains(e.choose()));` | ✗ postcondition `exists\|x: nat\| s.contains(x) && x % 2 == 0` |

## Part 3 · `majorities_intersect`

Statement: two majorities of the same `n` nodes share a node. `is_majority` is not recursive, so the
verifier sees its definition by itself. Two sizes with `2 * size > n` add up to more than `n`; that
is linear arithmetic, which it also does alone. What is left is one lemma call, like `w1_parity(s);`
in W2.

## Traps

- **`let x = i.choose();` says nothing about the sets `i` was made from** (R5). Assert
  `i.contains(i.choose())` first.
- **`assert(i.len() > 0);` is not a witness.** It is known, and the `exists` still fails.
- **`decreases b` is not `decreases b.len()`.** With the set itself as the measure, the call on
  `b.remove(x)` gives "could not prove termination".
- **The smaller set comes first in `lemma_len_subset`** (R4).
- **The intersection needs the case split, the union does not.** Inserting an `x` that is already in
  the union changes nothing, so one equation is true in both cases.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induct on a set | `decreases s.len(),` then `let x = s.choose();` and the lemma on `s.remove(x)` | R1 |
| the size of a union or intersection | `assert(s.union(t) =~= …);` with an `insert` or a known set on the right | R2 |
| a set that depends on whether `x` is in `s` | `if s.contains(x) { assert(… =~= …); } else { assert(… =~= …); }` | R3 |
| a subset has no more elements | `lemma_len_subset(small, big);` | R4 |
| the ids `lo .. hi - 1` as a set | `Set::range(lo, hi)` (size `hi - lo` known) | R4 |
| an element of a set with `d.len() > 0`, for an `exists` | `assert(d.contains(d.choose()));` | R5 |
| pigeonhole | count, bound one part, take a witness from the other | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
