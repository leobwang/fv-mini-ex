# H153 · Sweep and prune: exact pairs, with a probe bound from the x-overlaps: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` and `while` loops with invariants and
`decreases`, `Vec` and its view `v@`, `spec fn`, `proof fn`, `proof { }` blocks, `forall` with
`#[trigger]`, `old(v)`/`final(v)` for a `&mut` parameter. **New here:** a paid test behind a module, a
loop whose invariant differs at the `break`, an early stop justified by sortedness, a ghost set as a
ledger, finite and possibly infinite sets (`ISet`), comparing the sizes of two sets, and a cost bound
by charging. The exact result list and the nested loops are those of M281, repeated here in short.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H153` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| loop invariant not satisfied … failed this invariant … at this loop exit | at that `break`, an `invariant` or `ensures` clause of the loop is not known | a clause that is false at the `break` goes under `invariant_except_break` (R2) |
| invariant not satisfied at end of loop body, on the cost clause | this pass made more probes than the ledger and the finished rows pay for, or the ledger is not known to have grown | insert the pair on every path that made two probes; `finite()` and "not in it yet" (R4) |
| invariant not satisfied at end of loop body, on the outer exact clause | the inner loop's end does not settle the whole row | the inner loop's `ensures` must say why it stopped (R2, R3) |
| precondition not satisfied, on `lemma_len_subset(a, b)` | `b` is not known to be finite (tree: `tmp%.finite()`), or `a` is not known to lie inside `b` (tree: `subset_of`) | a finiteness lemma before the call (R5, R7); an invariant about the ledger (W1) |
| precondition not satisfied, on a probe such as `bs.x_reaches(i, j)` | `i` or `j` is not known to be below the number of boxes | restate `n == bs@.len()` and `i < j <= n` in this loop (R1) |
| error[E0616]: field `b` of struct `world::Boxes` is private | code outside the module read a private field | use the module's fns |
| error[E0308]: mismatched types, on a set | `Set` and `ISet` are different types | use `ISet` everywhere (R4) |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`. For a `&mut`
parameter `sh`, `mut_ref_current(old(sh))` is `old(sh)` and `mut_ref_future(old(sh))` is `final(sh)`.
`tmp%` is an argument that was already computed, and `clip(nat, e)` is `e as nat`.

---

## Part 1 · `sap`

Statement: a physics engine lists the pairs of objects whose bounding boxes overlap. The boxes come
sorted by their left edge, and they can only be compared through paid tests (probes).

| Name | Meaning |
|---|---|
| `Aabb { min_x, min_y, max_x, max_y }` | an axis-aligned bounding box: its left, bottom, right and top edge |
| `wf(b)` | well-formed: `min <= max` on both axes |
| `x_overlap(a, b)`, `overlaps(a, b)` | the boxes overlap on x; on x and on y. Touching boxes overlap |
| `sorted(s)` | the left edges never go down |
| `bs@`, `bs.len()` | the sequence of boxes, and its length (free) |
| `bs.cost()` | the number of probes made so far |
| `bs.x_reaches(i, j)` | one probe: `bs@[j].min_x <= bs@[i].max_x` |
| `bs.y_overlap(i, j)` | one probe: boxes `i` and `j` overlap on y |
| `xpairs(s)`, `xcount(s)` | the set of index pairs `(a, c)`, `a < c`, that overlap on x; its size |
| `ISet<(int, int)>` | a possibly infinite set of pairs. `len()` is its number of elements only when it is finite |

The last `ensures` is the point of the algorithm: at most `2 * xcount + n` probes. Testing all pairs
gives the right list, but makes about `n^2 / 2` probes. The bound speaks of overlaps on x, not of the
pairs returned: `n` boxes stacked in one column overlap on x in every pair, so the sweep may make about
`n^2` probes and still return an empty list.

### The boxes behind a module

**R1 · a struct with private fields, changed by `&mut self` methods** gives the **context** exactly what
each method's `ensures` say: `sh.heavier(i, w)` keeps the weights `sh@`, adds 1 to `sh.lifts()`, and
returns whether jar `i` is heavier than `w`. The call modifies `sh`. So inside a loop that calls it, and
after that loop, only the invariant describes `sh`: its contents, its length and its count.
Placeholders: `sh: &mut Shelf`, `m` its number of jars.

| Experiment | Verifier |
|---|---|
| off R1 `sh@ == old(sh)@,` | ✗ postcondition `final(sh)@ == old(sh)@,` |
| off R1 `m == sh@.len(),` | ✗ precondition `let h = sh.heavier(i, 500);` |
| off R1 `sh.lifts() == old(sh).lifts() + i,` | ✗ postcondition `final(sh).lifts() == old(sh).lifts() + old(sh)@.len(),` |
| probe `let raw = sh.jars[i];` | ✗ unknown: rustc stops with error E0616, the field is private |
| probe `assert(h == (old(sh)@[i as int] > 500));` | ✓ known |

### A loop with two exits

**R2 · `invariant_except_break` and a loop `ensures`** change the **goal list** of a `while` loop with a
`break`:

| Clause | Before every pass | At the `break` | After the loop |
|---|---|---|---|
| `invariant J` | goal, then known | goal | known |
| `invariant_except_break P` | goal, then known | not asked | not known |
| `ensures E` | | goal | known |

`E` is also a goal when the guard is false. Placeholders: `v: &Vec<u32>`, a limit `w`, a position `j`, and
`c`, the number of comparisons. Before a pass `c == j`. The pass that breaks has compared once more, so
after the loop only `c <= j + 1` holds.

| Experiment | Verifier |
|---|---|
| off R2 `j < v.len() ==> v[j as int] > w,` | ✗ postcondition `r.0 < v.len() ==> v[r.0 as int] > w,` · ✘ `old(v).view().index(r.0) > old(w)` |
| off R2 `c <= j + 1,` | ✗ postcondition `r.1 <= r.0 + 1,` · ✘ `r.1 <= r.0 + 1` |
| probe `c == j,` | ✗ unknown: "loop invariant not satisfied", at the `break` |
| probe `assert(c == j);` | ✗ unknown |

The third row puts `c == j` under `invariant`, where it is also asked at the `break`.

**R3 · a sortedness fact in the context** turns "stop at the first" into "nothing after it either".
`rising(s)` is a `forall` over two positions. The verifier uses it for `(j, k)` by itself, because both
`s[j]` and `s[k]` appear. Placeholders: `s: Seq<u32>`, `j` with `s[j] > w`.

| Experiment | Verifier |
|---|---|
| off R3 `rising(s),` | ✗ postcondition `forall\|k: int\| j <= k < s.len() ==> #[trigger] s[k] > w,` |
| probe `assert(forall\|k: int\| 0 <= k < j ==> #[trigger] s[k] <= w);` | ✗ unknown |

The probe asks about the entries before `j`. Nothing here says that `j` is the first one above `w`.

### Counting with a ghost set

**R4 · `let ghost mut seen: ISet<int> = ISet::empty();`** is a proof-only variable, a ledger, and only a
`proof { … }` block can change it. `seen.insert(x)` changes the **context**: `len()` grows by one, but
only if `seen` is finite and does not hold `x` yet. Both belong in the invariant. "Not in it yet" follows
from a clause that says which elements can be there so far. Placeholders: `n: u32`, the loop counter `i`.

| Experiment | Verifier |
|---|---|
| off R4 `seen.finite(),` | ✗ invariant maintained `seen.len() == i,` |
| off R4 `forall\|x: int\| #[trigger] seen.contains(x) ==> x < i,` | ✗ invariant maintained `seen.len() == i,` |
| off R4 `proof { seen = seen.insert(i as int); }` | ✗ invariant maintained `seen.len() == i,` |
| probe `assert(seen.len() == i + 1);` | ✓ known |
| probe `assert(seen.insert(i as int).len() == i + 2);` | ✗ unknown |

The last probe inserts `i` a second time, so the size does not grow again.

**R5 · `S.finite()` for a set given by a condition** is a **goal** that is never proved by itself. The
library knows that `ISet::empty()` is finite, and that a finite set stays finite after `insert`. So prove
it by induction, and use `=~=` (same elements) to turn `S` into one of these two forms. Placeholders:
`below(n)`, the numbers `0 <= x < n`.

| Experiment | Verifier |
|---|---|
| probe `assert(below(n).finite());` | ✗ unknown |
| off R5 `assert(below(n) =~= ISet::empty());` | ✗ postcondition `below(n).finite(),` |
| off R5 `r5_below_finite((n - 1) as nat);` | ✗ postcondition `below(n).finite(),` |
| off R5 `assert(below(n) =~= below((n - 1) as nat).insert(n - 1));` | ✗ postcondition `below(n).finite(),` |

**R6 · `a.union(b)`** of two finite sets is finite, also a library fact. A set described in another way
needs `=~=` first. Placeholders: `a, b: ISet<int>`, both finite.

| Experiment | Verifier |
|---|---|
| off R6 `assert(ISet::new(\|x: int\| a.contains(x) \|\| b.contains(x)) =~= a.union(b));` | ✗ postcondition `ISet::new(\|x: int\| a.contains(x) \|\| b.contains(x)).finite(),` |

**R7 · `lemma_len_subset(a, b);`** (from `vstd::iset_lib`) changes the **context**: it gives
`a.len() <= b.len()` and `a.finite()`. Its two `requires` become **goals** at the call: `b` is finite, and
every element of `a` is in `b`. The verifier does not compare the sizes of a subset and its superset by
itself. Placeholders: `a: ISet<int>` with elements in `0 .. n - 1`, and `below(n)` as `b`.

| Experiment | Verifier |
|---|---|
| probe `assert(a.finite());` | ✗ unknown |
| off R7 `r5_below_finite(n);` | ✗ precondition `lemma_len_subset(a, below(n));` · ✘ `tmp%.finite()` |
| off R7 `lemma_len_subset(a, below(n));` | ✗ postcondition `a.len() <= below(n).len(),` |
| probe `assert(a.finite() && below(n).finite());` | ✓ known |

### The list of pairs

**R8 · a loop inside a loop** changes the **goal list**. The inner invariant must follow from the outer one
at the inner start, and give the outer one for `i + 1` at the inner end. Apart from the loop ranges, each
body knows only its own loop's clauses. Placeholders: `n: u32`, a counter `c: u64` that ticks 8 times per
row.

| Experiment | Verifier |
|---|---|
| off R8 `c == 8 * i,` | ✗ invariant on entry `c == 8 * i + j,` · ✗ postcondition `c == 8 * n,` |
| off R8 `c == 8 * i + j,` | ✗ overflow `c = c + 1;` · ✗ invariant maintained `c == 8 * i,` · ✘ `c + 1 < 18446744073709551616` |

**R9 · an exact list after a push** has two **goals**. `forall|p| w@.contains(p) <==> P(p)` says that `w`
holds exactly the pairs with `P`. For it, the library group says that after a push `contains` holds for
the new entry and for the old ones. `w@.no_duplicates()` says that each pair is there once. For it, assert
**before** the push that the new pair is not in the list. Placeholders: `w: &mut Vec<(u8, u8)>`, which
holds the pairs `(0, 5), …, (m - 1, 5)`; push `(m, 5)`.

| Experiment | Verifier |
|---|---|
| off R9 `broadcast use vstd::seq_lib::group_seq_properties;` | ✗ postcondition `forall\|p: (u8, u8)\| #[trigger] final(w)@.contains(p) <==> p.0 <= m && p.1 == 5,` |
| off R9 `assert(!w@.contains((m, 5)));` | ✗ postcondition `final(w)@.no_duplicates(),` |
| off R9 `w.push((m, 5));` | ✗ postcondition `forall\|p: (u8, u8)\| #[trigger] final(w)@.contains(p) <==> p.0 <= m && p.1 == 5,` |

### Worked combinations

**W1 · R1 + R4 + R5 + R7: a cost bound by charging.** Every jar is lifted once, and a heavy jar once more.
So there are at most `m` lifts plus one for each heavy jar. The proof does not compute the number of heavy
jars. It keeps a ledger `dusted` and charges every second lift to its own jar. The invariant bounds the
lifts by `i + dusted.len()`. At the end the ledger is a subset of `heavies`, so it is not larger.
Placeholders: `sh: &mut Shelf`, `heavies(s, w)` the positions of jars above `w`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: int\| #[trigger] dusted.contains(k) ==> k < i && heavies(sh@, 500).contains(k),` | ✗ invariant maintained `sh.lifts() <= old(sh).lifts() + i + dusted.len(),` · ✗ precondition `lemma_len_subset(dusted, heavies(sh@, 500));` · ✘ `dusted.subset_of(tmp%)` |
| off W1 `sh.lifts() <= old(sh).lifts() + i + dusted.len(),` | ✗ postcondition `final(sh).lifts() <= old(sh).lifts() + old(sh)@.len() + heavies(old(sh)@, 500).len(),` |
| off W1 `proof { dusted = dusted.insert(i as int); }` | ✗ invariant maintained `sh.lifts() <= old(sh).lifts() + i + dusted.len(),` |
| probe `assert(dusted.len() <= heavies(sh@, 500).len());` | ✗ unknown |
| off W1 `lemma_len_subset(heavies(sh@, 500), below(m as nat));` | ✗ precondition `lemma_len_subset(dusted, heavies(sh@, 500));` · ✘ `tmp%.finite()` |
| off W1 `lemma_len_subset(dusted, heavies(sh@, 500));` | ✗ postcondition `final(sh).lifts() <= old(sh).lifts() + old(sh)@.len() + heavies(old(sh)@, 500).len(),` |

**W2 · R2 + R3 + R9: an exact list with an early stop.** `out` lists the positions of the light entries of a
rising Vec. The invariant is the `ensures` clause with "before `j`" added. After the loop, the loop's
`ensures` says why it stopped, and `rising` settles all entries from `j` on. Placeholders: `v: &Vec<u32>`,
a limit `w`.

| Experiment | Verifier |
|---|---|
| off W2 `forall\|k: usize\| #[trigger] out@.contains(k) <==> k < j && v[k as int] <= w,` | ✗ assertion `assert(!out@.contains(j));` · ✗ postcondition `forall\|k: usize\| #[trigger] out@.contains(k) <==> k < v.len() && v[k as int] <= w,` |
| off W2 `j < v.len() ==> v[j as int] > w,` | ✗ postcondition `forall\|k: usize\| #[trigger] out@.contains(k) <==> k < v.len() && v[k as int] <= w,` |
| probe `assert(j == v.len());` | ✗ unknown |

The exercise puts W2's loop inside another loop (R8), over pairs, on boxes that every probe modifies (R1).
Its ledger holds pairs, and one entry pays for a different number of probes than in W1. The probe that ends
a row is paid by no pair. Finding the right cost clause is the exercise's own step.

## Traps

- **A paid test in the `while` condition is still a probe.** `while j < n && bs.x_reaches(i, j)` also
  works, without a `break`. The cost clause must then still be under `invariant_except_break`, with the
  weaker one in `ensures`: when the condition is false, it may just have made the unpaid probe. Under
  plain `invariant` it fails with "loop invariant not satisfied".
- **The cost clause is false at the `break`.** One probe was made that no pair pays for. Under `invariant`
  it fails there: use `invariant_except_break`, and `+ 1` in the loop's `ensures`.
- **A pair enters the ledger as soon as it overlaps on x**, whether or not it overlaps on y: both of its
  probes have to be paid. The ledger is therefore not the same set as `out`.
- **Restate everything in both loops**, also `sorted(bs@)` and the `wf` clause. The probes modify `bs`, so
  the inner loop knows nothing about it that its own invariant does not say. After the inner loop too.
- **`wf` matters here.** `x_reaches(i, j)` tests only one half of `x_overlap`. The other half,
  `bs@[i].min_x <= bs@[j].max_x`, follows from `sorted` and from `wf` of box `j`.
- **`ISet`, not `Set`.** `xpairs` is an `ISet`. A ledger of type `Set` gives E0308, "mismatched types".
- **The pairs in `out` are `(usize, usize)`, those in `xpairs` are `(int, int)`.** Insert
  `(i as int, j as int)` into the ledger.
- **`len()` of an infinite `ISet` means nothing**, so no lemma about sizes works before `finite()` is
  proved, even for a set that is obviously finite.
- **`=~=` between a set given by a condition and an `insert` or a `union`** needs the same bounds on both
  sides. A wrong bound shows up as "assertion failed" on that line.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| what a probe did | nothing: the contents, the count and the result are known after the call | R1 |
| facts about a struct that the loop modifies | restate contents, length and count in the invariant | R1 |
| a clause that is false at the `break` | `invariant_except_break P`, before `invariant` | R2 |
| why the loop stopped | loop `ensures j < n ==> …`, after the invariants | R2 |
| nothing after the first one too far | `sorted(…)` in the context, no assert | R3 |
| an empty ledger | `let ghost mut seen: ISet<int> = ISet::empty();` | R4 |
| one more entry in the ledger | `proof { seen = seen.insert(x); }` with `seen.finite()` and "not in it yet" known | R4 |
| a set given by a condition is finite | induction, with `=~= ISet::empty()` and `=~= smaller.insert(x)` | R5 |
| finite, from two finite parts | `assert(S =~= a.union(b));` | R6 |
| compare the sizes of two sets | `lemma_len_subset(a, b);`, `b` finite | R7 |
| nested loops | an inner invariant that fits the outer one at both ends | R8 |
| an exact list after a push | `broadcast use vstd::seq_lib::group_seq_properties; assert(!w@.contains(x)); w.push(x);` | R9 |
| a cost bound by the size of a set | charge each extra step to its own element of a ghost set | W1 |
| an exact list with an early stop | "exact before `j`", and the reason for stopping | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
