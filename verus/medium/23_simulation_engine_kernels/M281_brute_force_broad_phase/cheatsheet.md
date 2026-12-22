# M281 · All overlapping pairs, brute force: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and its
view `v@`, `spec fn`, `forall` with `#[trigger]`. **New here:** a result that holds *exactly* the
elements with some property (`<==>` over `contains`), a sequence of pairs, `no_duplicates` after a
push, the library lemma group about `contains`, and nested loops whose invariants fit together.
`Aabb`, `wf` and `overlaps` are those of
[E152](../../../easy/E152_aabb_overlap_witness/problem.rs), which proves that for well-formed boxes the
four comparisons hold exactly when the boxes have a common point. Nothing from it is needed here.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M281` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| invariant not satisfied at end of loop body, on an "exact" invariant | after one pass, some element is in the list and should not be, or should be and is not known to be | the `contains` lemma group beside the push (R1); then the test itself; then the condition that says what has been looked at (R3) |
| invariant not satisfied at end of loop body, on the **outer** invariant | the inner invariant, at the inner loop's end, does not give the outer one for `i + 1` | compare the two at the inner end (R4). If they fit and the ranges end at a variable `n`, `n == v.len()` is missing (Traps) |
| invariant not satisfied before loop, on the **inner** invariant | it claims more than the outer invariant gives at the start of the row | compare the two at the inner start (R4) |
| invariant not satisfied at end of loop body, on `no_duplicates()` | the verifier does not see that the pushed element is new | assert that it is not in the list, before the push (R2) |
| assertion failed | the asserted fact is not known there | for "not in the list yet": the exact invariant must say so (W1) |
| precondition not satisfied, on `v[i]` | `i < v.len()` is not known there. An inner body does not know the outer loop's range | an inner range that gives the bound (`i < j < v.len()`), or the inner invariant `i < v.len()` (R4, Traps) |
| cannot call function `…` with mode spec | exec code called a `spec fn` | write its comparisons out |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts | for a failed `<==>`, do not trust single marks: probe each direction |

In the trees Verus writes `w@` as `w.view()`. For a `&mut` parameter `w`, `mut_ref_current(old(w))` is
`old(w)` and `mut_ref_future(old(w))` is `final(w)`. A chain `1 <= x <= 2` is split into comparisons
over `tmp%%` names.

---

## Part 1 · `all_pairs`

Statement: a physics engine first lists the pairs of objects whose bounding boxes overlap (the
**broad phase**), and only then runs exact contact tests on those pairs.

| Name | Meaning |
|---|---|
| `Aabb { min_x, min_y, max_x, max_y }` | an axis-aligned bounding box, given by its left, bottom, right and top edge |
| `wf(b)` | well-formed: `min_x <= max_x` and `min_y <= max_y` |
| `overlaps(a, b)` | on each axis, neither box ends before the other starts; touching boxes overlap |
| `p: (usize, usize)` | a pair of indices into `b`; `p.0` is the first, `p.1` the second |
| `out@.contains(p)` | some entry of `out` equals `p` |
| `out@.no_duplicates()` | entries at different positions are different |

The first `ensures` is an equivalence, so both an empty list and a list of all pairs fail. The second
is needed too: `contains` does not count, so a list with every pair twice satisfies the first.

### A list and what it contains

**R1 · `broadcast use vstd::seq_lib::group_seq_properties;`** changes the **context**: a group of
library lemmas becomes known. The one used here says `s.push(x).contains(y) <==> y == x ||
s.contains(y)`, for all `s`, `x`, `y`. `s.contains(y)` means "some index `k` has `s[k] == y`". That is an
`exists`, and the verifier does not search for the index. Without the lemma it knows neither that the
old entries are still in the list after a push, nor that `x` is. Placeholders: `w: &mut Vec<u32>`,
`x, y: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `broadcast use vstd::seq_lib::group_seq_properties;` | ✗ postcondition `forall\|y: u32\| #[trigger] final(w)@.contains(y) <==> y == x \|\| old(w)@.contains(y),` |
| probe `assert(w@.contains(x));` | ✓ known |

**R2 · `s.no_duplicates()` after a push** is a **goal** about every two positions. The old entries
already differ from each other. The new entry must differ from each of them, that is, `x` must not be
in the old list. The verifier uses that fact only once a line mentions `w@.contains(x)`, so assert it,
**before** the push. Placeholders: `w: &mut Vec<u32>`, and `x: u32` above every entry of `w`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(!w@.contains(x));` | ✗ postcondition `final(w)@.no_duplicates(),` |
| probe `assert(!w@.contains(x));` | ✗ unknown |

The probe is the same assert after the push. There it is false: `x` has just been added.

**R3 · `forall|p: (u8, u8)| w@.contains(p) <==> P(p)`** is a **goal** that says `w` holds exactly the
pairs with property `P`. Left to right: nothing extra. Right to left: nothing missing. One bound
variable ranges over pairs, and `p.0`, `p.1` are its parts. Placeholders: `w: Vec<(u8, u8)>`, and `P(p)`
is `1 <= p.0 <= 2 && p.1 == 5`, so exactly `(1, 5)` and `(2, 5)`.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|p: (u8, u8)\| !w@.contains(p));` | ✓ known |
| off R3 `w.push((2, 5));` | ✗ postcondition `forall\|p: (u8, u8)\| #[trigger] w@.contains(p) <==> 1 <= p.0 <= 2 && p.1 == 5,` |
| probe `w.push((3, 5));` | ✗ postcondition `forall\|p: (u8, u8)\| #[trigger] w@.contains(p) <==> 1 <= p.0 <= 2 && p.1 == 5,` |

The first probe sits right after `Vec::new()`: an empty list contains nothing. The other two rows are a
missing pair and an extra pair, and both break the same clause.

### Two loops

**R4 · a loop inside a loop** changes the **goal list**. The inner loop needs its own invariant, and it
must fit the outer one at both ends. At the inner start it must follow from the outer invariant at
`i`. At the inner end it must give the outer invariant at `i + 1`. A loop body knows only its **own**
loop's range and invariant. So the inner body knows neither the outer invariant nor the outer range:
a bound on `i` must follow from the inner range or stand in the inner invariant. Placeholders:
`n: u32`, and a counter `c: u64` that ticks 8 times per row: `8 * i` after the rows before `i`, and
`8 * i + j` inside row `i`.

| Experiment | Verifier |
|---|---|
| off R4 `c == 8 * i,` | ✗ invariant on entry `c == 8 * i + j,` · ✗ postcondition `c == 8 * n,` |
| off R4 `c == 8 * i + j,` | ✗ overflow `c = c + 1;` · ✗ invariant maintained `c == 8 * i,` · ✘ `c + 1 < 18446744073709551616` |
| probe `assert(c == 8 * i);` | ✗ unknown |
| probe `assert(i < n);` | ✗ unknown |
| probe `assert(c == 8 * (i + 1));` | ✓ known |

The first two probes are inside the inner body: the outer invariant does not hold there, and the outer
range is not known. The third is just after the inner loop.

### Worked combination

**W1 · R1 + R2 + R3 in one loop:** the indices of all hot sensors. The exact invariant is the ensures
with one more condition, "`k` has been looked at". For one loop that is `k < i`. Just before the push it
says that `i` is not in the list, because `i < i` is false, and that is the fact R2 needs.
Placeholders: `t: &Vec<i32>`, `hot(x)` means `x > 30`, `out: Vec<usize>`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: usize\| #[trigger] out@.contains(k) <==> k < i && hot(t[k as int]),` | ✗ assertion `assert(!out@.contains(i));` · ✗ postcondition `forall\|k: usize\| #[trigger] out@.contains(k) <==> k < t.len() && hot(t[k as int]),` |
| off W1 `out@.no_duplicates(),` | ✗ postcondition `out@.no_duplicates(),` · ✘ `out.view().no_duplicates()` |
| off W1 `broadcast use vstd::seq_lib::group_seq_properties;` | ✗ invariant maintained `forall\|k: usize\| #[trigger] out@.contains(k) <==> k < i && hot(t[k as int]),` |
| off W1 `assert(!out@.contains(i));` | ✗ invariant maintained `out@.no_duplicates(),` |
| probe `assert(out@.contains(i));` | ✓ known |
| probe `assert(out@.contains(i) <==> hot(t[i as int]));` | ✓ known |

The exercise has two loops (R4), so "has been looked at" is a condition on a pair, and it is different
in the outer and in the inner loop. That condition is the exercise's own step.

## Traps

- **Touching boxes overlap.** With `<` instead of `<=` in the exec test, the inner exact invariant fails
  at the end of the loop body: a touching pair is missing from `out`.
- **`j` starts at `i + 1`.** Starting at `i` pairs a box with itself, which the `ensures` forbids.
- **The tested pairs are not "`p.0 <= i` and `p.1 < j`".** That forgets the later columns of the
  earlier rows. The inner invariant then already fails before the loop.
- **Put `broadcast use` next to the push**, not at the top of the function. Loop bodies do not see a
  `broadcast use` written before the loop. (At file level, outside every `fn`, it covers them.)
- **Assert "not in the list yet" before the push** (R2). After it, the assert is false.
- **The inner body knows `i < b.len()` only through its own range:** `i + 1 <= j < b.len()`. With the
  inner range `0..b.len()`, `b[i]` gives "precondition not satisfied". Either start the `if` with
  `i < j &&` (this order needs it anyway, to skip the other pairs), or add the inner invariant
  `i < b.len()` as well.
- **`let n = b.len();` outside the loops**, with ranges up to `n`, needs the invariant `n == b.len()`
  in both of them. With it in neither, the first error is "invariant not satisfied at end of loop body"
  on the **outer** exact invariant, although that invariant is right, and then "precondition not
  satisfied" comes twice on the `if` line (`b[i]` and `b[j]`). Only in the outer loop: just the two
  preconditions. Only in the inner loop: "invariant not satisfied before loop" on it. With `b.len()`
  as the end of both ranges, no such invariant is needed.
- **`overlaps` is a `spec fn`:** exec code cannot call it ("cannot call function … with mode spec").
  Write its comparisons out.
- **`wf` is not used by the proof.** It gives the four comparisons their meaning: for a box with
  `min_x > max_x` they no longer say that two boxes have a common point.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| what `contains` says after a push | `broadcast use vstd::seq_lib::group_seq_properties;` in the same block | R1 |
| `no_duplicates` survives a push | `assert(!w@.contains(x));` before `w.push(x);` | R2 |
| a list holds exactly the pairs with `P` | `forall\|p: (u8, u8)\| #[trigger] w@.contains(p) <==> P(p)` | R3 |
| push a pair | `w.push((x, y));` | R3 |
| an empty list contains nothing | known after `Vec::new()` | R3 |
| nested loops | an inner invariant that equals the outer one at the inner start, and the next outer one at the inner end | R4 |
| a fact about `i` inside the inner loop | from the inner range, or as an inner invariant (`i < v.len()`) | R4 |
| an exact list built by one loop | the `ensures` with "has been looked at" (`k < i`) added on the right of `<==>` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
