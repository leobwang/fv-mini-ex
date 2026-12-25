# H130 · Warp inclusive scan by shuffle-up: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`int`, `Seq`; induction in a proof fn (E010, M234 R1); `forall` with `#[trigger]` (E013, E027).
**New here:** R1 is M234's range lemma (M234 R1) in its last-peeling form: the recursive call
moves `hi`, not `lo`. New constructs: unfolding one more level by naming the inner term (R2); proving a `forall` lane by lane with `assert forall` (R3);
what `Seq::new` gives by itself (R4); induction on a parameter that doubles, with a measure that
stays `>= 0` (R5); a lemma call in the one branch where its `requires` holds (W1); and
generalizing the start vector of a recursion into an invariant (W2).

**Terms.** A *warp* is the group of 32 GPU threads (*lanes*) that execute together. An
*inclusive scan* (prefix sum) leaves `v[0] + ... + v[l]` in lane `l`. `__shfl_up_sync(mask, x, d)`
returns, in lane `l`, the value of `x` in lane `l - d`; a lane with `l - d < 0` gets its own `x`
back. *Lockstep*: all 32 lanes read before any lane writes, so a round is a function from the old
lane vector to the new one. This loop is the Hillis-Steele scan:

```c
for (d = 1; d < 32; d <<= 1) { y = shfl_up(x, d); if (lane >= d) x += y; }
```

It runs 5 rounds, d = 1, 2, 4, 8, 16. A *window* of width `d` ending at lane `l` is the lanes
`l - d + 1` to `l`, cut off at lane 0 (`first(l, d)` in the problem).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H130` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing recursive call (R1, R5), unfolding assert (R2) or lemma call (W2) |
| assertion failed, pointing at an `assert forall … by {` line | the block did not prove the body for an arbitrary value of the bound variable | the lemma call or assert the block is missing (R3, W1) |
| precondition not satisfied (on a lemma call) | the callee's `requires` are not known at the call; the error points at the clause | call it only where that clause holds (W1), or first call the lemma that supplies it |
| could not prove termination (on a recursive call) | the `decreases` measure is not smaller at that call, or not `>= 0` there | a measure that stays `>= 0` after the jump: `32 - s` for `s < 16` calling at `2 * s` (R5) |
| recursive function must have a decreases clause | a `proof fn` calls itself and has no `decreases`; Verus stops before verifying anything | `decreases e,` between the `ensures` and the body |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` marks a part not proved | look at the `✘` part only |

In the trees Verus writes `s[i]` as `s.index(i)`, `old(x)` for every parameter `x` (also by-value
ones), and `tmp%` for an argument it computed first.

---

## Part 1 · `warp_scan`

Statement: for a lane vector `v` of length 32, `scan(v)` has 32 lanes and lane `l` holds
`wsum(v, 0, l + 1) = v[0] + ... + v[l]`. `scan(v) = scan_from(v, 1)`, and `scan_from(w, d)` is
`scan_from(round(w, d), 2 * d)` while `0 < d < 32`, else `w`. One round adds, in every lane
`l >= d`, the old value of lane `l - d`.

Why it holds: after the rounds below `d`, lane `l` holds the sum of the `d` inputs ending at `l`
(fewer near lane 0). A round with offset `d` adds to lane `l` the window ending at `l - d`, which
ends exactly where lane `l`'s window starts, so the width doubles. Once `d >= 32` every window
starts at lane 0. The proof is that invariant (`has_width`, a milestone whose body you write) and
four lemmas about it, in the milestones.

### Induction over a range

**R1 · a recursive proof fn: `decreases e` plus a call on a smaller range** changes the
**goal list** and then the **context**. With `decreases e` the lemma may call itself; each call
adds the goal that `e` is smaller at the call and still `>= 0`, and afterwards the call's
`ensures` at those arguments (the induction hypothesis) is known. Which argument moves follows
from the definition: `lit` (like the exercise's `wsum`) peels off its LAST element, so the call
moves `hi` down by one and keeps `lo`. In `lemma_wsum_concat` there are three range arguments:
move the one that the peeled element belongs to, and keep the others so the call's `requires`
still hold. Placeholders: `lit(px, lo, hi)` = the number of nonzero entries of `px` in
`[lo, hi)`, the bound `lit(px, lo, hi) <= hi - lo`.

| Experiment | Verifier |
|---|---|
| probe `assert(lit(px, lo, hi - 1) <= hi - 1 - lo);` | ✗ unknown |
| off R1 `r1_lit_bound(px, lo, hi - 1);` | ✗ postcondition `lit(px, lo, hi) <= hi - lo` |

### One unfolding per term

**R2 · an assert that names the inner term** changes the **context**. The verifier unfolds a
recursive spec fn one level for each term it sees: `lit(px, c, c + 1)` becomes
`lit(px, c, c) + (one column)` (the probe), but the new term `lit(px, c, c)` is not unfolded
again. `assert(lit(px, c, c) == 0);` mentions it, so it is unfolded too (its range is empty).
`lemma_width_one` meets the same gap with `wsum` on a one-lane window. Placeholders: `px`, a
column `c`.

| Experiment | Verifier |
|---|---|
| probe `assert(lit(px, c, c + 1) == lit(px, c, c) + (if px[c] != 0 { 1nat } else { 0nat }));` | ✓ known |
| off R2 `assert(lit(px, c, c) == 0);` | ✗ postcondition `lit(px, c, c + 1) == (if px[c] != 0 { 1nat } else { 0nat })` |

### A forall proved point by point

**R3 · `assert forall|c: int| R(c) implies Q(c) by { … }`** changes the **context**. Inside the
block `c` is an arbitrary value with `R(c)` known, and the block may call lemmas at arguments
built from `c`; afterwards `forall c. R(c) ==> Q(c)` is known (the probe uses it at `c = 3`). A
lemma call outside the block cannot name `c`. `lemma_width_one` and `lemma_round_window` prove
their "for every lane" fact this way (`lemma_scan_from` is a plain recursion). Put `#[trigger]` on the term that later uses will mention. In
the exercise that is the lane read `w[l]`: a trigger on the `wsum` term is accepted, but the
forall then fires only where that same `wsum` term already appears, and `lemma_round_window`,
`lemma_scan_from` and `warp_scan` fail. Placeholders: `px`, the bound `lit(px, c, 16) <= 16 - c` for every column.

| Experiment | Verifier |
|---|---|
| off R3 `r1_lit_bound(px, c, 16);` | ✗ assertion `implies #[trigger] lit(px, c, 16) <= 16 - c by` |
| probe `assert(lit(px, 3, 16) <= 13);` | ✓ known |

### What `Seq::new` gives by itself

**R4 · `Seq::new(n, |i: int| f(i))`** changes the **context** without any step: its length is
`n`, and its entry at `i` is `f(i)` for `0 <= i < n`. Outside that range nothing is known (second
probe). Unfolding an entry puts the terms of `f(i)` in front of the verifier, such as `px[c - k]`
in `scroll`, and a `forall` in the `requires` whose trigger is `px[_]` then fires at `c - k` on
its own: `r4_scroll`'s ensures needs no proof line. In the exercise, `round(w, d)[l]` unfolds to
`w[l] + w[l - d]` the same way (through `shfl_up`), and `has_width`'s forall fires at both lanes.
Placeholders: a 16-pixel row `px`, `scroll(px, k)` = `px` moved right by `k` columns, black-filled.

| Experiment | Verifier |
|---|---|
| probe `assert(scroll(px, k).len() == 16);` | ✓ known |
| probe `assert(scroll(px, k)[20] == 0);` | ✗ unknown |

### Induction on a doubling offset

**R5 · `decreases` when the argument doubles** changes the **goal list**: at each recursive call
the measure must be smaller AND still `>= 0`. With `0 < s < 16`, a call at `2 * s` has
`32 - 2 * s > 0`, so `32 - s` works; a call at `4 * s` has `32 - 4 * s < 0` once `s > 8` (first probe), and a
call at `s` is not smaller (second probe). The exercise's `scan_from` doubles `d` while `d < 32`,
so its measure is `64 - d`; `32 - d` would go negative at the call once `d > 16`. Give the
lemma about `scan_from` the same measure. Placeholders: `grow(s)` doubles a tile width while it
is in `(0, 16)`; the fact `grow(s) >= 16`.

| Experiment | Verifier |
|---|---|
| probe `r5_grow(4 * s);` | ✗ termination `r5_grow(4 * s);` |
| probe `r5_grow(s);` | ✗ termination `r5_grow(s);` |
| off R5 `r5_grow(2 * s);` | ✗ postcondition `grow(s) >= 16` |

### Worked combinations

**W1 · R3 + R1 with a case split: a lemma that may be called in one branch only.** For every end
column `c`, the lit pixels from column `k` to `c` are at most `c - k` when `c >= k`; when `c < k`
the range is empty and `lit` unfolds to `0` by itself. `r1_lit_bound` requires `lo <= hi`, so
the call sits in the `c >= k` branch; called for every `c` it fails its `requires` (the probe).
`lemma_round_window` has this shape: the lane adds only when `l >= d`, and only then do the three
range points you pass to `lemma_wsum_concat` come in order.

| Experiment | Verifier |
|---|---|
| probe `r1_lit_bound(px, k, c);` | ✗ precondition `lo <= hi` |
| off W1 `r1_lit_bound(px, k, c);` | ✗ assertion `implies #[trigger] lit(px, k, c) <=` |

**W2 · R5 + generalizing the start value.** `dilate_from(px, 1)` unfolds to
`dilate_from(dilate(px, 1), 2)` (the probe): after one pass the row is no longer `px`, so a lemma
about `px` alone cannot call itself. `w2_from` is stated for ANY row `w` at ANY reach `s` that
satisfies an invariant relating `w` to `px` (16 columns, each at least as bright as in `px`). It
recurses on `s` with `dilate_from`'s measure, and the goal is one call at `w = px, s = 1`. The
recursive call's `requires` is the invariant after one pass; here R4 proves it by itself, while
in the exercise it is `lemma_round_window`'s job. The exercise's invariant also depends on the
offset: lane `l` holds a window whose width is `d`. Placeholders: `dilate(w, s)` keeps in column
`c` the brighter of `w[c]` and `w[c - s]`; `dilate_from` runs the passes `s, 2s, 4s, ...` while
`s < 16`.

| Experiment | Verifier |
|---|---|
| off W2 `w2_from(px, dilate(w, s), 2 * s);` | ✗ postcondition `dilate_from(w, s).len() == 16` · ✗ postcondition `#[trigger] dilate_from(w, s)[c] >= px[c]` · ✘ `dilate_from(old(w), old(s)).len() == 16` |
| probe `assert(dilate_from(px, 1) == dilate_from(dilate(px, 1), 2));` | ✓ known |
| off W2 `w2_from(px, px, 1);` | ✗ postcondition `dilate_from(px, 1)[c] >= px[c]` |

The exercise puts these together: `has_width` is W2's invariant with the window width in it,
`lemma_wsum_concat` is R1, `lemma_width_one` is R3 + R2, `lemma_round_window` is R3 + R4 + W1,
and `lemma_scan_from` is R5 + W2.

## Traps

- **An induction straight from `v` does not go through** (W2). `scan_from(v, 1)` becomes
  `scan_from(round(v, 1), 2)`: the next call is about another vector. State the lemma for any `w`
  with the invariant at offset `d`.
- **The measure must stay `>= 0` at the call** (R5). `d` jumps to `2 * d`, so `32 - d` can be
  negative at the call: "could not prove termination". Use `scan_from`'s own `64 - d`.
- **`wsum(v, l, l + 1)` is not `v[l]` by itself** (R2): the inner `wsum(v, l, l)` needs its own
  mention.
- **`lemma_wsum_concat` has a `requires`** (W1). For a lane with `l < d - 1` the point `l - d + 1`
  is negative, below the window's start at lane 0, so call it only when the lane adds.
- **`first(l, d)` is a clamp.** For `l >= d` you know `first(l, d) == l - d + 1` and
  `first(l - d, d) == first(l, 2 * d)`; the verifier sees both by itself (they are linear), so no
  case analysis on `first` is needed beyond `l >= d`.
- **`has_width` is a hole in the problem.** While it is `true // TODO`, the milestones that
  mention it say nothing, and `warp_scan` cannot use them.
- **`reveal_with_fuel`, `compute` and `compute_only` are banned.** With fuel 6 for `scan_from`
  and 33 for `wsum` the verifier unrolls everything, and `assert(…) by (compute_only)` evaluates
  each lane's sum by brute force; the exercise is the invariant.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about every range, for a last-peeling fn | two points: `decreases hi - lo` and `if lo < hi { lemma(…, lo, hi - 1); }`; three points `lo <= mid <= hi`: `decreases hi - mid` and `if mid < hi { lemma(…, lo, mid, hi - 1); }` (under `if lo < hi` the call at `mid == hi` fails `mid <= hi` and termination) | R1 |
| unfold one level more | `assert(f(inner args) == value);` naming the folded term | R2 |
| a `forall` over lanes, lemma per lane | `assert forall\|l: int\| 0 <= l < N implies #[trigger] w[l] == … by { … }` | R3 |
| entries of `Seq::new(n, f)` | nothing: `len == n` and `s[i] == f(i)` for `0 <= i < n` are known | R4 |
| recursion where the argument doubles below `K` | `decreases 2 * K - d` (stays `> 0` after the jump) | R5 |
| a lemma whose `requires` holds in one case | `if case { lemma(…); }` inside the `assert forall` block | W1 |
| a claim about a recursion from a fixed start | a lemma for any state with an invariant, called at the start | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
