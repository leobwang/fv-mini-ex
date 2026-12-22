# H151 · OctoMap-style log-odds raytrace update, all octants: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics (`fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` with
`push` and `set`, `spec fn`, `proof fn`) and
[M270](../../../medium/22_robot_control_software/M270_bresenham_first_octant/cheatsheet.md): the walk
in the first octant, its error term, products multiplied out by `nonlinear_arith`. **New here:** a walk in any
direction; two inputs that swap roles; flat indices of a 2-D map; an update stated for all cells at
once; a loop invariant over an `exists`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H151` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | a missing invariant; in a lemma with two cases, the case that has no step yet (R4) |
| precondition not satisfied | the `requires` of the called function (for `l[j]`: `j < l.len()`) is not known at the call | restate the fact in the invariant (R2), or call the lemma that gives it first (R5) |
| invariant not satisfied before loop | the invariant is false, or not known, at the first `i` | a window that is false for an empty loop, or a product with 0 (R3) |
| invariant not satisfied at end of loop body | invariant + body do not give the invariant for `i + 1` | a product step (R3), or the step from `k` to `k + 1` of an `exists` (R7) |
| assertion failed on an `assert forall … by { … }` | the body does not prove the claim for an arbitrary value | the missing lemma call. In W2 the tree marks the case it is for with `✘`; in W1 the tree is one equation without a mark, and the case is the seat whose number was written |
| assertion failed on an `assert … by (nonlinear_arith)` | the fact does not follow from its own `requires` | add the ranges of the factors to that `requires` (R4) |
| possible arithmetic underflow/overflow | an exec `+`, `-` or `*` may leave its type's range | the right branch (R1), a bound on the product (R5), a range for the entry read (R6) |
| Could not automatically infer triggers for this quantifier | a `forall` whose body has only an `exists` in it, not a function of its variables | put the `exists` in a named spec fn (R7) |
| note: function body check: not all errors may have been reported (also: while loop, for any loop) | Verus listed only the first failures of that function or loop | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, a cast as
`clip(u32, …)`, a value it has no name for as `tmp%` or `tmp%%`, and limits in decimal: `4294967296`
is `2^32` and `18446744073709551616` is `2^64`. For a `usize` computation both may appear, because Verus
checks the 32-bit and the 64-bit size. `old(n)` is the parameter `n` as passed. For a `&mut` parameter `v`,
`mut_ref_current(old(v))` is `old(v)` and `mut_ref_future(old(v))` is `final(v)`.

---

## Part 1 · `ray_cells`

Statement: return the cells of the ray from `s` to `e`, in order. There is one per step along the
major axis, `e` is not among them, and cell number `i` satisfies `ray_cell(s, e, i, x, y)`: it lies
`i` steps from `s` along the major axis, and its steps along the minor axis are what M270's rule
`nearest` picks for column `i`.

**R1 · a direction as a branch** changes the **goal**: the difference of two `u32` values may be
negative, so the code asks for the direction first. Each branch then has its own overflow goal, and it is
proved from the facts of that branch. The spec fn branches in the same way, so the result needs no proof
text. Placeholders: `up: bool`, the start floor `f0: u32`, the number of floors `k: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `up ==> f0 + k <= 200,` | ✗ overflow `if up { f0 + k } else { f0 - k }` · ✘ `f0 + k < 4294967296` |
| off R1 `!up ==> k <= f0,` | ✗ overflow `if up { f0 + k } else { f0 - k }` · ✘ `0 <= f0 - k` |
| probe `let bad: u32 = f0 - k;` | ✗ overflow `let bad: u32 = f0 - k;` · ✘ `0 <= f0 - k` |

**R2 · roles restated in the invariant** change the **context** inside the loop. A tuple `if` names the
larger and the smaller input. Before the loop the verifier knows how the names relate to the inputs;
inside it knows nothing about them (loop isolation), although no line changes them. One equation
between tuples brings it all back. Placeholders: `p q: u32`, `(long, short)`.

| Experiment | Verifier |
|---|---|
| off R2 `(long, short) == if p >= q { (p, q) } else { (q, p) },` | ✗ overflow `let rest = if p >= q { p - i } else { q - i };` · ✘ `0 <= p - i` |
| probe `assert(short <= long);` | ✓ known |

**R3 · an error term with variable rates, and a loop that may be empty** change the **goal list**. This
is M270's error term with both rates variable. In the guide `b` litres flow in per tick and a bucket holds
`n >= b`; `m` counts the buckets carried away, and `level` is what is left. The equation says what `level`
means, the window that the correction comes in time, `m <= i` that `m + 1` fits. Two details are new.
For `n == 0` the loop does not run, but the invariant must still hold before it, and `level < 0` is
false. Under `n > 0 ==>` the window claims nothing then, and in the body `i < n` gives `n > 0`. And
`b * 0` is a product too: the verifier does not always see that it is 0. Placeholders: `n b: u32`,
`m: u32`, `level: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(level < n);` | ✗ unknown |
| off R3 `assert(b * 0 == 0 && n * 0 == 0);` | ✗ invariant on entry `level == b * i - n * m` |
| off R3 `m <= i,` | ✗ overflow `m = m + 1;` · ✘ `m + 1 < 4294967296` |
| off R3 `level == b * i - n * m,` | ✗ postcondition `n > 0 ==> n * m <= b * n < n * m + n` |
| off R3 `n > 0 ==> level < n,` | ✗ overflow `level = level + b as u64;` · ✗ postcondition `n > 0 ==> n * m <= b * n < n * m + n` · ✘ `level + clip(u64, b) < 18446744073709551616` |
| off R3 `assert(b * (i + 1) == b * i + b) by (nonlinear_arith);` | ✗ invariant maintained `level == b * i - n * m` |
| off R3 `assert(n * (m + 1) == n * m + n) by (nonlinear_arith);` | ✗ invariant maintained `level == b * i - n * m` |

The window and the test belong together. Here the invariant excludes `level == n`, so the test that
triggers the correction is `>=`. A window that includes its upper end goes with `>`. The exercise's window
lies around zero, as in M270, and `nearest` states it: `err` is the expression that `nearest` bounds, with
its factor 2 and its sign, so read off there how `err` changes when the column grows by one and when the
minor count grows by one, and which end of the window is strict. Whether the assert about `b * 0` is needed depends on
other lines of the file; the exercise's reference solution also passes without it.

**R4 · cancelling a factor in an inequality** changes the **goal list**, then the **context**: every
`requires` of the assert is a goal at that point, and the fact is proved from them alone. From
`w * q <= b * i` and `i < w` it follows that `q <= b`, but only with the signs and ranges of the
factors, so these go into the `requires` too. Placeholders: `w q b i: int`.

For an equation the step needs both windows and no more: if `w * q` and `w * q2` both lie less than `w` below
the same `t`, they are less than `w` apart, so `q == q2`. The guide states the window as a spec fn,
`boxes(w, t, q)`: `q` is the number of full boxes that `t` items give, `w` items to a box. The step sees
through the name, so nothing has to be unfolded by hand. In the exercise that holds for `nearest` too, here
and in the milestone `lemma_minor_bound`. Placeholders: `w t q q2: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(q <= b);` | ✗ unknown |
| probe `assert(q <= b) by (nonlinear_arith) requires w * q <= b * i;` | ✗ unknown |
| off R4 `assert(q <= b) by (nonlinear_arith) requires 0 <= b, 0 <= i < w, w * q <= b * i;` | ✗ postcondition `q <= b,` |
| probe `assert(q == q2);` | ✗ unknown |
| probe `assert(q == q2) by (nonlinear_arith) requires boxes(w, t, q);` | ✗ unknown |
| off R4 `assert(q == q2) by (nonlinear_arith) requires boxes(w, t, q), boxes(w, t, q2);` | ✗ postcondition `q == q2,` |

## Part 2 · `integrate_beam`

Statement: every cell of the ray gets `clamp(old + MISS)`, the cell `e` gets `clamp(old + HIT)`, every
other cell keeps its entry, and all entries stay in `L_MIN ..= L_MAX`. The ensures says this for each
cell `(x, y)` of the map through `at(l, w, x, y)`, the entry `y * w + x`.

### One cell of a flat map

**R5 · a flat index** changes the **context** by product facts that the verifier does not find alone.
Seat `c` of row `r` has number `r * w + c`. It is below `w * h`; two seats with the same number are the
same seat, because the columns differ by less than `w`; and in exec code the product `r * w`
needs a bound of its own, or it may overflow before `c` is added. Once the rows are equal, equal
columns are linear and need no step. Placeholders: `w h r c r2 c2: int`, in exec code `w h r c: u32`
with `w, h <= 500`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(0 <= r * w + c < w * h) by (nonlinear_arith) requires 0 <= c < w, 0 <= r < h;` | ✗ postcondition `0 <= seat_no(w, r, c) < w * h` · ✘ `tmp%% < tmp%%` |
| probe `assert(r == r2 ==> c == c2);` | ✓ known |
| off R5 `assert(r == r2) by (nonlinear_arith) requires 0 <= c < w, 0 <= c2 < w, r * w + c == r2 * w + c2;` | ✗ postcondition `r == r2,` · ✗ postcondition `c == c2,` · ✘ `old(r) == old(r2)` |
| off R5 `assert(r * w <= 500 * 500) by (nonlinear_arith) requires r < h, h <= 500, w <= 500;` | ✗ overflow `r * w + c` · ✘ `clip(u32, r * w) + c < 4294967296` |

**R6 · a capped update** changes the **context** and the **goal list**. "Every entry is at most 200" in
`requires` is known at the entry that is read, so `v[j] + d` fits the type. The same `forall` in
`ensures` is a goal for the new entry, and the cap proves it; the other entries did not change.
Placeholders: `v: &mut Vec<u8>`, `j: usize`, `d: u8` with `d <= 50`.

| Experiment | Verifier |
|---|---|
| off R6 `forall\|k: int\| 0 <= k < old(v).len() ==> #[trigger] old(v)[k] <= 200,` | ✗ overflow `let x = v[j] + d;` · ✗ postcondition `forall\|k: int\| 0 <= k < final(v).len() ==> #[trigger] final(v)[k] <= 200` · ✘ `tmp% + d < 256` |
| off R6 `let x = if x > 200 { 200 } else { x };` | ✗ postcondition `forall\|k: int\| 0 <= k < final(v).len() ==> #[trigger] final(v)[k] <= 200` · ✘ `(mut_ref_future(old(v))).view().index(k) <= 200` |

### The cells visited so far

**R7 · an `exists` under a name** changes the **goal**: "door `d` is among the first `k + 1` visits"
splits into "among the first `k`, or it is visit number `k`". From `k` to `k + 1` the old witness still
works, and the verifier sees that. For visit number `k` it needs the witness `i = k`, and it takes only a
witness for which the term `visit(list, k, d)` has been mentioned. The name matters as well: the invariant and
the step about it must use the same spec fn. Placeholders: `list: Seq<(u32, u32)>` of pairs (door,
minute), `k d: int`, `visit(list, i, d)`, `visited(list, k, d)`.

| Experiment | Verifier |
|---|---|
| probe `assert(visited(list, k, d) ==> visited(list, k + 1, d));` | ✓ known |
| probe `assert(d == list[k].0 ==> visited(list, k + 1, d));` | ✗ unknown |
| off R7 `assert(d == list[k].0 ==> visit(list, k, d));` | ✗ postcondition `visited(list, k + 1, d) <==> visited(list, k, d) \|\| d == list[k].0` · ✘ `visited(old(list), old(k) + 1, old(d))` |

### Worked combinations

**W1 · R5 + R6:** write one seat of a hall and say what happened to every seat `(r2, c2)`. The write
needs the index in range. The assert forall then takes an arbitrary seat: if its number is
the one written, it is the same seat; otherwise `set` left it alone.

| Experiment | Verifier |
|---|---|
| off W1 `proof { r5_range(w as int, h as int, r as int, c as int); }` | ✗ precondition `hall.set(j as usize, x);` · ✗ assertion `assert forall\|r2: int, c2: int\| 0 <= r2 < h && 0 <= c2 < w implies #[trigger] seat_in(hall@, w, r2, c2)` |
| off W1 `r5_same(w as int, r2, c2, r as int, c as int);` | ✗ assertion `assert forall\|r2: int, c2: int\| 0 <= r2 < h && 0 <= c2 < w implies #[trigger] seat_in(hall@, w, r2, c2)` |

**W2 · R6 + R7:** go through a list of visits and add 1 to the counter of each door on it. The invariant
compares every counter with `old(doors)` through `visited(…, k, …)`; the assert forall after the write
moves that spec fn from `k` to `k + 1`. "No door is listed twice" is needed, or a second visit would find
a counter that already went up.

| Experiment | Verifier |
|---|---|
| off W2 `forall\|i: int, j: int\| 0 <= i < j < list.len() ==> #[trigger] list[i].0 != #[trigger] list[j].0,` | ✗ invariant maintained `forall\|d: int\| 0 <= d < doors.len() ==> #[trigger] doors[d] == old(doors)[d]` |
| off W2 `forall\|d: int\| 0 <= d < doors.len() ==> #[trigger] doors[d] == old(doors)[d] + if visited(list@, k as int, d) { 1int } else { 0 },` | ✗ overflow `doors.set(d, doors[d] + 1);` · ✗ postcondition `forall\|d: int\| 0 <= d < final(doors).len() ==> #[trigger] final(doors)[d]` |
| probe `assert(forall\|d2: int\| visited(list@, k + 1, d2) <==> visited(list@, k as int, d2) \|\| d2 == d);` | ✗ unknown |
| off W2 `r7_grow(list@, k as int, d2);` | ✗ assertion `assert forall\|d2: int\| visited(list@, k + 1, d2)` · ✘ `visited(list.view(), k + 1, d2)` |

In W2 the visit number `k` names its door directly. In the exercise `ray_cell` is a condition on
`(x, y)`, and that only one cell satisfies it for a given number is a fact of its own.

## Traps

- **A ray can be empty.** With `s == e` the loop does not run and `n` is 0. A window that is
  false for `n == 0` is "invariant not satisfied before loop" (R3).
- **A tie of the distances goes to x,** in `ray_len` and in `ray_cell`. Code that builds the cell for y there
  computes the same diagonal, but the verifier would have to be shown that. For the pair `(n, b)`
  alone the tie makes no difference.
- **A tie of two cells goes to the one closer to `s`,** in every direction, because `along` counts from `s`.
  With `>=` in the test on `err`, the window is "not satisfied at end of loop body".
- **The nonlinear step sees only its own `requires`** (R4). For `0 <= m <= b` it needs the window and
  the ranges of `i` and `b`.
- **`c.y * w + c.x` in `u32` or `usize` needs its product bound first** (R5), even though
  1024 * 1024 is small.
- **Casts bind tighter than `*`:** `c.y as usize * w as usize` multiplies two `usize` values.
- **The same `exists` written out twice is two different quantifiers** to the verifier. Written out in
  the invariant and named in the step, it gives "invariant not satisfied at end of loop body". Written
  out inside an `assert forall`, it gives "Could not automatically infer triggers for this
  quantifier". Use one spec fn everywhere (R7).
- **`e` is updated after the loop.** If it goes first, the loop's invariant about the map is false at the start,
  because it compares with `old(l)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a step in either direction | `if up { f0 + k } else { f0 - k }`, and a spec fn with the same branch | R1 |
| larger and smaller of two inputs, also in the loop | `invariant (long, short) == if p >= q { (p, q) } else { (q, p) }` | R2 |
| a window that may be about an empty loop | `invariant n > 0 ==> level < n` | R3 |
| a product after one more step | `assert(b * (i + 1) == b * i + b) by (nonlinear_arith);` | R3 |
| cancel a factor in an inequality | `assert(q <= b) by (nonlinear_arith) requires 0 <= b, 0 <= i < w, w * q <= b * i;` | R4 |
| two counts in one window are equal | `assert(q == q2) by (nonlinear_arith) requires boxes(w, t, q), boxes(w, t, q2);` | R4 |
| a flat index in range | `assert(0 <= r * w + c < w * h) by (nonlinear_arith) requires 0 <= c < w, 0 <= r < h;` | R5 |
| equal flat indices, equal rows | `assert(r == r2) by (nonlinear_arith) requires 0 <= c < w, 0 <= c2 < w, r * w + c == r2 * w + c2;` | R5 |
| an exec product cannot overflow | `assert(r * w <= 500 * 500) by (nonlinear_arith) requires r < h, h <= 500, w <= 500;` | R5 |
| one write, stated for all cells | `assert forall\|r2: int, c2: int\| … implies … by { if seat_no(…) == j { r5_same(…); } }` | W1 |
| "among the first k" in an invariant | `spec fn visited(…, k: int, d: int) -> bool { exists\|i: int\| i < k && visit(list, i, d) }` | R7 |
| its step from `k` to `k + 1` | `assert forall\|d2: int\| visited(list@, k + 1, d2) <==> visited(list@, k as int, d2) \|\| d2 == d by { … }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
