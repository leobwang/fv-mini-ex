# H085 · Slotted page delete and compaction: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants,
`u8`/`u16`/`usize`, `Vec` and its view `v@`, `v.set`, `spec fn`, `proof fn`, `forall`,
`assert forall … implies … by { … }`; `&mut` parameters with `old(p)` (the value when the function
is called) and `final(p)` (the value when it returns); the slotted page, the le16 decode (M157),
and M158's writer with a frame clause (an `ensures` that says which bytes a write leaves
unchanged). **New here:** induction in a `proof fn` over a prefix sum, also over two sequences; a
`forall` whose trigger sits in its guard; `=~=` for a sequence `==` hidden inside a spec fn;
`v.clone()` and a ghost snapshot (`let ghost`, a value that exists only for the proof); a loop
invariant packed into one spec fn with the loop body as its own fn; a frame lemma for a
predicate defined by a `forall`; a `forall` over pairs of indices, with a trigger of two terms.

**The page (frozen in the exercise).** A page `p` is `PAGE = 128` bytes; `le16(p, k)` is
`p[k] + 256 * p[k + 1]`. The header holds `nslots = le16(p, 0)` and `free_end = le16(p, 2)`. Slot
`i` is 4 bytes at `HDR + 4 * i` (`HDR = 4`): `slot_off(p, i)` and `slot_len(p, i)`. Record `i` is
`p[off .. off + len)`. New here: `off == 0` marks a **deleted** slot (no record starts in the
header), and a slot with `off != 0` is **live**. `live_prefix(p, k)` sums the `len` of the live
slots among `0 .. k-1`, and `live_bytes(p) = live_prefix(p, nslots)`. `wf_d(p)`: `PAGE` bytes, the
directory ends at or below `free_end <= PAGE`, every live record lies in `[free_end, PAGE)`, and
`live_bytes(p) <= PAGE - (HDR + 4 * nslots)`. Delete only clears an `off`; compaction packs the
live records against `PAGE`, keeping every slot number:

```
before:  | hdr | slot 0 … slot n-1 |      free      | rec 2 | (dead bytes) | rec 0 | (dead) |
after:   | hdr | slot 0 … slot n-1 |          free (one gap)         | rec 2 | rec 0 |
                                  HDR+4n                   PAGE - live_bytes        PAGE
```

`compacted(p, q)` is the postcondition: `wf_d(q)`, `disjoint(q)` (for live slots `j < k`, one
record ends at or before the other starts: no two records share a byte), the same `nslots`,
`free_end(q) == PAGE - live_bytes(p)`, deleted slots stay deleted, and every live slot keeps its
`len` and its bytes. Disjoint records whose lens sum to `PAGE - free_end(q)`, all inside
`[free_end(q), PAGE)`, fill that range exactly: that is the "one gap" of the picture. `wf_d` does
not ask for `disjoint`; compact must establish it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H085` checks that.
To try a checkpoint on the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, with a second location inside a spec fn (a line of `wf_d` or `compacted`) | that conjunct of the predicate is the part not proved | the step for that conjunct: an `assert forall` (R3), a lemma call (R2) |
| precondition not satisfied (at a call to your fn or lemma) | the callee's `requires` is not known at the call; the second location is the clause | the fact that gives it: an invariant conjunct (R6), a lemma (W1), an `=~=` (R4) |
| precondition not satisfied (at `p[k]` or `v.set`, pointing into `std_specs/vec.rs`) | an index not known to be in range | the length or bound, in `inv` or a `requires` |
| possible arithmetic underflow/overflow (at `cur - len`, `cur - 1`) | the subtraction may go below 0 | the bound from a prefix lemma (W2) |
| assertion failed (at an `assert forall … by`) | the block does not prove the body for an arbitrary index | the step inside the block that fires the old `forall` (R3, W1), or an `=~=` (R4) |
| postcondition not satisfied on a `proof fn` with a recursive spec fn | the induction step is missing | the recursive call (R1, R2) |
| note: recommendation not met (at a `subrange` or an index such as `q[k]`) | not an error by itself: a bound not known at that spot | nothing, or the real error's fix |
| trigger does not cover variable k (before verification, at a `forall\|j, k\|`) | no `#[trigger]` term mentions `k` | mark a second term that mentions `k`; the marked terms together form one trigger (R7) |
| NOTE: Verus failed to prove an assertion even though all of its sub-assertions succeeded | the solver lost its way in a large query; each part alone is provable | split the query: put the proof in a lemma, or state the goal as one predicate (`compacted`) |
| Resource limit (rlimit) exceeded (on a `while loop` or a function body) | the query is too large for the limit | the same: a step fn for the loop body (R6), a lemma for the end |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`,
`final(p)` as `mut_ref_future(old(p))` and `old(p)` as `mut_ref_current(old(p))`.

---

## Part 1 · `delete`

Statement: given a page with `wf_d` and a live slot `i < nslots`, set slot `i`'s `off` to 0. The
new page is `wf_d`, has the same `nslots` and `free_end`, slot `i` is deleted, and every other slot
keeps its `off`, its `len`, and (if live) its record bytes. One `write_u16` does it; the ensures
about the other slots then hold with no step. What needs you is `wf_d`'s forall (R3) and its
live-bytes bound, which comes from the milestone `lemma_live_subset`, an induction over two
sequences (R2). R1, the same induction over one sequence, comes first because R2 builds on it;
delete does not use it. The exercise uses R1 only in compact (`lemma_live_prefix_le`, called in
`step`: W2).

### Induction over a prefix sum

**R1 · a recursive call in a `proof fn`** changes the **context**: with `decreases n`, the call on
`n - 1` is the induction hypothesis. The recursive spec fn unfolds one level by itself at a term
that appears (here `taken(r, n)` in the ensures, when `n > 0`: the probe), and the hypothesis plus
that unfolding give the ensures. Placeholders: the guide's rack count `taken(r, m)` (nonzero bytes
among `r[0 .. m)`), `0 <= k <= n`. In the exercise this is `lemma_live_prefix_le` with
`live_prefix`.

| Experiment | Verifier |
|---|---|
| probe `assert(taken(r, n) == taken(r, n - 1) + if r[n - 1] != 0 { 1int } else { 0int });` | ✓ known |
| off R1 `r1_taken_le(r, k, n - 1);` | ✗ postcondition `taken(r, k) <= taken(r, n),` |

**R2 · the same induction over two sequences**, with a `forall` in the `requires`, changes the
**context** the same way. "Every position nonzero in `s` is nonzero in `r`" gives `taken(s, n) <=
taken(r, n)`. The recursive call's `requires` (the `forall` up to `n - 1`) follows from the
caller's with no step, and at position `n - 1` the unfolded terms fire the `forall`. Placeholders:
two racks `r`, `s`. In the exercise this is `lemma_live_subset`: every slot live in `q` is live in
`p` with the same `len`, so `live_prefix(q, n) <= live_prefix(p, n)`. Delete calls it on
`old(p)@` and `p@`; `lemma_finish` calls it on `p` and `q`.

| Experiment | Verifier |
|---|---|
| off R2 `r2_fewer(r, s, n - 1);` | ✗ postcondition `taken(s, n) <= taken(r, n),` |

### The forall of the new page

**R3 · a trigger in the guard**, `forall|k| … && #[trigger] tag(r, k) != 0 ==> …`, changes the
**context** only at the terms `tag(s0, k)` that a line mentions. Inside an `assert forall` for the
new rack, asserting the guard at the **old** rack, `assert(tag(s0, k) != 0);`, is enough: it
mentions the trigger term, so the old `forall` fires at `k` and gives the conclusion there. A
requirement stated byte by byte (`s[k] == s0[k]`, like a frame clause) mentions no such term,
which is why the step is needed. Placeholders: the guide's rack with hooks `tag(r, k) = r[1 + k]`
and `neat(r)`. In the exercise the trigger is `slot_off(p, i) != 0`, and the step inside delete's
`assert forall` is `assert(slot_off(old(p)@, j) != 0);`. Slot `i` itself needs nothing: its guard
is false in the new page.

| Experiment | Verifier |
|---|---|
| probe `assert(neat(s));` | ✗ unknown |
| off R3 `assert(tag(s0, k) != 0);` | ✗ assertion `assert forall\|k: int\| 0 <= k < s[0] && #[trigger] tag(s, k) != 0 implies tag(s, k) >= 10 by {` |

## Part 2 · `compact`

Statement: given a page with `wf_d`, return a new page `q` with `compacted(p@, q@)`. The plan: `q`
starts as `p.clone()`, a cursor `cur` starts at `PAGE`, and one pass per slot copies each live
record to `[cur - len, cur)` and points its slot there; at the end `free_end := cur`. The holes:
the loop invariant `inv` (a spec fn), the milestone fn `step` (one pass), the milestone
`lemma_finish` (the end), and `lemma_placed_frame`. Given: `write_u16`, `copy_bytes`, the
per-slot predicate `moved`, the pair predicate `below(q, k, j)` (slot `k`'s record ends at or
before slot `j`'s starts), the "slots done" predicate `placed` (slots `0 .. i-1` moved, their
records in `[lo, PAGE)`, and for live `j < k < i`, `below(q, k, j)`), and `lemma_placed_extend`.
Each new record `[cur - len, cur)` goes below all earlier ones, which is why `below` holds for
every pair and `disjoint(q)` follows at the end.

### Sequences hidden in spec fns

**R4 · `assert(s =~= t);`** changes the **context** where a sequence `==` sits inside a spec fn
body. A `==` written directly in an `ensures` or `assert` is compared element by element; one
inside a spec fn (`same` here; `moved`, `placed` and `compacted` in the exercise) is not, and is
not known until an `=~=` (or a direct `assert(s == t)`) states it. Casts: in
`v@.subrange(a as int, a + n)` only the first bound needs `as int`; `a + n` in spec code is
already an `int`. Placeholders: `v: &mut Vec<u8>`, a range `[a, a + n)` with `1 <= a`, a write at
0. In the exercise: in `step`,
`assert(q@.subrange(start as int, start + len) =~= p@.subrange(off as int, off + len));` gives
`moved(p@, q@, i)` for `lemma_placed_extend`; in `lemma_placed_frame`, one `=~=` between `q`'s
and `q0`'s record subranges.

| Experiment | Verifier |
|---|---|
| probe `assert(same(v@, old(v)@, a as int, n as int));` | ✗ unknown |
| off R4 `assert(v@.subrange(a as int, a + n) =~= old(v)@.subrange(a as int, a + n));` | ✗ postcondition `same(final(v)@, old(v)@, a as int, n as int),` |

### Copies and snapshots

**R5 · `v.clone()` and `let ghost w0 = w@;`** change the **context**. After
`let mut w = r.clone();` the verifier knows `w@ == r@` (the probe). A ghost snapshot names a
value at one line so that a lemma about "before" and "after" can be called once the value has
changed; a local `Vec` has no `old(…)`. Placeholders: a rack `r`, its copy `w`, the guide's lemma
`r3_freed_keeps_neat(s0, s)`. In the exercise: `let mut q = p.clone();` makes `inv` hold at the
start (the untouched bytes are all of `q`), and `let ghost q2 = q@;` before the `free_end` write
lets `lemma_finish(p@, q2, q@, cur as int)` relate the two pages.

| Experiment | Verifier |
|---|---|
| probe `assert(w@ == r@);` | ✓ known |
| off R5 `proof { r3_freed_keeps_neat(w0, w@); }` | ✗ postcondition `neat(w@),` · ✘ `tag(w.view(), k) >= 10` |

### The loop as an invariant and a step

**R6 · a loop invariant packed into one spec fn**, with the loop body as its own fn whose
`requires` is the invariant at `i` and whose `ensures` is the invariant at `i + 1`, changes the
**goal list**. The loop checks only that the invariant holds on entry and that the call keeps
it; the body's proof becomes a separate, smaller verification query. That matters here: with
compact's frame reasoning inline, the loop's query is large enough to hit the resource limit or
fail by bad luck. Placeholders: `count_inv(r, i, c)` and the body fn `r6_bump`. In the exercise
the invariant is `inv(p@, q@, i as int, cur as int)` and the body fn is `step`; the loop also
restates `n == nslots(p@)` for `step`'s `requires`.

| Experiment | Verifier |
|---|---|
| off R6 `count_inv(r@, i as int, c as int),` | ✗ precondition `c = r6_bump(r, i, c);` · ✗ postcondition `c == taken(r@, r.len() as int),` |

### Pairs of indices

**R7 · a `forall` over two indices**, `forall|j: int, k: int| … ==> …`, needs a trigger that
mentions both. A guard such as `#[trigger] tag(r, j) != 0 && #[trigger] tag(r, k) != 0` marks two
terms, and together they form one trigger: the forall fires where a line mentions both terms.
Marking only one is an error before verification ("trigger does not cover variable k"). A
predicate of both indices, `up(r, j, k)`, is a trigger on its own. To prove such a forall,
write an `assert forall` over the same pair and, in the block, fire the pair fact you have by
mentioning it (`assert(up(r, j, k));`), as in R3. Placeholders: the rack with `distinct(r)`
(two hooks holding tickets hold different ones) and the pair fact `up(r, j, k)` (`tag(r, j) <
tag(r, k)`). In the exercise: `disjoint` is such a forall, proved in `lemma_finish` with
`assert(below(q, k, j));` as the block, and `placed`'s second conjunct is one triggered on
`below(q, k, j)`; `lemma_placed_frame` carries it across a write with
`assert(below(q0, k, j));` (W1's move on a pair).

| Experiment | Verifier |
|---|---|
| probe `assert(distinct(r));` | ✗ unknown |
| off R7 `assert(up(r, j, k));` | ✗ assertion `&& #[trigger] tag(r, k) != 0 implies tag(r, j) != tag(r, k) by {` |

### Worked combinations

**W1 · R3 + R4 in a frame lemma:** a predicate that is a `forall` over per-index facts survives a
change to bytes it does not read. In the `assert forall`'s block, fire the old fact at `j` by
mentioning it (`assert(kept(t0, s, j));`: the predicate itself is the trigger), then add one
`=~=` for the subrange the per-index fact hides (R4). Both steps are needed. In the exercise this
is `lemma_placed_frame` with `placed`/`moved` (records lie in `[hi, PAGE)`, slot entries in
`[HDR, HDR + 4 * i)`); its second `assert forall`, over pairs, needs only the firing move
(`assert(below(q0, k, j));`, R7), since `below` hides no sequence. The same firing move,
`assert(moved(p, q, j));`, proves the single-index `assert forall`s in `lemma_finish`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(kept(t0, s, j));` | ✗ assertion `assert forall\|j: int\| 0 <= j < n implies #[trigger] kept(t, s, j) by {` |
| off W1 `assert(t.subrange(20 + 2 * j, 22 + 2 * j) =~= t0.subrange(20 + 2 * j, 22 + 2 * j));` | ✗ assertion `assert forall\|j: int\| 0 <= j < n implies #[trigger] kept(t, s, j) by {` |

**W2 · R1 + R6, a cursor that moves down:** `cur == cap - taken(r, i)` and the total
`taken(r, r.len()) <= cap` sit in the invariant fn `walk_inv`. In the step fn, R1's lemma at
`i + 1` gives `taken(r, i + 1) <= cap`, so `cur - 1` cannot underflow, and mentioning
`taken(r@, i + 1)` unfolds it one level. In the exercise: `cur == PAGE - live_prefix(p, i)`, the
bound comes from `wf_d`'s live-bytes conjunct, and `proof { lemma_live_prefix_le(p@, i + 1,
nslots(p@)); }` comes before `let start = cur - len;`. The unfolded `live_prefix(p@, i + 1)`
also mentions `slot_off(p@, i)`, which fires `wf_d`'s forall at `i` (`off + len <= PAGE` for the
copy).

| Experiment | Verifier |
|---|---|
| off W2 `proof { r1_taken_le(r@, i + 1, r.len() as int); }` | ✗ overflow `cur - 1` · ✘ `0 <= cur - 1` |
| off W2 `walk_inv(r@, cap as int, i as int, cur as int),` | ✗ precondition `cur = w2_step(r, cap, i, cur);` · ✗ postcondition `cur == cap - taken(r@, r.len() as int),` |

The exercise's `inv` has W2's two cursor facts plus four more: `wf_d(p)`, `q.len() == PAGE`, the
untouched bytes (`q[k] == p[k]` on the header and on `[HDR + 4 * i, cur)`), and
`placed(p, q, i, cur)`. The SKELETON lists what fails without each.

## Traps

- **Delete's forall needs the old one fired** (R3). The trigger is `slot_off(p, i)` inside the
  guard `slot_off(p, i) != 0`, so the step is to assert the guard at `old(p)@`, not the
  conclusion.
- **Delete lowers the live bytes, and the verifier does not see it** without an induction
  (`lemma_live_subset`, R2): the failure points at `wf_d`'s last conjunct.
- **A sequence `==` inside a spec fn is not compared element by element** (R4). `moved`,
  `placed` and `compacted` all hide one; the `=~=` goes where the fact is first needed.
- **The cursor subtraction underflows** unless `live_prefix(p, i + 1) <= live_bytes(p)` is known
  (W2). `lemma_live_prefix_le` at `i + 1` gives it, and the unfolding it triggers also fires
  `wf_d`'s forall at slot `i`.
- **Keep the loop body in `step`** (R6). Inline, the loop's single query carries every frame fact
  of `copy_bytes` and `write_u16` and gets slow and fragile; the same goes for the end of compact,
  which is why `compacted` is one predicate proved in `lemma_finish`.
- **A two-index forall needs both indices in its trigger** (R7). In `lemma_finish`'s
  `assert forall` for `disjoint(q)`, mark both guard terms `slot_off(q, j) != 0` and
  `slot_off(q, k) != 0`. Its block needs only `assert(below(q, k, j));`: the liveness in `p`
  that `placed`'s pair forall asks for is already known from the `assert forall` for `wf_d(q)`,
  if its conclusion states `slot_off(p, j) != 0`.
- **The `free_end` write touches bytes 2 and 3**, below `HDR`. That is why `lemma_placed_frame`'s
  unchanged region starts at `HDR`: the frame lemma also carries `placed` across that last write.
- **Casts.** `start as u16` and `cur as u16` are exact because `start <= cur <= PAGE` is known
  (`inv`'s bounds). `nslots(p@)` is already an `int`; a `usize` loop index needs `i as int` in
  spec code, while `i + 1` is already an `int`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a prefix sum | `proof fn l(…, n: int) … decreases n { if k < n { l(…, n - 1); } }` | R1 |
| the same over two sequences | `requires forall\|j\| 0 <= j < n && #[trigger] f(s, j) != 0 ==> …` and the call on `n - 1` | R2 |
| fire a forall whose trigger is in its guard | `assert(slot_off(old(p)@, j) != 0);` (the guard, at the old value) | R3 |
| a subrange `==` that a spec fn hides | `assert(q@.subrange(a as int, a + n) =~= p@.subrange(b as int, b + n));` (only the first bound of each needs `as int`) | R4 |
| copy a `Vec` | `let mut q = p.clone();` (then `q@ == p@`) | R5 |
| name a value for a later lemma | `let ghost q2 = q@;` then `proof { lemma(…, q2, q@, …); }` | R5 |
| a loop invariant as one predicate | `invariant inv(p@, q@, i as int, cur as int),` and `cur = step(&mut q, p, i, cur);` | R6 |
| a forall over pairs of indices | `forall\|j: int, k: int\| 0 <= j < k < n && #[trigger] f(q, j) != 0 && #[trigger] f(q, k) != 0 ==> …`; prove it with `assert forall … by { assert(below(q, k, j)); }` | R7 |
| a forall-defined predicate across a write | `assert forall\|j\| 0 <= j < i implies #[trigger] moved(p, q, j) && … by { assert(moved(p, q0, j)); … =~= … }` | W1 |
| a cursor that moves down without underflow | `proof { lemma_live_prefix_le(p@, i + 1, nslots(p@)); }` before `cur - len` | W2 |
| a `usize` into a `u16` field | `write_u16(q, s, start as u16)`: exact when `start <= PAGE` is known | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
