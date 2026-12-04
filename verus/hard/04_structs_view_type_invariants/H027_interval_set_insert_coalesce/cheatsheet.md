# H027 · Interval set: insert with coalescing: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R6 is
`r6_even_side` inside `mod street`; W1 is `w1_push`, W2 is `w2_tally`). Toggle its step, save, and
watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, loop isolation (M037 R3: inside a loop body only the invariant is known), `Vec` and
`v@`, `Seq` `push`/`subrange`, `spec fn`, `proof fn`, `forall`/`exists`; Rust modules with private
fields; `impl View` and `self@` (E088); `use_type_invariant` (E089); what a type invariant must
allow and rule out (E090); and M059: an `ISet<int>` view built with `ISet::new`, a named membership
predicate as the trigger of an `exists`, and a witness assert that proves such an `exists`.
**New here:** proving two `ISet`s equal pointwise with `assert forall … by`, `choose` to name the
witness of a known `exists`, reshaping a prefix as a `push`, an equation between unions as a loop
invariant (and the regroup that lets it be used), a provenance invariant, and building a
type-invariant value in a local `Vec` with the invariant kept as a loop invariant.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H027` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| assertion failed on an `assert forall … by`, ✘ on `….contains(x)` of both sides | for some `x` one side's membership was not proved from the other's | a witness inside `by { }`: `choose` for an `exists` you know (R2), an assert for one you must prove (R1) |
| assertion failed on `A =~= B` for two `ISet`s, with `datatype is opaque here` in the tree | the element-by-element comparison needs a witness or an equation that never fires | `assert forall … by` (R1), or regroup so a known equation applies (R4) |
| postcondition not satisfied on a lemma's `ensures` about a prefix `s.subrange(0, k + 1)` | a fact proved for `t.push(p)` was not matched to the prefix | `assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));` (R3) |
| invariant not satisfied at end of loop body, on an equation between unions | the invariant's equation (from the start of the body) was never used | assert the new left side regrouped so the old left side appears (R4) |
| invariant not satisfied before loop, on a separation or `valid(out@)` invariant of phase 3 | phase 2 left a pair that touches what comes next, or did not record where it came from or its bounds; or phase 1 copied an interval that ends at `lo` | merge touching intervals (`<= hi`); copy only `iv[k].1 < lo`; keep the provenance invariants (R5), with their guards, and `cur_lo <= lo`, `hi <= cur_hi` |
| constructed value may fail to meet its declared type invariant | the struct literal's goal `inv` of the new value is not known; the tree shows `tmp%` (the new value) | keep the invariant of the local `Vec` as a loop invariant (R6) |
| precondition not satisfied on `self.iv[i]` inside a loop | the loop body forgot `s == self.iv@` or `n == s.len()` (loop isolation) | restate them in the invariant |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, `x@` as
`x.view()` and `seq![p]` as `empty().push(p)`; `old(x)` is `x` as passed in.

---

## Part 1 · `copy_before` (milestone)

Statement: copy every interval of `iv` that ends before `lo` (`iv[k].1 < lo`) into a new `Vec`, and
return it with the first index `r.1` that does not. The ensures: the copy is the prefix
`iv@.subrange(0, r.1)`, every interval before `r.1` ends before `lo`, and the interval at `r.1` (if
any) does not. This is phase 1 of `insert`.

No new entry: a copy loop whose invariant is "`out` is the prefix `s[0..i]`" plus the scan
invariant "every interval so far ends before `lo`" (M059 R2, M037 R7). Here and below, `s[0..i]`
is short for `s.subrange(0, i)`, the first `i` entries of `s`; it is not Verus syntax, so in code
write `s.subrange(0, i as int)`. The interval that ends
**at** `lo` is not copied: it touches `[lo, hi)` and must merge in phase 2.

## Part 2 · `lemma_cov_push` (milestone)

Statement: `cov(s.push(p)) == cov(s).union(span(p.0, p.1))`. Pushing an interval adds exactly its
integers to the coverage. `span(a, b)` is `ISet::new(|x| a <= x && x < b)`.

### Two sets, compared element by element

**R1 · `assert forall|x: int| A.contains(x) == B.contains(x) by { … }`** changes the **goal**: it
proves the `ISet` equation one element at a time. Inside `by { }`, `x` is a fixed integer, so a line
can name a witness for that `x`, as M059's witness assert does. Plain `A =~= B` asks the same
question but leaves no place for the witness, and when one side's membership is an `exists` it
fails. Placeholders: a bus route is a `Seq` of legs `(from, to)`; `serves(leg, x)` says the leg
starts or ends at stop `x`; `stops(s)` is the `ISet` of every stop some leg serves (an `exists`, like
`cov`); `ends(leg)` is the two stops of one leg.

| Experiment | Verifier |
|---|---|
| probe `assert(stops(seq![leg]) =~= ends(leg));` | ✗ assertion `assert(stops(seq![leg]) =~= ends(leg));` |
| off R1 `assert(serves(seq![leg][0], x));` | ✗ assertion `assert forall\|x: int\| stops(seq![leg]).contains(x) == ends(leg).contains(x) by {` · ✘ `ends(leg).contains(x)` · ✘ `stops(empty().push(leg)).contains(x)` |

### Naming the witness of a known `exists`

**R2 · `let i = choose|i: int| 0 <= i < s.len() && #[trigger] serves(s[i], x);`** changes the
**context**: when an `exists` is known (here `stops(s).contains(x)`, inside an `implies`), `choose`
names an index that satisfies its body, and the next lines can use `i`. Write the body exactly as the
`exists` writes it, trigger included. For the route one leg longer the witness is the same index,
since `s.push(leg)[i]` is `s[i]`: assert it. Placeholders: `r2_grow` proves
`stops(s).subset_of(stops(s.push(leg)))`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|i: int\| 0 <= i < s.len() && serves(s[i], x));` | ✓ known |
| off R2 `assert(serves(s.push(leg)[i], x));` | ✗ assertion `assert forall\|x: int\| stops(s).contains(x) implies stops(s.push(leg)).contains(x) by {` |

The probe shows that the `exists` is known; what is missing without the step is a term for the
longer route's `exists`, and only a named `i` can give one.

### Worked combination

**W1 · R1 + R2:** adding one leg adds exactly its two stops. Pointwise (R1); an old stop keeps its
index (R2's `choose` and assert); a stop of the new leg has the witness `s.len()`, the last index.
Only the two directions into the longer route need a line: the way back is found by the verifier.

| Experiment | Verifier |
|---|---|
| off W1 `assert(serves(q[i], x));` | ✗ assertion `assert forall\|x: int\| stops(q).contains(x) == stops(s).union(ends(leg)).contains(x) by {` · ✘ `stops(s).union(ends(leg)).contains(x)` · ✘ `stops(q).contains(x)` |
| off W1 `assert(serves(q[s.len() as int], x));` | ✗ assertion `assert forall\|x: int\| stops(q).contains(x) == stops(s).union(ends(leg)).contains(x) by {` · ✘ `stops(s).union(ends(leg)).contains(x)` · ✘ `stops(q).contains(x)` |

`lemma_cov_push` is W1 with `in_iv` for `serves` and `span(p.0, p.1)` for `ends(leg)`. Ask for the
new interval's witness under `if in_iv(p, x)`, the case where it is one.

## Part 3 · `lemma_cov_prefix` (milestone)

Statement: for `0 <= i < s.len()`,
`cov(s.subrange(0, i + 1)) == cov(s.subrange(0, i)).union(span(s[i].0, s[i].1))`: the push fact of
Part 2, for a prefix of `s` one entry longer. Both scans of `insert` call it once per pass.

**R3 · `assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));`** changes the **context**. A
fact proved about `t.push(p)` is about that term only, and the verifier does not see by itself that
the prefix one entry longer **is** such a push. The `=~=` compares the two element by element; after
it the push fact applies to the longer prefix. Placeholders: `r3_prefix` calls W1's lemma (any
lemma stated on `t.push(p)` is used the same way).

| Experiment | Verifier |
|---|---|
| probe `assert(stops(s.subrange(0, k).push(s[k])) == stops(s.subrange(0, k)).union(ends(s[k])));` | ✓ known |
| off R3 `assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));` | ✗ postcondition `stops(s.subrange(0, k + 1)) == stops(s.subrange(0, k)).union(ends(s[k])),` |

The probe shows the lemma's fact, stated on the push; the step is what connects it to the prefix.

## Part 4 · `insert`

Statement: `IntervalSet` holds a private `Vec` `iv` of pairs `(lo, hi)` of `u64`, each the half-open
interval `[lo, hi)`. Its view is `cov(iv@)`, the `ISet<int>` of every integer in some interval. The
frozen invariant `valid(iv@)`: every `lo < hi`, and for `i < j`, `iv[i].1 < iv[j].0` (sorted,
disjoint, never touching). `insert(lo, hi)`, for `lo < hi`, returns a new `IntervalSet` `r` with
`r@ == self@.union(span(lo, hi))`. Intervals that overlap `[lo, hi)` or touch it merge with it into
one. `r`'s list is built in a local `Vec` `out` in three phases and the struct is constructed once.

### The running equation (phase 2)

**R4 · regroup an equation between unions.** An equation in the context, `a.union(b) == c.union(e)`,
is used only where one of its sides appears as a term. A goal about `a.union(b.union(d))` is proved
by splitting every union into its parts, so `a.union(b)` never appears and the equation is never
used. Asserting the goal's left side regrouped, `a.union(b.union(d)) == a.union(b).union(d)`,
changes the **context**: it puts the term `a.union(b)` in play, and the rest follows. Placeholders:
any five `ISet<int>`s.

| Experiment | Verifier |
|---|---|
| probe `assert(a.union(b.union(d)) =~= c.union(e.union(d)));` | ✗ assertion `assert(a.union(b.union(d)) =~= c.union(e.union(d)));` |
| off R4 `assert(a.union(b.union(d)) == a.union(b).union(d));` | ✗ postcondition `a.union(b.union(d)) == c.union(e.union(d)),` |

In `insert`, phase 2 keeps `cov(out@).union(span(cur_lo, cur_hi))` equal to
`cov(s[0..i]).union(span(lo, hi))`. A pass merges `s[i] = (a, b)` (`let (a, b) = self.iv[i];`)
and replaces `span(cur_lo, cur_hi)` by `span(min, max)`, which is the old span united with
`span(a, b)` only because the two overlap or touch: `a <= hi <= cur_hi` (the loop test and
`hi <= cur_hi`), and `b >= s[i0].1 >= lo` (`valid(s)` for `i0 <= i` and copy_before's fact about
`s[i0]`), with `cur_lo` either `lo` or `s[i0].0` (R5). That is why phase 2 keeps `hi <= cur_hi`
and restates `valid(s)`: without `hi <= cur_hi` the regroup assert fails ("assertion failed"), and
without `valid(s)` so do both provenance invariants. `cur_lo <= lo` is not needed by the regroup
(dropping it leaves the assert passing); it is needed after the loop, where `cur_lo < cur_hi` is
otherwise unknown and phase 3's `valid(out@)` is "not satisfied before loop".

Take the old pair into ghost variables (`let ghost (old_lo, old_hi) = (cur_lo, cur_hi);`) before
the updates, so that the regroup can name the old span. Then write the regroup assert with the
**new** pair on its left, exactly the term the invariant needs at the end of the body, and the old
left side united with `span(a, b)` on its right:
`cov(out@).union(span(cur_lo, cur_hi)) == cov(out@).union(span(old_lo, old_hi)).union(span(a, b))`
(with `as int` on each bound). Proving that one assert both shows that the new span is the old
span united with `span(a, b)` and puts the old left side in play. Copying R4's shape literally,
with `span(old_lo, old_hi).union(span(a, b))` in place of the new span on the left, is not enough:
the assert passes, but the verifier is never told that `span(cur_lo, cur_hi)` equals that union,
and the running equation is "not satisfied at end of loop body". It then needs a second assert
before it, `span(cur_lo, cur_hi) =~= span(old_lo, old_hi).union(span(a, b))`; that span assert
alone gives the same error.

### Where a running value came from

**R5 · a provenance invariant, `m == start || (0 < i && m == v[i - 1] + 1)`,** changes the **goal
list**: it says where a running value came from, its start value or the entry it was last set from,
so that after the loop a fact about that entry bounds it. A plain bound such as `m <= t + 1` is kept
by the loop too, but it is too weak for what comes after: it gives `m <= v[i]`, not `m < v[i]`.
Placeholders: occupied seats `v` in a row, with a free seat between any two
(`v[i] + 1 < v[j]` for `i < j`); `m` is the seat just after the last occupied seat that is at most
`t`, or `t` if there is none; after the loop `m < v[i]` (when `i < v.len()`): `m` lies before the
next occupied seat.

| Experiment | Verifier |
|---|---|
| off R5 `m == t \|\| (0 < i && m == v[i - 1] + 1),` | ✗ postcondition `r.0 < v.len() ==> r.1 < v[r.0 as int],` |
| probe `assert(i < v.len() ==> t < v[i as int]);` | ✓ known |

In `insert`, `cur_hi` is `hi` or `s[i - 1].1`. Either way it ends before `s[i]` starts after phase
2: `hi < s[i].0` from the loop's exit test, and `s[i - 1].1 < s[i].0` from `valid`. `cur_lo` is `lo`
or `s[i0].0`, and either way every copied interval ends before it. Keep R5's guard: the second case
holds only once an interval has merged, so write
`cur_lo == lo || (i0 < i && cur_lo == s[i0 as int].0)` and
`cur_hi == hi || (i0 < i && cur_hi == s[i - 1].1)`. Unguarded, `i - 1` may be `-1` and `i0`
may be `n`, both out of range, so the disjunct says nothing: dropping the guard from
`cur_hi`'s gives "invariant not satisfied at end of loop body" on it (and "Resource limit (rlimit)
exceeded" on `insert`, whose other goals then cannot be settled), and from `cur_lo`'s, "invariant
not satisfied before loop" on phase 3's `valid(out@)`.

### Building the result once (phases 1 and 3)

**R6 · a type-invariant value built functionally:** fill a local `Vec`, keep the invariant of the
`Vec` as a loop invariant (`rising(out@)`) together with a bound that links `out` to the next entry
still to come (every entry of `out` is below `houses[i]`), and construct the struct once, after the
loop. These change the **goal list** (each pass keeps them), and the literal's goal, `inv` of the new
value, is then the first one. The invariant of `self`, asked for before the loop, is forgotten in the
loop body: restate it. Placeholders: `mod street`, a `Street` of house numbers strictly increasing
pairwise (`rising`); `r6_even_side` returns the even-numbered houses as a new `Street`. The
`assert(rising(out@));` before the literal states the literal's goal so that the experiment shows
it as an assertion.

| Experiment | Verifier |
|---|---|
| off R6 `rising(self.houses@),` | ✗ invariant maintained `i < n ==> forall\|k: int\| 0 <= k < out.len() ==> out[k] < self.houses[i as int],` |
| off R6 `rising(out@),` | ✗ assertion `assert(rising(out@));` |
| off R6 `i < n ==> forall\|k: int\| 0 <= k < out.len() ==> out[k] < self.houses[i as int],` | ✗ invariant maintained `rising(out@),` |

Without the assert, the second row is "constructed value may fail to meet its declared type
invariant" at the literal. In `insert`, phase 3 keeps `valid(out@)` and "every entry of `out` ends
before `s[i]` starts", the same pair; phase 1 needs neither, because `out` is a prefix of `s`.

### Worked combination

**W2 · R3 + R4 + W1:** a running union. A ghost set `seen` collects the stops of the legs scanned so
far, next to a fixed set `home`; the invariant is `seen ∪ home == stops(v[0..i]) ∪ home`, with
`v[0..i]` the first `i` legs, `v@.subrange(0, i as int)` in code. Each pass: W1 for the longer
prefix through R3, then R4's regroup so that the old left side `seen ∪ home` appears. After the
loop, `v@.subrange(0, n) =~= v@`.

| Experiment | Verifier |
|---|---|
| off W2 `assert(v@.subrange(0, i + 1) =~= v@.subrange(0, i as int).push(v@[i as int]));` | ✗ invariant maintained `seen.union(home) == stops(v@.subrange(0, i as int)).union(home),` |
| off W2 `w1_push(v@.subrange(0, i as int), v@[i as int]);` | ✗ invariant maintained `seen.union(home) == stops(v@.subrange(0, i as int)).union(home),` |
| off W2 `assert(seen.union(ends(v@[i as int])).union(home) == seen.union(home).union(ends(v@[i as int])));` | ✗ invariant maintained `seen.union(home) == stops(v@.subrange(0, i as int)).union(home),` |
| off W2 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ assertion `assert(seen.union(home) == stops(v@).union(home)) by {` |

Phase 2 of `insert` is W2 with `cov(out@)` for `home` and the exec pair `(cur_lo, cur_hi)`, read
as `span(cur_lo, cur_hi)`, for `seen`; phase 3 is W2's push without the regroup, since `out` itself
grows. Both end with `s.subrange(0, n) =~= s`.

## Traps

- **Touching intervals must merge.** `valid` demands `iv[i].1 < iv[i+1].0`, strictly. Phase 1 copies
  only `iv[k].1 < lo`, and phase 2 merges every `iv[i].0 <= hi`. With `< hi` in phase 2, phase 3's
  separation invariant is "not satisfied before loop"; copying an interval that ends at `lo`
  (`<= lo` in copy_before's loop test, invariant and ensures) makes `valid(out@)` "not satisfied
  before loop". Changing only the test fails copy_before's own invariant `iv[k].1 < lo` instead.
- **The invariant is not assumed until you ask** (E089): `proof { use_type_invariant(self); }` first.
  Then the loop body forgets it (loop isolation): restate `valid(s)` in phases 2 and 3, and
  `s == self.iv@`, `n == s.len()` in every loop. Facts about variables a loop does not change do
  survive **after** it: `out` is untouched in phase 2, so its phase-1 facts need no restating there.
- **An `ISet` equation is not used by itself** (R4). Asserting the goal with `=~=` fails ("assertion
  failed"); assert the regrouped left side, with the old pair in ghost variables. In phase 2 that
  left side is written with the NEW pair, `span(cur_lo, cur_hi)`, not as old span ∪ `span(a, b)`.
- **`choose` must match the `exists`** (R2): the same body and the same trigger term as `cov` writes
  them, or no witness comes out.
- **A longer prefix is not syntactically a push** (R3), and `s.subrange(0, n)` is not syntactically
  `s`: one `=~=` each.
- **Too weak fails in the loop, too strong fails at the literal: read the error's location.** A
  missing `valid(out@)` shows at `IntervalSet { iv: out }` ("constructed value may fail to meet its
  declared type invariant", ✘ with `tmp%`), not in the loop.
- **No overflow to guard.** `insert` only compares `u64`s and takes min/max with `if`; never compute
  `hi - lo` or `x - lo` (if you must, test first: `x >= a && x - a < len`).
- **How a type invariant constrains mutation** (pinned Verus): a `&mut` call on a field
  (`self.iv.push(p)`) is rejected outright, an IndexMut write is checked before the store, and an
  update through an invalid state uses swap-and-rebuild; a `&mut self` method asks with
  `use_type_invariant(&*self)` before its first field write. `insert` takes `&self` and avoids all of
  it: it pushes onto a local `Vec` and constructs the struct once.
- **The client sees only contracts.** Outside `mod intervals` the view's body and `inv` are hidden;
  the frozen `client` verifies from the `ensures` of `empty` and `insert` alone.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove two `ISet`s equal | `assert forall\|x: int\| A.contains(x) == B.contains(x) by { … }` | R1 |
| use a known `exists` | `let i = choose\|i: int\| 0 <= i < s.len() && #[trigger] P(s[i], x);` | R2 |
| prove an `exists` on a longer sequence | `assert(P(s.push(p)[i], x));` | R2 |
| apply a push lemma to a prefix | `assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));` | R3 |
| use an equation `a ∪ b == c` after `b` grows by `d` | `assert(a.union(b.union(d)) == a.union(b).union(d));` | R4 |
| use the running equation after the pair changes | assert new left side (`span(cur_lo, cur_hi)`) `==` old left side `.union(span(a, b))` | R4 |
| remember a value before it changes | `let ghost (old_lo, old_hi) = (cur_lo, cur_hi);` | R4 |
| say where a running value came from | `invariant m == start \|\| (0 < i && m == v[i - 1] + 1)` (keep the guard) | R5 |
| build a type-invariant struct from a local `Vec` | invariant `valid(out@)` + "out ends before `s[i]`", then the literal once | R6 |
| the coverage after one more interval | `lemma_cov_push` = W1 with `in_iv` and `span` | W1 |
| a running union in a loop | W2's loop | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
