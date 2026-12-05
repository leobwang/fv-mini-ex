# H088 · LSM compaction merge with tombstones: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`, `proof fn`, `spec fn`, `requires`/`ensures`, `while` loops with
invariants and `decreases`, `Vec` and its view `v@`, tuples, `Seq` with `subrange`/`push`/`drop_last`,
`=~=` on sequences, `forall`. M037's prefix invariant (`acc == f(v@.subrange(0, i as int))`, then
`v@.subrange(0, v.len() as int) =~= v@` after the loop), E118's `Entry` and M162's runs.
**New here:** `Map` values in specs: `insert`, `union_prefer_right`, `restrict` with `dom().filter`;
`==` on maps proved key by key; a recursive spec fn that builds a `Map` from a sequence, its unfolding
on `push`, and an induction lemma over `drop_last`; a loop with two cursors and invariants about
each cursor's next element.

**The store (frozen in the exercise).** An LSM store (log-structured merge tree) never updates in
place: writes go to the newest level, and older levels sit below it. A level is a **run**, a
`Vec<(u64, Entry)>` of (key, entry) pairs whose keys strictly increase (`sorted(run)`). An `Entry` is
`Put(v)` (the key's value is `v`) or `Del` (a **tombstone**: the key was deleted, and the tombstone
hides any older `Put` for it). **Compaction** merges a newer run and the older run below it into one
run. A **Map** `m: Map<u64, Entry>` is a finite function: `m.dom()` is its set of keys and `m[k]` the
entry at a key `k` in it.

- `run_map(run)` is the run as a map. It is recursive on `drop_last`: `run_map` of the empty run is
  `Map::empty()`, otherwise it is `run_map(run.drop_last())` with the last pair inserted.
- `merged(newer, older) = run_map(older).union_prefer_right(run_map(newer))`: the keys of both runs,
  and on a key both hold, newer's entry.
- `live(m) = m.restrict(m.dom().filter(|k: u64| m[k] is Put))`: only the keys whose entry is a `Put`.
- `bottom` says the new run is the last level. Nothing older is below it, so a tombstone has
  nothing left to hide and is dropped: `compacted(m, bottom)` is `live(m)` on bottom and `m`
  otherwise.

`compact` must return a sorted run `out` with `run_map(out@) == compacted(merged(newer@, older@),
bottom)`, and on bottom no pair of `out` may be a `Del`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H088` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, in a `proof fn` about a recursive spec fn | the verifier did not unfold the spec fn on that argument, or lacks the fact for the shorter argument | the `=~=` that shows what `drop_last` gives (R1, R2), or the recursive call (R3) |
| postcondition not satisfied, after the loop | the invariant at the exit values does not give the `ensures` | `=~=` between the whole-run prefix and the run (as in M037), or a missing invariant |
| invariant not satisfied at end of loop body, on the map invariant | one pass does not keep it: the map of the longer prefixes, or of the longer `out`, was not unfolded, or a key was not shown absent | the lemma calls of R2, R1 and R3 in that branch |
| invariant not satisfied at end of loop body, on `sorted(out@)` | the pushed key is not known to be above every key already written | the invariants about the next keys (R5) |
| precondition not satisfied at a lemma call | the lemma's `requires` does not follow at that point (for `lemma_fresh`: some key is not known to be below `k`) | the invariant that gives it (R5) |
| precondition not satisfied at `v[k]` (pointing into `std_specs/vec.rs`) | the index is not known to be in range | a bounds invariant, or test the other cursor first (R4) |
| decreases not satisfied at end of loop | the `decreases` value is not shown to drop, or to stay at 0 or above | the cursor bounds invariants (R4) |
| note: recommendation not met (at `subrange(0, i as int)`) | not an error by itself: a spec bound not known to be in range, printed beside a real error | it goes away with the real error's fix (the bounds invariant) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v@` as `v.view()`, a parameter as
`old(x)`, and a map `==` as `=~=` (R7: it is checked key by key).

---

## Part 1 · `lemma_push`

Statement: pushing a pair `x` onto a run `s` inserts it into the run's map:
`run_map(s.push(x)) == run_map(s).insert(x.0, x.1)`.

**R1 · `assert(log.push(w).drop_last() =~= log);`** changes the **context**. A spec fn that peels the
last element (`settings` in the guide, `run_map` in the exercise) unfolds on `log.push(w)` only
through `log.push(w).drop_last()`, and the verifier does not see by itself that this is `log`. The
`=~=` makes it compare the two sequences element by element; after it, `settings(log.push(w))` unfolds
one level to `settings(log).insert(w.0, w.1)`. Placeholders: a settings log `log: Seq<(u32, u8)>` of
(setting id, value) writes, a write `w`, and `settings(log)`, each setting's last written value.

| Experiment | Verifier |
|---|---|
| off R1 `assert(log.push(w).drop_last() =~= log);` | ✗ postcondition `settings(log.push(w)) == settings(log).insert(w.0, w.1)` |

## Part 2 · `lemma_prefix`

Statement: for `0 <= n < s.len()`, the map of the first `n + 1` pairs is the map of the first `n`
pairs with pair `n` inserted.

**R2 · `assert(s.subrange(0, n + 1) =~= s.subrange(0, n).push(s[n]));`** changes the **context**: a
prefix that grows by one IS the shorter prefix with the next element pushed. With that fact, R1's
lemma, called on the shorter prefix, unfolds the map one level. Both lines are needed: the `=~=`
names the longer prefix as a `push`, and the call unfolds `settings` on that `push`. Placeholders:
`log`, `n: int` with `0 <= n < log.len()`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(log.subrange(0, n + 1) =~= log.subrange(0, n).push(log[n]));` | ✗ postcondition `settings(log.subrange(0, n + 1)) == settings(log.subrange(0, n)).insert(log[n].0, log[n].1)` |
| off R2 `r1_push(log.subrange(0, n), log[n]);` | ✗ postcondition `settings(log.subrange(0, n + 1)) == settings(log.subrange(0, n)).insert(log[n].0, log[n].1)` |

## Part 3 · `lemma_fresh`

Statement: if every key of `s` is below `k`, then `k` is not a key of `run_map(s)`.

**R3 · a recursive call in a `proof fn`** changes the **context**: it adds the lemma's `ensures` for
the shorter argument, once its `requires` holds there. That is an induction step, and
`decreases log.len()` says why the recursion stops. The map of `log` is the map of
`log.drop_last()` with one write inserted, so "the id is absent from the shorter map" plus "the last
write has another id" gives "the id is absent". The `requires` for `log.drop_last()` follows from the
one for `log` without a step. Placeholders: `log`, an id `id: u32` that no write of `log` has.

| Experiment | Verifier |
|---|---|
| off R3 `r3_absent(log.drop_last(), id);` | ✗ postcondition `!settings(log).dom().contains(id)` |

The exercise asks for keys **below** `k` rather than different from it, because that is what the
merge knows about the keys written so far; `<` gives `!=` with no step.

## Part 4 · `compact`

Statement: merge the strictly sorted runs `newer` and `older` into one strictly sorted run whose map
is `merged(newer@, older@)`, or its `live` part on bottom; on bottom no pair of the result is a `Del`.

### Two cursors

**R4 · `while i < a.len() || j < b.len()` with `decreases a.len() + b.len() - i - j`** changes the
**goal list**. The loop goes on while either `Vec` has elements left, so in the body only the
disjunction is known: each branch must test which cursor it may read (`j == b.len() || …` before
`b[j]`). The invariants `i <= a.len()` and `j <= b.len()` keep the cursors in range and, at the exit,
give `i == a.len()` and `j == b.len()`. They also keep the `decreases` value from going below 0.
Placeholders: `a b: &Vec<u32>`, cursors `i j: usize`.

| Experiment | Verifier |
|---|---|
| off R4 `i <= a.len(),` | ✗ termination `while i < a.len() \|\| j < b.len()` · ✗ postcondition `r.0 == a.len()` · ✘ `r.0 == spec_vec_len(old(a))` |
| off R4 `j <= b.len(),` | ✗ precondition `a[i] <= b[j]` · ✗ overflow `j = j + 1;` · ✗ postcondition `r.1 == b.len()` |
| probe `let head = b[j];` | ✗ precondition `let head = b[j];` |

Without `j <= b.len()`, `j != b.len()` no longer gives `j < b.len()`, so `b[j]` may be past the end.
The probe reads `b[j]` before any test: inside the loop `j` may already be `b.len()`.

**R5 · an invariant about a cursor's next element, guarded by "that cursor has one"**,
`forall|q: int| 0 <= q < w.len() ==> (i < a.len() ==> w[q] < a[i as int])`, changes the **goal
list**. While an element is left it says that everything written is below it, so pushing it keeps
the output ascending. Once the cursor is at the end the clause is empty, and it never mentions
`a[i]` past the end. Placeholders: an ascending `a: &Vec<u32>` (`ascending(s)`: the ids strictly
increase), the output `w`, which keeps the even elements.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|q: int\| 0 <= q < w.len() ==> (i < a.len() ==> w[q] < a[i as int]),` | ✗ invariant maintained `ascending(w@),` |

### Maps

**R6 · `m.insert(k, v)` and `a.union_prefer_right(b)`** change the **context**. `m.insert(k, v)` has
key `k` with value `v`, and every other key of `m` unchanged. `a.union_prefer_right(b)` has the keys
of both maps, and on a key both hold it takes `b`'s value: the **right** map wins. So a write
inserted into `b` always shows in the union, and one inserted into `a` shows only when `b` lacks the
key. In the exercise newer is on the right: taking a pair from older is an insert on the left, and
it needs its key absent from newer's prefix. Placeholders: `a b: Map<u32, u8>`, `id: u32`, `v: u8`.

| Experiment | Verifier |
|---|---|
| off R6 `!b.dom().contains(id),` | ✗ postcondition `a.insert(id, v).union_prefer_right(b) == a.union_prefer_right(b).insert(id, v)` |
| probe `assert(a.union_prefer_right(b.insert(id, v))[id] == v);` | ✓ known |

**R7 · `==` between two maps** changes the **goal**. In an `ensures`, `invariant` or `assert`, Verus
proves it key by key (the same keys, and the same value at each key) with no step: that is why the
✔/✘ trees print it as `=~=`. Inside a spec fn body it does not; there `assert(x =~= y);` asks for
the key-by-key comparison, the same as `=~=` on sequences. Placeholders: `a b`, `id`, `v`, and the
spec fn `right_wins(a, b, id, v)`, whose body is a map `==`.

| Experiment | Verifier |
|---|---|
| probe `assert(right_wins(a, b, id, v));` | ✗ unknown |
| probe `assert(a.union_prefer_right(b.insert(id, v)) == a.union_prefer_right(b).insert(id, v));` | ✓ known |
| off R7 `assert(a.union_prefer_right(b.insert(id, v)) =~= a.union_prefer_right(b).insert(id, v));` | ✗ postcondition `right_wins(a, b, id, v)` |

The map invariant and the map `ensures` of the exercise are plain `==` in an invariant and in an
`ensures`, so each pass needs no map `=~=`: only the lemma calls that unfold `run_map` (R1–R3).

**R8 · `m.restrict(m.dom().filter(|k| P(k)))`** changes the **context**: it is `m` cut down to the
keys that pass `P`. Writing a value that passes `P` inserts the key into the result. Writing one that
fails `P` removes the key from the result, which leaves it unchanged only if the key was not there
before. Placeholders: `m: Map<u32, u8>`, `enabled(m)`, the settings whose value is not 0.

| Experiment | Verifier |
|---|---|
| off R8 `!enabled(m).dom().contains(id),` | ✗ postcondition `enabled(m.insert(id, 0)) == enabled(m)` · ✘ `enabled(old(m).insert(old(id), 0)) =~= enabled(old(m))` |
| off R8 `v != 0,` | ✗ postcondition `enabled(m.insert(id, v)) == enabled(m).insert(id, v)` · ✘ `enabled(old(m).insert(old(id), old(v))) =~= enabled(old(m)).insert(old(id), old(v))` |

In the exercise, `live` is `enabled` with `is Put` in place of `!= 0`. A `Del` skipped on bottom is
the 0 write: its key must not be in `run_map(out@)` already.

### Worked combinations

**W1 · R4 + R5:** the union of two ascending id lists as one ascending list. The smaller head is
written; on equal heads it is written once and both cursors move. The output stays ascending because
every id written is below both next heads (R5 once per list), and each list's own order (restated
from `requires`) keeps that true after its cursor moves.

| Experiment | Verifier |
|---|---|
| off W1 `ascending(b@),` | ✗ invariant maintained `(j < b.len() ==> w[q] < b[j as int])` |
| off W1 `forall\|q: int\| 0 <= q < w.len() ==> (i < a.len() ==> w[q] < a[i as int]),` | ✗ invariant maintained `ascending(w@),` |
| off W1 `forall\|q: int\| 0 <= q < w.len() ==> (j < b.len() ==> w[q] < b[j as int]),` | ✗ invariant maintained `ascending(w@),` |

**W2 · R1 + R2 + R3 + R5 + R8:** copy an id-ascending settings log, dropping its 0 writes, so that
the copy's settings are the enabled settings of the log. The invariant has M037's prefix shape,
`settings(out@) == enabled(settings(log@.subrange(0, i as int)))`, plus R5's "everything copied is
below the next id". Each pass grows the prefix by one write (R2). A nonzero write is pushed (R1 on
`out@`, then R8 inserts it). A 0 write is skipped: R3 shows its id is not in the copy, so R8's filter
has nothing to remove. After the loop, M037's `=~=` turns the whole prefix into the log.

| Experiment | Verifier |
|---|---|
| off W2 `r2_prefix(log@, i as int);` | ✗ invariant maintained `settings(out@) == enabled(settings(log@.subrange(0, i as int))),` |
| off W2 `r3_absent(out@, x.0);` | ✗ invariant maintained `settings(out@) == enabled(settings(log@.subrange(0, i as int))),` |
| off W2 `r1_push(out@, x);` | ✗ invariant maintained `settings(out@) == enabled(settings(log@.subrange(0, i as int))),` |
| off W2 `assert(log@.subrange(0, log.len() as int) =~= log@);` | ✗ postcondition `settings(out@) == enabled(settings(log@)),` |

The exercise is W1's loop carrying W2's invariant over two prefixes at once, newer's and older's,
with `compacted(merged(…, …), bottom)` in place of `enabled(settings(…))`.

## Traps

- **Newer wins on equal keys.** `union_prefer_right` keeps the right map's value, and newer is on
  the right. A loop that keeps older's entry on a tie, or pushes a `Del` on bottom, cannot keep the
  map invariant ("invariant not satisfied at end of loop body"): the spec rules both out.
- **Taking from older needs freshness** (R6). The older pair's key must be absent from the newer
  prefix, so the loop needs "every key read from newer is below older's next key". Out's keys do
  not give it: on bottom, a skipped `Del` from newer is in newer's prefix but not in `out`.
- **A tombstone on bottom is skipped, not pushed** (R8). Skipping is right only because its key is
  not in `run_map(out@)` yet; `lemma_fresh` on `out@` gives that.
- **`requires` are forgotten inside loops.** Restate `sorted(newer@)` and `sorted(older@)` in the
  invariant, or the next-key invariants cannot be kept.
- **Read a cursor only after testing it** (R4). In `if j == older.len() || (i < newer.len() &&
  newer[i].0 < older[j].0)` the order of the tests is what makes both reads safe.
- **Casts in prefixes.** In `newer@.subrange(0, i as int)` the bare cursor needs `as int`;
  `newer@.subrange(0, i + 1)` in spec code does not, since `i + 1` is already an `int`.
- **No map `=~=` is needed in the loop** (R7): the map `==` in the invariant is checked key by key.
  What the verifier cannot do alone is unfold `run_map`: that is the lemma calls.
- **Exec `!=` on `Entry` means spec `!=`** because `Entry` derives `Structural` (E118).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element spec fn on a `push` | `assert(s.push(x).drop_last() =~= s);` | R1 |
| a prefix that grows by one, as a `push` | `assert(s.subrange(0, n + 1) =~= s.subrange(0, n).push(s[n]));` (`n: int`) | R2 |
| a lemma about a recursive spec fn | `proof fn … decreases s.len() { if s.len() > 0 { lemma(s.drop_last(), …); } }` | R3 |
| a loop over two Vecs | `while i < a.len() \|\| j < b.len()` with `invariant i <= a.len(), j <= b.len()` and `decreases a.len() + b.len() - i - j` | R4 |
| everything written is below a cursor's next element | `forall\|q: int\| 0 <= q < w.len() ==> (i < a.len() ==> w[q] < a[i as int])` (on (key, value) pairs compare the keys: `w[q].0 < a[i as int].0`) | R5 |
| one key set or changed in a map | `m.insert(k, v)` | R6 |
| two maps, the right one wins on shared keys | `a.union_prefer_right(b)` | R6 |
| a key missing from a map | `!m.dom().contains(k)` | R6 |
| map equality | `==` in `ensures`/`invariant`/`assert`; `assert(x =~= y);` when it sits in a spec fn body | R7 |
| keep only the keys whose value passes a test | `m.restrict(m.dom().filter(\|k: u64\| m[k] is Put))` | R8 |
| the map of the prefix read so far | `invariant run_map(out@) == f(s@.subrange(0, i as int))` (only the bare cursor needs `as int`) | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
