# M084 · Separate-chaining hash table: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `Vec` and its view `v@`, `spec fn`, `proof fn`, `exists`/`forall`; loop isolation for
`requires` (M037's R3); the loop condition `i < len && v[i] != x` that tests the length first
(M055); `old(x)`/`final(x)` on a `&mut` parameter (E095, M076). **New here:** a fact about a local
computed before a loop is forgotten inside it, a home rule that turns "absent from one bucket" into
"absent everywhere", `push`/`set` on one inner Vec of a `Vec<Vec<_>>`, a witness term for an
`exists` goal, and a frame `forall` that carries old witnesses over to the new state.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M084` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on an `exists` (`has`, `stocked`) or on the `<==>` clause of `insert` | the verifier found no witness position: no line mentions the entry `t[c][j]` it would need | a witness assert for a new entry (R4), a frame assert for the old ones (R5) |
| postcondition not satisfied, on `r is None ==> forall\|v: u64\| !self.has(k, v)` | the scan did not leave behind "no pair of bucket b so far has key k" | the scan invariant (R2) |
| postcondition not satisfied, on `final(self).well_formed()`; ✘ `!(….buckets.view().index(b).view().index(i).0 == ….buckets.view().index(b).view().index(j).0)` | in `insert`, the new pair's key may repeat a key of bucket `b`: the scan did not leave behind "no old pair of bucket b has key k" | the scan invariant in `insert`'s loop too (R2) |
| assertion failed, on `self.buckets[b as int][i as int] == (k, v)` after the `if`/`else`; ✘ on `.0 =~= k` and `.1 =~= v` | after `push` the new pair is at the old length, and the loop exit `!(i < len)` does not make `i` equal to it | an invariant that keeps `i` within the bucket: `i <= self.buckets[b as int].len()` |
| precondition not satisfied, at the loop condition `…[b].len()` / `…[b][i]` | inside the loop the index `b` has no known bound | restate the `requires` and `b`'s value in the invariant (R1) |
| precondition not satisfied, at `….set(i, e)` | `i` may be past the end of that inner Vec | test `i < len` first, or push before setting (R3) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus M084` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus M084`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; or mark the entry as the trigger: `(#[trigger] self.buckets[b as int][j]).0` |
| error: Could not automatically infer triggers for this quantifier | a `forall` whose only indexing goes through an arithmetic index, such as `t[k % n][j]` | name the index first (a variable `b`, or a parameter `h` as in R2) and index `t[b][j]` |

In the trees Verus writes `*old(self)` as `mut_ref_current(old(self))` and `*final(self)` as
`mut_ref_future(old(self))`; `v.view().index(i)` is `v[i]`, and `old(k)` is the parameter `k`.

---

## Part 1 · `get`

Statement: a `Chain` holds `nb = buckets.len()` buckets, each a `Vec` of `(key, value)` pairs. Key
`k`'s home bucket is `k % nb`. The frozen `well_formed` says `nb > 0`, every pair sits in its home
bucket, and no two pairs of one bucket share a key. `has(k, v)` says the pair `(k, v)` sits in some
bucket `b` at some position `i`. `get(k)` scans bucket `k % nb` only: `None` must mean no bucket
holds a pair with key `k`, and `Some(v)` must mean `has(k, v)`.

The guide's own objects, used as the placeholder in every entry below: a parcel depot
`sh: Seq<Vec<u32>>` (or `Vec<Vec<u32>>`), where `sh[s]` is the list of parcel numbers on shelf `s`.
With `n = sh.len()` shelves, parcel `p`'s home shelf is `p % n`. `stocked(sh, p)` says `p` sits on
some shelf at some position (an `exists` over two indices, like `has`), and `at_home(sh)` says
every parcel sits on its home shelf (like `well_formed`'s middle clause). A shelf plays a bucket, a
parcel number plays a pair.

### Scanning one bucket

**R1 · restating a local's value in the invariant** changes the **context** inside a loop. Loop
isolation (M037's R3) covers more than `requires`: a fact about a local computed before the loop,
such as `h == (p as usize) % sh.len()`, is not known inside it either; only the local itself is.
Restate the `requires` and the local's value in the invariant. Together they give
`h < sh.len()`, the bound the index `sh[h]` in the loop condition needs. After the loop,
`found ==> stocked(sh@, p)` needs nothing: the loop condition read `sh[h][j]`, and that read is the
witness (R4). Placeholders: `sh: &Vec<Vec<u32>>` with `sh.len() > 0`, the home shelf `h`, the
position `j`.

| Experiment | Verifier |
|---|---|
| probe `assert(h < sh.len());` | ✓ known |
| off R1 `sh.len() > 0,` | ✗ precondition `while j < sh[h].len() && sh[h][j] != p` |
| off R1 `h == (p as usize) % sh.len(),` | ✗ precondition `while j < sh[h].len() && sh[h][j] != p` |

The probe sits before the loop: there `h < sh.len()` is known. Each step alone is not enough, since
`h == p % sh.len()` gives a bound only when `sh.len() > 0`.

### From one bucket to all of them

**R2 · the home rule** changes the **goal** "`p` is on no shelf" into "`p` is not on its home
shelf". A parcel equal to `p` at `(s, j)` would have home shelf `s = p % n`, so only shelf
`h = p % n` needs checking. The verifier makes that case split by itself: `at_home`'s trigger
`sh[s][j]` fires on the position the `exists` in `stocked` would need, and gives `s == h`. Without
the home rule, one shelf says nothing about the others. In the exercise the home rule is
`well_formed`'s middle clause, so `get`'s `None` needs only the scan invariant "no pair of bucket `b`
so far has key `k`". Placeholders: `sh: Seq<Vec<u32>>`, the home shelf `h` as a parameter.

| Experiment | Verifier |
|---|---|
| off R2 `at_home(sh),` | ✗ postcondition `!stocked(sh, p),` |
| probe `assert(forall\|j: int\| 0 <= j < sh[0].len() ==> sh[0][j] != p);` | ✓ known |

The probe shows the case split: every shelf lacks `p`, not only shelf `h`, with no line from you.

---

## Part 2 · `insert`

Statement: `insert(k, v)` writes into `k`'s home bucket: in place with `Vec::set` if a pair with key
`k` is there, else by pushing `(k, v)`. Afterwards (`final(self)`), `has(k2, v2)` holds exactly when
`k2 == k && v2 == v`, or `k2 != k` and `has(k2, v2)` held at the start (`old(self)`); `nb` is
unchanged and the table is still well formed.

### Writing one inner Vec

**R3 · `sh[s].push(p)` and `sh[s].set(j, q)`** on `sh: &mut Vec<Vec<u32>>` change the **context**.
The outer `Vec` hands out shelf `s` for writing (IndexMut), and afterwards `sh[s]@` is the old shelf
with `p` appended (`push`) or entry `j` replaced (`set`). The number of shelves and every other
shelf are unchanged, and the verifier knows that by itself. `set` needs `j` below the shelf's
length. Placeholders: `sh`, the shelf `s`, the parcels `p`, `q`.

| Experiment | Verifier |
|---|---|
| off R3 `sh[s].push(p);` | ✗ precondition `sh[s].set(0, q);` · ✗ postcondition `final(sh)[s as int]@ == old(sh)[s as int]@.push(p).update(0, q)` |
| off R3 `sh[s].set(0, q);` | ✗ postcondition `final(sh)[s as int]@ == old(sh)[s as int]@.push(p).update(0, q)` |
| probe `assert(sh[s as int].len() == old(sh)[s as int].len() + 1);` | ✓ known |

Without the push the shelf may be empty, so `set(0, q)` has nothing to replace.

### A witness for the new entry

**R4 · `assert(sh[s as int][j] == p);`** changes the **context**: it puts the term `sh[s][j]` in
front of the verifier. A goal `exists|s, j| … sh[s][j] == p` is proved only by trying terms
`sh[s][j]` that already occur (the `exists`' trigger). Reading `sh[s][j]` in code makes such a term
(R1, and `get`'s `Some` branch); a write does not. After a push nothing mentions the new last entry,
so name it. Placeholders: `sh`, the shelf `s`, the parcel `p`.

| Experiment | Verifier |
|---|---|
| probe `assert(stocked(sh@, p));` | ✗ unknown |
| off R4 `assert(sh[s as int][sh[s as int].len() - 1] == p);` | ✗ postcondition `stocked(final(sh)@, p)` |

The probe sits after the push and before the step: the parcel is there, but the verifier has not
been shown where.

### A frame for the old entries

**R5 · `assert(forall|t: int, j: int| … old(sh)[t][j] … ==> sh[t][j] == old(sh)[t][j]);`** changes
the **context**: a frame fact, "every old entry is still in its place". A parcel stocked before has a
witness position `(t, j)` in the **old** depot, but the goal needs one in the **new** depot, and no
line mentions the new `sh[t][j]`. The `forall` fires on `old(sh)[t][j]` and supplies the new term
with its value. R3's "every other shelf is unchanged" is a `forall` too, and nothing fires it here.
Placeholders: `sh`, the shelf `s` pushed onto.

| Experiment | Verifier |
|---|---|
| off R5 `assert(forall\|t: int, j: int\| 0 <= t < old(sh).len() && 0 <= j < old(sh)[t].len() ==> sh[t][j] == old(sh)[t][j]);` | ✗ postcondition `forall\|q: u32\| stocked(old(sh)@, q) ==> stocked(final(sh)@, q)` |

The ranges come from `old(sh)`: those are the positions the old witnesses have.

### Worked combination

**W1 · R3 + R4 + R5 with `set`:** relabel the parcel at `(s, j)` as `q`. The new label needs a
witness (R4). Every other parcel needs the frame (R5), which now leaves out the overwritten entry,
because there the new value differs from the old one.

| Experiment | Verifier |
|---|---|
| off W1 `assert(sh[s as int][j as int] == q);` | ✗ postcondition `stocked(final(sh)@, q)` · ✘ `stocked((mut_ref_future(old(sh))).view(), old(q))` |
| off W1 `assert(forall\|t: int, i: int\| 0 <= t < old(sh).len() && 0 <= i < old(sh)[t].len() && !(t == s && i == j) ==> sh[t][i] == old(sh)[t][i]);` | ✗ postcondition `forall\|p: u32\| p != old(sh)[s as int][j as int] && stocked(old(sh)@, p) ==> stocked(final(sh)@, p)` · ✘ `stocked((mut_ref_future(old(sh))).view(), p)` |
| probe `assert(forall\|t: int, i: int\| 0 <= t < old(sh).len() && 0 <= i < old(sh)[t].len() ==> sh[t][i] == old(sh)[t][i]);` | ✗ unknown |

The probe is the frame without `!(t == s && i == j)`: false at `(s, j)`, so it fails.

The exercise's `insert` uses R1 and R2's scan to find `k`, writes with `set` or `push` (R3), and
then needs W1's two asserts once, after the `if`/`else`: in both branches the new pair sits at the
scan's position `i` of bucket `b`. After `push` that position is the old length, which the loop
knows only if an invariant keeps `i <= len`; and the exclusion `!(c == b && j == i)` leaves out no
old pair, since `i` is past the old bucket's end. The rest of the `<==>`, and `well_formed`
afterwards, the verifier finds by itself. Distinct keys after `push`: the scan invariant, now over
the whole old bucket, says no old pair of bucket `b` has key `k`. After `set`: every other pair of
bucket `b` is an old one, and the old `well_formed`'s distinct-keys clause says none of them shares
key `k` with the old pair at `i`.

## Traps

- **A local's value is forgotten inside the loop** (R1). Restating `self.well_formed()` is not
  enough: `b == k % (self.buckets.len() as u64)` is needed too, or `self.buckets[b]` in the loop
  condition has no bound ("precondition not satisfied").
- **Not found in bucket `b` is enough** for `None` (R2). Do not scan the other buckets: the frozen
  home clause does that reasoning for you, given the scan invariant.
- **A write makes no witness** (R4). After `set` or `push`, `has(k, v)` is true but not known until
  an assert names the entry. In `insert` one assert at `(b, i)` serves both branches, but after
  `push` only if an invariant keeps `i <= len`: without it, "assertion failed" on the witness.
- **The frame leaves out the entry written** (R5, W1). After `set`, a frame without
  `!(c == b && j == i)` is false at `(b, i)`: "assertion failed". Take its ranges from `old(self)`,
  the positions the old witnesses have; here ranges from `self` verify too, because the only new
  position after `push` is `(b, i)`, which the exclusion leaves out.
- **`std::mem::replace` is not supported** in Verus: write through `self.buckets[b].set(i, …)`
  and `self.buckets[b].push(…)` (IndexMut on the inner Vec).
- **Trigger notes are not errors.** The scan invariant gets a "low confidence" note; marking the
  entry, `(#[trigger] self.buckets[b as int][j]).0 != k`, silences it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

`sh` is the table (the guide's depot; in the exercise, `self.buckets`), `s`/`b` a bucket, `j`/`i`
a position in it.

| Need | Write | Entry |
|---|---|---|
| the home bucket's index | `let b = (k % (self.buckets.len() as u64)) as usize;` | |
| a local's value inside the loop | restate it: `invariant …, b == k % (self.buckets.len() as u64),` | R1 |
| absence from every bucket | scan the home bucket, `invariant forall\|j: int\| 0 <= j < i ==> …` | R2 |
| write one inner Vec | `sh[s].push(p);` / `sh[s].set(j, q);` | R3 |
| prove an `exists` over positions | `assert(sh[s as int][j] == p);` (a read in code also works) | R4 |
| keep old witnesses after a write | `assert(forall\|t: int, j: int\| 0 <= t < old(sh).len() && 0 <= j < old(sh)[t].len() ==> sh[t][j] == old(sh)[t][j]);` | R5 |
| the same after `set` at `(s, j)` | add `&& !(t == s && i == j)` to the frame's range | W1 |
| one witness and frame for `set` and `push` | after the `if`/`else`, assert at the scan's `(b, i)`; the loop keeps `i <= self.buckets[b as int].len()` | R4, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
