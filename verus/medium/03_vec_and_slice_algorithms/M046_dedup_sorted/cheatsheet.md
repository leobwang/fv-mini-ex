# M046 · Dedup a sorted Vec: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`; `Vec::new`/`push`, `for` loops, `s.subrange(lo, hi)` and `=~=` (as in M037).
**New here:** `Seq::contains` and the vstd lemma group `group_seq_properties`, loop isolation for a
fact about the input, a strictly-increasing invariant, a "contains exactly the values scanned"
invariant, a link invariant on the last entry, and reading the last entry safely.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M046` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant that carries the fact out of the loop (R3, R4), or an `=~=` after the loop (R4) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a stronger invariant (R3's bound, R5's link), a restated `requires` (R2), or the lemma group (R1) |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values, or guard the clause (`i > 0 ==> …`) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range; `w.len() - 1` underflows when `w` is empty | a restated bound (R2), or test `w.len() == 0` first (R6) |
| precondition not satisfied | the caller does not know the callee's `requires`; for `w[k]`: `k < w.len()` | test the length first (R6) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)` and `v@` as
`v.view()`; `old(v)` is `v` at the start of the function, and `tmp%` is a value Verus computed
before the failing operation (here `w.len()` or `v[i]`).

---

## Part 1 · `dedup`

Statement: given `v: &Vec<u64>` with `sorted(v@)` (each element `<=` the next), return a new
`Vec<u64>` `r` that is strictly increasing (`r[i] < r[j]` for `i < j`) and contains exactly the
values of `v`: `r@.contains(x) <==> v@.contains(x)` for every `x: u64`. Here `s.contains(x)` means
some index `k` with `0 <= k < s.len()` has `s[k] == x`.

### The sequence lemmas

**R1 · `broadcast use vstd::seq_lib::group_seq_properties;`** changes the **context**: a group of
vstd lemmas about sequences becomes known, among them
`s.push(y).contains(x) <==> y == x || s.contains(x)` and
`s.contains(x) <==> exists|k: int| 0 <= k < s.len() && s[k] == x`. `contains` is defined by that
`exists`, and to prove an `exists` the verifier needs an index; without the group it does not find
one, not even for `s.push(y).contains(y)`. **Where it goes matters.** At file level (right after
`verus! {`) the group covers every function of the file, loops included: write it there in the
exercise. Inside a function body it covers only that block: not the loops in it, and not the code
after a loop it sits in. The guide has no file-level group, so that this entry can show what the
group adds. Placeholders: `s: Seq<u64>` with `s.contains(7)`, `y: u64`.

| Experiment | Verifier |
|---|---|
| off R1 `broadcast use vstd::seq_lib::group_seq_properties;` | ✗ postcondition `s.push(y).contains(7)` · ✗ postcondition `s.push(y).contains(y)` · ✘ `old(s).push(old(y)).contains(old(y))` |
| probe `assert(s.push(y).contains(8));` | ✗ unknown |
| probe `assert(s.push(y)[s.len() as int] == y);` | ✓ known |

`contains(8)` is unknown even with the group: nothing says 8 is in `s` or equal to `y`.

### Restating a fact about the input

**R2 · loop isolation** changes the **context** inside a loop: the function's `requires` are **not**
known there, not even a fact about an input the loop never changes (`small(v@)` in the guide,
`sorted(v@)` in the exercise). Restate it in the invariant, where it holds trivially at the start.
Placeholders: `v: &Vec<u32>` with `small(v@)`: every element is below 1000.

| Experiment | Verifier |
|---|---|
| off R2 `small(v@),` | ✗ overflow `w.push(v[i] + 1);` |
| probe `assert(v[i as int] < 1000);` | ✓ known |

### A strictly increasing result

**R3 · `forall|a: int, b: int| 0 <= a < b < w.len() ==> w[a] < w[b]`** as an invariant changes the
**goal list**: it must hold at the start (trivially, `w` is empty) and be kept by each pass, and
after the loop it gives the postcondition. A `push` keeps it only if the new value is larger than
every entry already there, so the loop also needs a fact that bounds the entries by the next value
pushed. In the guide every entry is an index already scanned, so `w[k] < i`. In the exercise that
bound comes from R5's link together with the restated sortedness (R2). Placeholders: `v: &Vec<u32>`,
`w: Vec<usize>` holding the indices of the even elements.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|a: int, b: int\| 0 <= a < b < w.len() ==> w[a] < w[b],` | ✗ postcondition `forall\|a: int, b: int\| 0 <= a < b < w.len() ==> w[a] < w[b]` |
| off R3 `forall\|k: int\| 0 <= k < w.len() ==> w[k] < i,` | ✗ invariant maintained `forall\|a: int, b: int\| 0 <= a < b < w.len() ==> w[a] < w[b]` |
| probe `assert(w.len() > 0 ==> w[w.len() - 1] < i);` | ✓ known |

### The values seen so far

**R4 · `forall|x: u64| w@.contains(x) <==> (v@.subrange(0, i as int).contains(x) && P(x))`** as an
invariant changes the **goal list**: "w contains exactly the values of the scanned part `v[0..i)`
that pass the test" (`s.subrange(lo, hi)` is the sequence of the elements of `s` at indices
`lo..hi-1`). With the R1 group the verifier relates `v@.subrange(0, i + 1)` to
`v@.subrange(0, i as int)` by itself, so the body needs no extra step. After the loop the invariant
speaks of `v@.subrange(0, v.len() as int)`; `assert(v@.subrange(0, v.len() as int) =~= v@);` makes
that `v@` (`=~=` compares two sequences element by element). In the guide the group sits in the
loop body, so it is not known after the loop and the `=~=` is needed; with the group at file level
(the exercise) the verifier gets this by itself. The two probes show the asymmetry: "every value of
`w` is in `v`" follows without the `=~=` (an index into the subrange is an index into `v`), the
other direction does not. Placeholders: `v: &Vec<u64>`, `w` its even values, `P(x)` is
`x % 2 == 0`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|x: u64\| w@.contains(x) <==> (v@.subrange(0, i as int).contains(x) && x % 2 == 0),` | ✗ postcondition `forall\|x: u64\| w@.contains(x) <==> (v@.contains(x) && x % 2 == 0)` · ✘ `w.view().contains(x)` |
| probe `assert(forall\|x: u64\| w@.contains(x) ==> v@.contains(x));` | ✓ known |
| probe `assert(forall\|x: u64\| v@.contains(x) && x % 2 == 0 ==> w@.contains(x));` | ✗ unknown |
| off R4 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `forall\|x: u64\| w@.contains(x) <==> (v@.contains(x) && x % 2 == 0)` · ✘ `old(v).view().contains(x)` |

### Linking the last entry

**R5 · a link invariant `w.len() > 0 ==> w[w.len() - 1] == m`** changes the **goal list**: it ties
`w`'s last entry to another quantity the loop tracks. The guide's loop compares the next value
with `m`, not with `w`'s last entry, so without the link the verifier does not know that a value
larger than `m` is larger than the entries of `w`, and R3's invariant is not kept. Guard the link
by when it makes sense: here "w is nonempty". When the linked quantity is the previous input
element `v[i - 1]`, it exists only for `i > 0`, so guard by `i > 0` instead, and say separately
what `w` is while `i == 0`. Placeholders: `v: &Vec<u64>`, `w` its records (each value larger than
all before it), `m: u64` the largest value pushed so far.

| Experiment | Verifier |
|---|---|
| off R5 `w.len() > 0 ==> w[w.len() - 1] == m,` | ✗ invariant maintained `forall\|a: int, b: int\| 0 <= a < b < w.len() ==> w[a] < w[b]` |
| probe `assert(forall\|k: int\| 0 <= k < w.len() ==> w[k] <= m);` | ✓ known |

### Reading the last entry

**R6 · `w[w.len() - 1]`** adds two goals to the **goal list**: `w.len() - 1` on `usize` must not
underflow, and the index must be below `w.len()` (the precondition of `[]`). Both need
`w.len() > 0`. An early return supplies it, and so does `||`: it evaluates its right side only when
the left side is false, so in `w.len() == 0 || w[w.len() - 1] != 5` the read happens only when `w`
is nonempty. Verus reports the underflow of `w.len() - 1`; the `✘` tree shows it twice, once for
each possible size of `usize` (32 and 64 bits). Placeholders: `w: &Vec<u64>`.

| Experiment | Verifier |
|---|---|
| probe `let bad = w[w.len() - 1];` | ✗ overflow `let bad = w[w.len() - 1];` · ✘ `0 <= tmp% - 1` |
| probe `let ok = w.len() == 0 \|\| w[w.len() - 1] != 5;` | ✓ known |
| off R6 `if w.len() == 0 { return 0; }` | ✗ overflow `w[w.len() - 1]` · ✘ `0 <= tmp% - 1` |

### Worked combination

**W1 · R1 + R3 + R4 + R6:** the records of `v` (each value larger than all before it), read
directly from `w`'s last entry. Invariant: `w` strictly increasing (R3), and every value of `w`
occurs in the scanned part (R4, one direction only). Body: the lemma group (R1, here inside the
loop body), then push `v[i]` when `w` is empty or `v[i]` is larger than `w`'s last entry, read
behind the `||` (R6). Because the condition reads `w`'s last entry itself, no R5 link is needed;
because the contains invariant has one direction only, no `=~=` is needed after the loop.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|a: int, b: int\| 0 <= a < b < w.len() ==> w[a] < w[b],` | ✗ postcondition `forall\|a: int, b: int\| 0 <= a < b < w.len() ==> w[a] < w[b]` · ✘ `w.view().index(a) < w.view().index(b)` |
| off W1 `forall\|x: u64\| w@.contains(x) ==> v@.subrange(0, i as int).contains(x),` | ✗ postcondition `forall\|x: u64\| w@.contains(x) ==> v@.contains(x)` · ✘ `old(v).view().contains(x)` |

The exercise differs from W1 in two ways: its condition is "differs from the last entry", not
"larger than it", and it needs both directions of `contains`. The first is where R2 and R5 come
in: the restated sortedness and a link between `r`'s last entry and the previous element of `v`
turn "differs" into "larger".

## Traps

- **`requires` are forgotten inside loops** (R2). Restate `sorted(v@)` in the invariant, or the
  strictly-increasing invariant cannot be kept: the loop no longer knows `v[i - 1] <= v[i]`.
- **Put `broadcast use vstd::seq_lib::group_seq_properties;` at file level**, right after
  `verus! {` (R1). Written at the top of the function body it does not reach into the loop, and the
  contains invariant is "not satisfied at end of loop body".
- **The link needs both clauses** (R5). One guarded by `i > 0` says what `r`'s last entry is; the
  other says what `r` is while `i == 0`. Without the second, at `i == 0` the verifier allows any
  `r`, and pushing `v[0]` might break the strictly-increasing invariant.
- **Read `r[r.len() - 1]` only behind `r.len() == 0 ||`** (R6). Without the test Verus reports
  "possible arithmetic underflow/overflow" on `r.len() - 1`.
- **`sorted` is `<=`, the result needs `<`.** "`v[i]` differs from the last entry" becomes "larger"
  only through the restated sortedness and the R5 link.
- **`subrange` takes `int`.** In spec code `i + 1` on a `usize` is already an `int`, but a bare `i`
  is a `usize`: write `v@.subrange(0, i as int)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| push/contains facts about sequences | `broadcast use vstd::seq_lib::group_seq_properties;` at file level | R1 |
| a `requires` fact inside the loop | restate it in the invariant: `sorted(v@),` | R2 |
| "w is strictly increasing" | `invariant forall\|a: int, b: int\| 0 <= a < b < w.len() ==> w[a] < w[b]` | R3 |
| …kept by `push(x)` | a fact that every entry is below `x` | R3, R5 |
| "w holds exactly the values scanned" | `invariant forall\|x: u64\| w@.contains(x) <==> v@.subrange(0, i as int).contains(x)` | R4 |
| the scanned part at the end is all of `v` | `assert(v@.subrange(0, v.len() as int) =~= v@);` (not needed with the group at file level) | R4 |
| tie the last entry to a tracked value | `invariant w.len() > 0 ==> w[w.len() - 1] == m` (or guarded by `i > 0`) | R5 |
| read the last entry safely | `if w.len() == 0 \|\| w[w.len() - 1] != x { … }` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
