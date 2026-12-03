# M124 · Byte histogram: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants,
`u8`/`u64`/`usize`, `Vec` and its view `v@`, `Vec::new`/`push`, `spec fn`, `proof fn`. **New here:**
`vec![x; n]`, a byte used as an index, `Vec::set` after a read, an invariant over every bucket at
once, sequence extensionality (`=~=`) to unfold a last-element spec fn.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M124` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant or `assert` that supplies the missing fact (R6 after the loop) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body (R5), or a stronger invariant |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values (R1) or the invariant at `i = 0` |
| precondition not satisfied (at `h[b]` or `h.set(b, …)`) | the verifier does not know `b < h.len()` there | keep the length in the invariant (R2) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound in the invariant (R4) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)` and
`b as u8` as `clip(u8, b)`; `old(v)` is `v` at the start of the function. For a `&mut h` parameter,
`mut_ref_current(old(h))` is `h` at the start and `mut_ref_future(old(h))` is `final(h)`, `h` at
the end. A bound like `0 <= b < 256` shows up after renaming as
`let tmp%% = 0 in let tmp%% = b in let tmp%% = 256 in tmp%% <= tmp%% && tmp%% < tmp%%`: read it as
`0 <= b < 256`.

---

## Part 1 · `histogram`

Statement: return a new `Vec<u64>` `h` of 256 buckets, one per byte value, where `h[b]` is how
often the byte `b` occurs in `v`. `count(s, x)` is the number of occurrences of `x` in `s`, defined
by peeling off the last element of `s`.

### Building the table

**R1 · `vec![x; n]`** changes the **context**: afterwards the `Vec` has length `n` and every entry
is `x`, that is `h.len() == n` and `h[k] == x` for every `0 <= k < n`. Placeholders: `n: usize`,
the fill value `7u32`.

| Experiment | Verifier |
|---|---|
| off R1 `h = vec![7u32; n];` | ✗ postcondition `h.len() == n` · ✗ postcondition `forall\|k: int\| 0 <= k < n ==> h[k] == 7` · ✘ `spec_vec_len(h) == old(n)` |
| probe `assert(h@ =~= Seq::new(n as nat, \|k: int\| 7u32));` | ✓ known |

With the step off, `h` stays the empty `Vec::new()`, so both clauses fail.

### Bytes as indices

**R2 · a byte as an index** changes the **goal list**: `v[i] as usize` is below 256, and the
verifier knows that by itself (a `u8` is at most 255). Indexing a 256-entry `Vec` with it, by
`h[b]` or `h.set(b, …)`, has the precondition `b < h.len()`, so `h.len() == 256` must be known
there. A loop that changes `h` forgets every fact about `h`, its length included, so the length
goes into the invariant. Placeholders: `v: &Vec<u8>`, a table `h: Vec<bool>` of 256 entries.

| Experiment | Verifier |
|---|---|
| off R2 `h.len() == 256,` | ✗ precondition `h.set(b, true);` · ✗ postcondition `h.len() == 256` |
| probe `assert(b < 256);` | ✓ known |

### Read, then write

**R3 · `let c = h[b]; h.set(b, c + 1);`** changes the **context**: afterwards `h@` is the old `h@`
with position `b` replaced by `c + 1`, that is `old(h)@.update(b, c + 1)`. The length and every
other position are unchanged. `set` requires `b < h.len()` (a precondition goal), and `c + 1` is an
exec `+` with its own overflow goal. Reading first gives the old value a name that the bound (R4)
talks about. Placeholders: `h: &mut Vec<u64>`, `b: usize` with `b < h.len()` and `h[b] < 1000`.

| Experiment | Verifier |
|---|---|
| off R3 `h.set(b, c + 1);` | ✗ postcondition `final(h)[b as int] == old(h)[b as int] + 1` · ✘ `(mut_ref_future(old(h))).view().index(old(b)) == (mut_ref_current(old(h))).view().index(old(b)) + 1` |
| probe `assert(h@ == old(h)@.update(b as int, (c + 1) as u64));` | ✓ known |

Without the `set` only the bumped bucket's clause fails: the length and the other buckets are
still right, because nothing changed them.

### An invariant over every bucket

**R4 · `forall|b: int| 0 <= b < n ==> P(h[b], b)` in the invariant** changes the **goal list**: it
speaks about every bucket at once. One pass changes one bucket, chosen by the data. For that bucket
the pass must re-establish `P`; every other bucket keeps `P` because `set` left it unchanged (R3).
The verifier does this case split by itself. Here `P` is a **bound**, `t[b] <= i`: a bucket grows by
at most 1 per pass, so it is at most the number of passes so far, and the bucket's `c + 1` cannot
overflow (`c <= i < w.len()`, and a length fits in `usize`). Placeholders: `w: &Vec<u8>`, a table
`t: Vec<u64>` of 16 buckets indexed by a byte's high nibble `w[i] / 16`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|b: int\| 0 <= b < 16 ==> t[b] <= i,` | ✗ overflow `t.set(b, c + 1);` · ✗ postcondition `forall\|b: int\| 0 <= b < 16 ==> t[b] <= w.len()` · ✘ `c + 1 < 18446744073709551616` |
| probe `assert(c < w.len());` | ✓ known |

The exercise keeps two invariants of this shape: the bound, and the exact one (`h[b]` is the count
of `b` in the scanned part), which W1 shows on a table of booleans.

### Unfolding the spec function

**R5 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the **context**.
A recursive spec fn on sequences (`seen` in the guide, `count` in the exercise) peels off the last
element. So unfolding `seen(s.subrange(0, k + 1), x)` needs "the longer prefix without its last
element is the shorter prefix". The verifier does not see that by itself. `=~=` makes it compare the
two sequences element by element (extensionality), and afterwards the unfolding works.
Placeholders: `s: Seq<u8>`, `k: int` with `0 <= k < s.len()`, a byte `x`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `seen(s.subrange(0, k + 1), x) == (seen(s.subrange(0, k), x) \|\| s[k] == x)` |

**R6 · `assert(s.subrange(0, s.len() as int) =~= s);`** changes the **context**: the prefix of full
length **is** `s`. After a loop the invariant speaks of `v@.subrange(0, v.len())`, and the
postcondition of `v@`; this step connects the two. Placeholders: `s: Seq<u8>`, a byte `x`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(s.subrange(0, s.len() as int) =~= s);` | ✗ postcondition `seen(s, x)` |

### Worked combination

**W1 · R1 + R2 + R3 + R4 + R5 + R6:** mark which bytes occur in `v`, in a table `h` of 256
booleans. Start from 256 `false`s (R1). Invariant: the length (R2), and for every bucket `b` at once
(R4), `h[b]` says whether `b` occurs in the scanned part. Body: unfold `seen` one element (R5), then
set the bucket of `v[i]` (R2, R3). After the loop the scanned part is all of `v` (R6).

| Experiment | Verifier |
|---|---|
| off W1 `forall\|b: int\| 0 <= b < 256 ==> h[b] == seen(v@.subrange(0, i as int), b as u8),` | ✗ postcondition `forall\|b: int\| 0 <= b < 256 ==> h[b] == seen(v@, b as u8)` |
| off W1 `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | ✗ invariant maintained `h[b] == seen(v@.subrange(0, i as int), b as u8)` |
| probe `assert(h[0] == seen(v@, 0u8));` | ✗ unknown |
| off W1 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `h[b] == seen(v@, b as u8)` |

The probe sits before the R6 step: at that point the verifier knows `h[0]` only for the prefix of
length `v.len()`, not for `v@`. The exercise is W1 with counts in place of booleans: the bucket is
read and written back plus one (R3), and the counts need the bound of R4 as a second invariant.

## Traps

- **`c + 1` needs a bound on `c`.** A second invariant, `h[b] <= i` for every bucket `b`, gives one
  (R4); without it the bump is a "possible arithmetic underflow/overflow".
- **The loop forgets `h.len()`** because it changes `h` (R2). Without `h.len() == 256` in the
  invariant, `h[b]` and `h.set(b, …)` fail their precondition and the length postcondition fails.
- **`count` does not unfold by itself** on `v@.subrange(0, i + 1)` (R5). Without the step the count
  invariant is "not satisfied at end of loop body", even though it is true.
- **The scanned part is not `v@` until you say so** (R6): after the loop, assert
  `v@.subrange(0, v.len() as int) =~= v@`, or the count postcondition fails.
- **`subrange` takes `int`.** In spec code `i + 1` on a `usize` is already an `int`, but a bare `i`
  is a `usize`: write `v@.subrange(0, i as int)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| 256 zero buckets | `let mut h: Vec<u64> = vec![0u64; 256];` | R1 |
| a byte as an index | `let b = v[i] as usize;` with `h.len() == 256` in the invariant | R2 |
| bump one bucket | `let c = h[b]; h.set(b, c + 1);` | R3 |
| a fact about every bucket | `invariant forall\|b: int\| 0 <= b < 256 ==> …` | R4 |
| the bump cannot overflow | `invariant forall\|b: int\| 0 <= b < 256 ==> h[b] <= i` | R4 |
| unfold a last-element spec fn one step | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | R5 |
| the full prefix is the whole sequence | `assert(v@.subrange(0, v.len() as int) =~= v@);` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
