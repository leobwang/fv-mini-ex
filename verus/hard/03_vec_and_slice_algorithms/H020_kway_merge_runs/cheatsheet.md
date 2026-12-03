# H020 · K-way merge of sorted runs: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants,
`u64`, `usize`, `Vec` and its view `v@`, `push`, `spec fn`, `proof fn`, `old(v)`/`final(v)` for a
`&mut` parameter, and a recursive spec fn that peels off the last element (M037, M039).
**New here:** a `Vec<Vec<u64>>` and `map_values`, a cursor vector, the `as usize` cast in spec
code, induction lemmas over a family of sequences, multisets of growing prefixes, an `Option`
result, a `loop` left by `return` with a `decreases` measure, and the last-element invariant.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H020` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | in a lemma: the recursive call (R4) or the split (R5); after a loop: a lemma call |
| precondition not satisfied (or "index in bounds for this access") | a call's `requires`, or an index `v[i]`, is not known to hold there | the bound in `requires` (R1) or in the invariant (R8) |
| possible arithmetic underflow/overflow | an exec `+` may leave its type's range | a bound on the value (R2) |
| invariant not satisfied at end of loop body | invariant + one pass of the body do not give the invariant again | a lemma call or `broadcast use` in the body, or a stronger invariant (R9) |
| invariant not satisfied before loop | the invariant is false when the loop starts | a lemma about the start values (`lemma_nothing_consumed`) |
| loop must have a decreases clause | a `loop` or `while` without `decreases` | `decreases e` (R8) |
| decreases not satisfied at end of loop | `e` was not shown smaller (or, for an `int`, not shown >= 0) after a pass | the lemma that says the measure drops |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met (pointing into `seq.rs`, `vec.rs` or `slice.rs`) | a spec-code use such as `rs[k]` whose range condition is not known there. Not an error: it is printed only beside a real error in the same function | fix the real errors; the note goes with them |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)` and a slice's
length as `length(v)`; a bare parameter is `old(x)`, its value at entry, and `tmp%` is the index
being checked.

---

## Part 1 · `merge_runs`

Statement: given runs, a `Vec` of `Vec<u64>` each sorted, return one sorted `Vec<u64>` that holds
exactly their elements, with multiplicity: `r@.to_multiset() == all_ms(views(runs@))`. `views`
maps `r@` over the runs (`map_values`), and `all_ms(rs)` adds up the multisets of every run of
`rs`, peeling off the last run. The intended algorithm keeps a cursor `pos[k]` per run and each
pass takes the smallest head `runs[m][pos[m]]` (a linear scan, standing in for a priority queue).
The helpers `consumed` and `remaining` are the ghost bookkeeping for that loop, and the five
milestones are the facts it needs.

### Runs and cursors

**R1 · a `Vec<Vec<u64>>`** changes the **goal list** when read: `rows[k][j]` needs both
`k < rows.len()` and `j < rows[k].len()` ("index in bounds"). `rows[k]@` is row `k`'s view, and
`rows@.map_values(|r: Vec<u64>| r@)` is the sequence of all the views. Its entry `k` is `rows[k]@`,
which the verifier knows without help, so `views(runs@)[m]` and `runs[m]@` are interchangeable in
the exercise. Placeholders: `rows: &Vec<Vec<u64>>`, `k j: usize`.

| Experiment | Verifier |
|---|---|
| off R1 `j < rows[k as int].len(),` | ✗ precondition `rows[k][j]` |
| probe `assert(rows@.map_values(\|r: Vec<u64>\| r@)[k as int] == rows[k as int]@);` | ✓ known |

**R2 · `pos[m] = pos[m] + 1` on a `Vec<usize>`** changes the **context**: `pos@` becomes
`old(pos)@.update(m, old(pos)[m] + 1)` and every other cursor keeps its value. The `+ 1` adds an
overflow goal; a bound `pos[m] < n` for some `usize` `n` (in the exercise, run `m`'s length) pays
for it. Placeholders: `pos: &mut Vec<usize>`, `m n: usize`.

| Experiment | Verifier |
|---|---|
| off R2 `pos[m as int] < n,` | ✗ overflow `pos[m] = pos[m] + 1;` · ✘ `tmp% + 1 < 18446744073709551616` |
| probe `assert(pos[m as int] == old(pos)[m as int] + 1);` | ✓ known |

**R3 · `(p + 1) as usize` in spec code** changes the **goal**: the cast from `int` truncates when
`p + 1 > usize::MAX`, so `s.update(m, (s[m] + 1) as usize)` is known to store `s[m] + 1` only with
a bound. A lemma that speaks about the advanced cursor this way carries the bound in `requires`
(the exercise's `rs[m].len() <= usize::MAX`, which the caller gets for free: a `Vec`'s length is a
`usize`). Placeholders: `s: Seq<usize>`, `m n: int` with `s[m] < n`.

| Experiment | Verifier |
|---|---|
| off R3 `n <= usize::MAX,` | ✗ postcondition `s.update(m, (s[m] + 1) as usize)[m] == s[m] + 1` |
| probe `assert((s[m] + 1) as usize == s[m] + 1);` | ✓ known |

### Induction over a family of runs

**R4 · a proof fn with `decreases rs.len()` and a call on `rs.drop_last()`** changes the
**context** by the call's `ensures` for the shorter family. A fold such as `taken(rs, pos)` (guide)
or `consumed(rs, pos)` (exercise) peels off the last row; the verifier unfolds that one step itself,
and the recursive call supplies the rest. `pos` is never shortened, so the call reads the same
cursors. Here the frame fact: cursors that agree on the rows of `rs` give the same fold.
Placeholders: `rs: Seq<Seq<u64>>`, `pos q: Seq<usize>`, the fold `taken` = the sum of the cursors.

| Experiment | Verifier |
|---|---|
| off R4 `r4_frame(rs.drop_last(), pos, q);` | ✗ postcondition `taken(rs, pos) == taken(rs, q)` |

**R5 · a case split on the row that changes** changes the **goal list**: one goal per branch. When
the updated index `m` is the last row, the last term changes and the shorter family does not see
the update at all: the frame lemma (R4) on `rs.drop_last()` says so. Otherwise the last term is
unchanged and the recursive call handles row `m`. Placeholders: `m: int` with
`0 <= m < rs.len() <= pos.len()`, any new value `v: usize`.

| Experiment | Verifier |
|---|---|
| off R5 `r4_frame(rs.drop_last(), pos, pos.update(m, v));` | ✗ postcondition `taken(rs, pos.update(m, v)) == taken(rs, pos) - pos[m] + v` |
| off R5 `r5_set(rs.drop_last(), pos, m, v);` | ✗ postcondition `taken(rs, pos.update(m, v)) == taken(rs, pos) - pos[m] + v` |

### Multisets

**R6 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;`** changes the **context** of the
function or block it sits in: "`t.push(x).to_multiset()` is `t.to_multiset().insert(x)`", "the
empty sequence has the empty multiset" and the like become known. A prefix one element longer is
not seen to be a `push` until an `=~=` assert says so (the equality sits inside `to_multiset(…)`'s
argument). Regrouping `a.add(b.insert(x))` as `a.add(b).insert(x)` needs no step. Placeholders:
`t: Seq<u64>`, `p: int` with `0 <= p < t.len()`.

| Experiment | Verifier |
|---|---|
| off R6 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `t.subrange(0, p + 1).to_multiset() == t.subrange(0, p).to_multiset().insert(t[p])` |
| off R6 `assert(t.subrange(0, p + 1) =~= t.subrange(0, p).push(t[p]));` | ✗ postcondition `t.subrange(0, p + 1).to_multiset() == t.subrange(0, p).to_multiset().insert(t[p])` |
| probe `assert(t.to_multiset().add(t.subrange(0, p + 1).to_multiset()) == t.to_multiset().add(t.subrange(0, p).to_multiset()).insert(t[p]));` | ✓ known |

The same holds for the **prefix of full length** (`r6_full_prefix`): `t.subrange(0, t.len() as int)`
is not seen to be `t` inside `to_multiset(…)` until an `=~=` assert says so. `lemma_all_consumed`
needs this step on `rs.last()`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(t.subrange(0, t.len() as int) =~= t);` | ✗ postcondition `t.subrange(0, t.len() as int).to_multiset() == t.to_multiset()` |

The broadcast use also has to be repeated inside a loop body: the body does not see one written
before the loop.

### The scan and the loop

**R7 · an `Option<usize>` result** changes the **goal**: `match res { None => A, Some(i) => B }`
in `ensures` is one boolean, and the arm that applies depends on `res`. The same can be written one
line per arm: `res is None ==> A` (`is` tests which variant `res` is) and
`res matches Some(i) ==> B` (`matches` tests the variant and binds `i` for the right of the `==>`);
each line holds trivially when `res` is the other variant. `return Some(i);` inside a
loop leaves at once and is checked against the `ensures` only; falling out of the loop reaches the
code after it with the invariant at the end of the range. Placeholders: `v: &[u64]`, `x: u64`.

| Experiment | Verifier |
|---|---|
| off R7 `forall\|k: int\| 0 <= k < i ==> v[k] != x,` | ✗ postcondition `None => forall\|k: int\| 0 <= k < v.len() ==> v[k] != x,` · ✘ `!(old(v).view().index(k) == old(x))` |
| probe `assert(forall\|k: int\| 0 <= k < v.len() ==> v[k] != x);` | ✓ known |

**R8 · `loop` with `invariant` and `decreases`, left by `return`** changes the **goal list**: a
`loop` has no condition, so the body decides when to stop. `decreases e` adds "e is smaller after
every pass, and (for an `int`) still >= 0"; without it Verus refuses the loop. After
`if … { return …; }` the rest of the body knows the condition was false. In the exercise the
measure is the ghost `remaining(views(runs@), pos@)`, a `nat`, and `lemma_consume_one` says it
drops. Placeholders: `v: &[u64]`, the index `i: usize`.

| Experiment | Verifier |
|---|---|
| off R8 `i <= v.len(),` | ✗ precondition `v[i] == 0` · ✘ `tmp% < (length(v))` |
| off R8 `decreases v.len() - i,` | ✗ termination `loop` |
| probe `assert(i < v.len());` | ✓ known |

### A sorted output

**R9 · the last-element invariant** changes the **goal list**: one more invariant, guarded by
`out.len() > 0`, saying the last entry pushed is `<=` everything that may still be pushed.
`ascending(out@)` alone does not survive a `push`: the body never compares the new entry with the
old last one. In the exercise "everything that may still be pushed" is every head
`runs[k][pos[k]]` of a run with `pos[k] < runs[k].len()`. Placeholders: `v: &[u64]` ascending, the
even entries copied into `out`.

| Experiment | Verifier |
|---|---|
| off R9 `out.len() > 0 ==> forall\|k: int\| i <= k < v.len() ==> out@.last() <= v[k],` | ✗ invariant maintained `ascending(out@),` |
| probe `assert(out.len() > 0 ==> out@.last() <= v[i as int]);` | ✓ known |

### Worked combinations

**W1 · R3 + R4 + R5:** advancing cursor `m` by one raises `taken` by exactly one. It is R5 with
`v = (pos[m] + 1) as usize`, plus R3's bound, here from a row's length as in the exercise:
`pos[m] < rs[m].len() <= usize::MAX`.

| Experiment | Verifier |
|---|---|
| off W1 `rs[m].len() <= usize::MAX,` | ✗ postcondition `taken(rs, pos.update(m, (pos[m] + 1) as usize)) == taken(rs, pos) + 1` |
| off W1 `r5_set(rs, pos, m, (pos[m] + 1) as usize);` | ✗ postcondition `taken(rs, pos.update(m, (pos[m] + 1) as usize)) == taken(rs, pos) + 1` |

`lemma_consume_one` is this shape twice over: one induction gives the multiset fact and the
measure fact together.

**W2 · R1 + R7:** the index of a longest row, or `None` when every row is empty. One scan with a
candidate `best: Option<usize>`; the invariant is the `ensures` with `rows.len()` replaced by `k`,
one line per arm, written with `is` and `matches` (R7). `#![auto]` at the start of a `forall`
accepts the trigger Verus picks and silences its low-confidence note (Reading the verifier output).

| Experiment | Verifier |
|---|---|
| off W2 `best is None ==> forall\|j: int\| #![auto] 0 <= j < k ==> rows[j].len() == 0,` | ✗ invariant maintained `best matches Some(i) ==> i < k` · ✗ postcondition `res is None ==> forall\|k: int\| #![auto] 0 <= k < rows.len() ==> rows[k].len() == 0` · ✘ `spec_vec_len(old(rows).view().index(k)) == 0` |
| off W2 `best matches Some(i) ==> i < k && rows[i as int].len() > 0 && forall\|j: int\| #![auto] 0 <= j < k ==> rows[j].len() <= rows[i as int].len(),` | ✗ precondition `if n > rows[i].len() {` · ✗ postcondition `res matches Some(i) ==> i < rows.len() && rows[i as int].len() > 0` |

Without the `None` arm the first `Some` cannot be shown to be a longest row so far; without the
`Some` arm nothing is known about `i`, not even that `rows[i]` is in bounds. The exercise's
`argmin_head` is this scan with the heads `runs[k][pos[k]]` in place of the lengths, over the runs
with `pos[k] < runs[k].len()` only.

## Traps

- **Call `lemma_consume_one` before `pos[m] = pos[m] + 1`.** Its facts are about the old `pos@`;
  afterwards `pos@` is already the updated sequence.
- **The broadcast use must be repeated inside the loop body** (R6): the body does not see the one
  before the loop, and `r.push(x)` needs it.
- **`(pos[m] + 1) as usize` truncates in spec code** (R3). Without `rs[m].len() <= usize::MAX`
  the lemma cannot show that the update stores `pos[m] + 1`.
- **The runs' sortedness must be restated in the loop invariant (loop isolation).** The
  `requires` are not known inside a loop, and the last-element invariant needs the sortedness
  when cursor `m` moves on to the next element of run `m`. `argmin_head`'s scan restates its
  `requires` for the same reason.
- **`consumed` and `remaining` never shorten `pos`.** A lemma on `rs.drop_last()` passes the same
  `pos`, and its `requires` say `rs.len() <= pos.len()`.
- **The prefix of full length is not the run** until an `=~=` assert says so (R6,
  `r6_full_prefix`), inside `lemma_all_consumed`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| entry `j` of run `k` | `runs[k][j]` (needs `k < runs.len()`, `j < runs[k].len()`) | R1 |
| the runs as sequences | `runs@.map_values(\|r: Vec<u64>\| r@)`; entry `k` is `runs[k]@` | R1 |
| advance a cursor | `pos[m] = pos[m] + 1;` (needs a bound on `pos[m]`) | R2 |
| the advanced cursor in spec code | `pos.update(m, (pos[m] + 1) as usize)` with `requires … <= usize::MAX` | R3 |
| a lemma over a family of runs | `decreases rs.len()` and `if rs.len() > 0 { lemma(rs.drop_last(), …); }` | R4 |
| a lemma about one changed cursor | `if m == rs.len() - 1 { frame(rs.drop_last(), …); } else { lemma(rs.drop_last(), …); }` | R5 |
| multiset facts about `push` and empty | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | R6 |
| a prefix one element longer | `assert(t.subrange(0, p + 1) =~= t.subrange(0, p).push(t[p]));` | R6 |
| the prefix of full length | `assert(t.subrange(0, t.len() as int) =~= t);` | R6 |
| an optional index | `-> (res: Option<usize>)`, `res is None ==> …`, `res matches Some(i) ==> …` | R7 |
| a loop that stops from inside | `loop invariant … decreases e, { if done { return …; } … }` | R8 |
| a sorted output built by push | `invariant r.len() > 0 ==> forall\|k: int\| … ==> r@.last() <= …` | R9 |
| a running best over a scan | `invariant best is None ==> …, best matches Some(i) ==> …` | W2 |
| silence a low-confidence trigger note | `forall\|k: int\| #![auto] …` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
