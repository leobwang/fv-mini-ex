# H091 · Redo is idempotent under a crash during recovery: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `forall`, `Seq` and its
`len`/indexing/`update`, tuples `(a, b, c)` with `.0 .1 .2`. M037's `drop_last` unfolding. M166's
`redo_spec` (the same body over `u64`s there, over `nat`/`int` here).
**New here:** induction lemmas over a log (a recursive call on `log.drop_last()`), calling a lemma
at an intermediate value, unfolding a spec fn over a concatenation `a + b`, bridging two `forall`s
whose triggers differ, `assert forall … implies … by { … }` with per-index lemma calls, `=~=` to
get an equation that can be substituted, and splitting a sequence with `take`/`skip`.

**Redo recovery (frozen in the exercise).** A page is a pair `(pageLSN, value)`. An LSN (log sequence
number) numbers an update; a page's pageLSN is the LSN of the last update written into it. A log
record `(lsn, pid, value)` says "update `lsn` set page `pid` to `value`". `redo_spec(s, log)` replays
`log` from the pages `s` in order (it peels off the LAST record, like M037's `sum`). It applies a
record only when `pid < s.len()` and `lsn > s[pid].0` (the ARIES pageLSN test), writing
`(lsn, value)` into page `pid`; otherwise it skips the record. `recover(d, log)` is
`redo_spec(d, log)`: what recovery computes from the disk `d`.

**A crash during recovery (frozen).** Recovery replays into memory and writes pages back to disk one
at a time, in any order. If it crashes after the first `i` records, memory holds
`r = recover(s, log.take(i))`, and each of the 8 pages is either back on disk (it holds `r[p]`) or
not (it still holds `s[p]`). `crash(disk, buf, flushed)` is that disk:
`Seq::new(8, |p| if flushed[p] { buf[p] } else { disk[p] })`. The theorem says recovery from the
crashed disk ends where an uninterrupted recovery does:
`recover(crash(s, recover(s, log.take(i)), mask), log) == recover(s, log)`. With `i = log.len()`
and every page flushed, the crashed disk is `recover(s, log)` itself, so this contains plain
idempotence `recover(recover(s, log), log) == recover(s, log)`.

```
 s:   p0 = (3, 10)   p1 = (0, 0)        log: (4, 1, 5)  (5, 0, 9)  (6, 1, 8)     i = 2
 memory after log.take(2):   p0 = (5, 9)    p1 = (4, 5)
 mask = [true, false, …]:    disk p0 = (5, 9) (flushed)   p1 = (0, 0) (not flushed)
 replay log from that disk:  (4, 1, 5): 4 > 0 -> p1 = (4, 5)   (5, 0, 9): 5 > 5? no -> skip
                             (6, 1, 8): 6 > 4 -> p1 = (6, 8)   result p0 = (5, 9), p1 = (6, 8)
 = replay from s, uninterrupted.
 (Only p0 and p1 are shown: no record touches p2…p7, so they hold s's pages throughout.)
```

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H091` checks that.
To try a checkpoint on the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what is known at the end of the proof fn does not imply that clause | the lemma call or `assert` that supplies the missing fact |
| precondition not satisfied (`failed precondition` under a lemma's `requires`) | at that call, the lemma's `requires` is not known | an earlier lemma call that gives it (lengths: `lemma_redo_len`; bounds: `lemma_redo_newest`) |
| assertion failed (on an `assert forall … implies Q by { … }`, pointing at `Q`) | the block does not prove `Q` for an arbitrary index | the per-index lemma call missing from the block |
| note: recommendation not met | an index `s[p]` in spec code is not known to be in range; information printed beside a real error | the length lemma at the right arguments |
| recursive function must have a decreases clause (before verification) | a `proof fn` that calls itself needs a measure | add `decreases log.len(),` (or `b.len()`) after the `ensures` |
| `redo_spec(old(s), old(log)).index(old(p)).0 >= old(log).index(j).0 ✘` | the tree writes every parameter as `old(x)`, and `s[p]` as `s.index(p)` | nothing: read `old(x)` as `x` |
| `… =~= …` followed by `datatype is opaque here` | a failed `==` between sequences or tuples; the tree cannot split it further | the missing `=~=` step or lemma call |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error | nothing; only the `verification results::` line counts |

---

## Part 1 · `redo_restart` and its milestones

Statement: for 8 pages `s`, any log, any crash point `0 <= i <= log.len()` and any set of flushed
pages `mask`, recovering from `crash(s, recover(s, log.take(i)), mask)` gives `recover(s, log)`.
No order on the LSNs is assumed. The milestones are optional helpers whose statements are given:
`lemma_redo_len`, `lemma_redo_compose`, `lemma_redo_page`, `lemma_redo_newest`,
`lemma_redo_dominated`.

### Induction lemmas over a log

**R1 · a recursive call inside a `proof fn`** changes the **context**: it is induction. To prove a
property `P(log)` of a recursive spec fn for every `log`, call the lemma itself on
`log.drop_last()`. Its `ensures` `P(log.drop_last())` becomes known, and the verifier's one-level
unfolding of the spec fn finishes `P(log)`. The lemma needs `decreases log.len(),`, which makes the
call legal, and the body is `if log.len() > 0 { … }`, so the empty log is the base case.
Placeholders: the ledger `post(bal, txs)` (transaction `(acct, amt)` adds `amt` to account `acct`).

| Experiment | Verifier |
|---|---|
| off R1 `r1_len(bal, txs.drop_last());` | ✗ postcondition `post(bal, txs).len() == bal.len()` |
| probe `assert(post(bal, txs.drop_last()).len() == bal.len());` | ✗ unknown |

The probe sits before the call: the fact for the shorter log is exactly what the call supplies.

**R2 · a lemma call at an intermediate value** changes the **context** with the lemma's `ensures`
**at the arguments you pass**, and nowhere else. Unfolding `post(bal, txs)` one level shows the test
`acct < b.len()` on `b = post(bal, txs.drop_last())`; the verifier knows nothing about `b`'s length
until the length lemma is called on exactly those arguments. In the exercise, `redo_spec`'s test
`pid < t.len()` needs the same call wherever it is read: in `lemma_redo_page` for both runs, in
`lemma_redo_newest`, and in `redo_restart` before the per-page lemmas, whose `requires` mention
lengths. Placeholders: `post`, an account `k`.

| Experiment | Verifier |
|---|---|
| off R2 `r1_len(bal, txs.drop_last());` | ✗ postcondition `post(bal, txs)[k] == post(bal, txs.drop_last())[k] + txs.last().1` |
| probe `assert(post(bal, txs.drop_last()).len() > k);` | ✗ unknown |
| probe `assert(post(bal, txs.skip(1)).len() == bal.len());` | ✗ unknown |

The second probe sits after the call: it is about other arguments, so the call says nothing about it.

### Composition over a concatenation

**R3 · `assert((a + b).drop_last() =~= a + b.drop_last());`** changes the **context**. `a + b` is
`a` followed by `b`. To unfold a spec fn on `a + b` one level (it peels off the last entry), the
verifier needs "`a + b` without its last entry is `a` followed by `b` without its last entry". It
does not see that by itself; `=~=` compares the two element by element. `(a + b).last() == b.last()`
it knows already. Induct on `b` (`decreases b.len()`), not on `a`. In the exercise this is
`lemma_redo_compose`. Placeholders: `best(s)`, the largest entry of `s` (0 if none is larger).

| Experiment | Verifier |
|---|---|
| off R3 `assert((a + b).drop_last() =~= a + b.drop_last());` | ✗ postcondition `best(a + b) >= best(a)` |
| probe `assert((a + b).last() == b.last());` | ✓ known |

### A forall in the ensures

**R4 · `assert forall|j: int| 0 <= j < s.len() - 1 implies #[trigger] s[j] == s.drop_last()[j] by {}`**
changes the **context**: it bridges two quantifiers. The recursive call's `forall` fires only on
terms `s.drop_last()[j]`, its trigger; the goal's `forall` is about `s[j]`. The bridge mentions
both, so for every `j` the call's fact about `s.drop_last()[j]` becomes a fact about `s[j]`. In the
exercise this is the step in `lemma_redo_newest`, whose second `ensures` is a `forall` over
`log[j]`. (`lemma_redo_dominated` needs no bridge: there the `forall` is in the `requires`, and the
call's `requires` for the shorter log is proved from it by itself.) Placeholders: `best`.

| Experiment | Verifier |
|---|---|
| off R4 `assert forall\|j: int\| 0 <= j < s.len() - 1 implies #[trigger] s[j] == s.drop_last()[j] by {}` | ✗ postcondition `forall\|j: int\| 0 <= j < s.len() ==> #[trigger] s[j] <= best(s)` |
| probe `assert(forall\|j: int\| 0 <= j < s.len() - 1 ==> s[j] <= best(s.drop_last()));` | ✗ unknown |

The probe asks for the call's fact in terms of `s[j]`: it is not known until the bridge.

### Page by page

**R5 · `assert forall|k: int| R(k) implies Q(k) by { lemma(…, k); }`** changes the **context**: it
proves `Q(k)` for an arbitrary `k`, calling a per-index lemma for that `k` inside the block, then
`∀ k. R(k) ⟹ Q(k)` is known. The block may split cases (`if mask[p] { … } else { … }`) and call
different lemmas in each branch. In the guide the `ensures` is an `==` between sequences written
directly, which Verus proves element by element, so the forall (plus the lengths from R1) is
enough. In the exercise the pointwise fact is `redo_spec(c, a)[p] == r[p]`, with a flushed page
using milestones 3, 4 and 5 and an unflushed page milestone 3. Placeholders: `post`, `zero_at`
(transactions that all move 0 leave account `k` alone).

| Experiment | Verifier |
|---|---|
| off R5 `assert forall\|k: int\| 0 <= k < bal.len() implies #[trigger] post(bal, txs)[k] == bal[k] by { zero_at(bal, txs, k); }` | ✗ postcondition `post(bal, txs) == bal` |

**R6 · `assert(b1 =~= b2);`** changes the **context**: from equal lengths and a pointwise `forall`
it makes `b1 == b2` known. Only an `==` lets the verifier replace `b1` by `b2` inside another term
such as `post(b1, txs)`; a forall over indices does not. In the exercise, the compose calls need
`redo_spec(c, a) == r` as an equation, so after R5's forall comes
`assert(redo_spec(c, a) =~= r);`. Placeholders: `post`, two ledgers `b1`, `b2`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(b1 =~= b2);` | ✗ postcondition `post(b1, txs) == post(b2, txs)` |
| probe `assert(b1 == b2);` | ✓ known |

The probe shows that `assert(b1 == b2);` would do the same job: an `==` between sequences written
directly in an `assert` is also proved element by element. A `==` inside a spec fn body or a `<==>`
is not (E119).

### Splitting the log

**R7 · `assert(s =~= s.take(i) + s.skip(i));`** changes the **context**: `s.take(i)` is the first
`i` entries and `s.skip(i)` the rest. The verifier knows each one's entries, but not that the two
glued together are `s`; after the step, a lemma about `a + b` applies to `s`. In the exercise it is
`assert(log =~= a + log.skip(i));` with `a = log.take(i)`, followed by `lemma_redo_compose` from
`c` and from `s`. Placeholders: `best`, `r3_append`.

| Experiment | Verifier |
|---|---|
| off R7 `assert(s =~= s.take(i) + s.skip(i));` | ✗ postcondition `best(s) >= best(s.take(i))` |

### Worked combination

**W1 · R1 + R2 with two starting points:** two ledgers that agree on account `k` still agree on `k`
after the same transactions. Stating the lemma for **any** two starts `b1`, `b2` is what lets the
recursive call apply: the intermediate ledgers `post(b1, txs.drop_last())` and
`post(b2, txs.drop_last())` are again two starts that agree on `k`. The test `acct < b.len()` is read
on both, so both lengths are needed (R2). `lemma_redo_page` has this shape.

| Experiment | Verifier |
|---|---|
| off W1 `w1_same(b1, b2, txs.drop_last(), k);` | ✗ postcondition `post(b1, txs)[k] == post(b2, txs)[k]` |
| off W1 `r1_len(b1, txs.drop_last());` | ✗ postcondition `post(b1, txs)[k] == post(b2, txs)[k]` |
| off W1 `r1_len(b2, txs.drop_last());` | ✗ postcondition `post(b1, txs)[k] == post(b2, txs)[k]` |

The exercise puts these together: five inductions like R1/W1 (with R3 in compose and R4 in newest),
then R2's lengths, R5's per-page forall with a case split, R6, and R7 with two compose calls.

## Traps

- **Full idempotence is not enough.** `recover(recover(s, log), log) == recover(s, log)` handles
  only `i = log.len()` with every page flushed. A crash mid-recovery mixes old and new pages, so
  the proof goes page by page: show that replaying `a = log.take(i)` again from the crashed disk
  gives back the memory `r`, then split the log (R7) and compose.
- **No LSN order is needed, and none is assumed.** The pageLSN test only ever raises a page's
  pageLSN, so after a replay a page's pageLSN is at least every lsn of a record for it
  (`lemma_redo_newest`), and a page that high is left alone by the same records
  (`lemma_redo_dominated`). Neither fact needs increasing LSNs.
- **The crash model is one flush point for the whole disk.** In `crash`, page `p` holds either
  `s[p]` (never written back) or `r[p]` (written back with memory as it was at the crash). A real
  buffer pool may also have written page `p` after an earlier record `j < i` and dirtied it again
  without writing, leaving `redo_spec(s, log.take(j))[p]` on disk. The theorem does not cover that
  disk, but the same milestones prove it: per page, split `a = log.take(j) + a.skip(j)`; the
  disk page survives `log.take(j)` (milestones 4 and 5), then compose and milestone 3 finish.
- **Lengths are never automatic.** `redo_spec(s, log).len() == s.len()` needs induction
  (`lemma_redo_len`), and it must be called at each intermediate argument where a page test or a
  `requires` reads it (R2). Without it the errors are "precondition not satisfied" at a lemma call,
  or "postcondition not satisfied" with "note: recommendation not met" at the index.
- **The milestone stubs have no `decreases`.** A recursive call without one is rejected before
  verification: "recursive function must have a decreases clause". Add `decreases log.len(),`
  (`decreases b.len(),` for compose).
- **Induct on the right sequence.** `redo_spec` peels off the last record, so in compose induct on
  `b`, the end of `a + b`; then `(a + b).drop_last() =~= a + b.drop_last()` (R3).
- **A forall over `log.drop_last()[j]` says nothing about `log[j]`** until a line mentions both (R4).
- **Name things with `let`.** In proof code `let a = log.take(i); let r = redo_spec(s, a);
  let c = crash(s, r, mask);` keeps the asserts short; they are spec values, no `ghost` needed.
- **`crash` builds exactly 8 pages** with `Seq::new(8, …)`. Its length is known by itself; the length
  of `redo_spec(c, a)` is not (R2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction over a log | `decreases log.len(),` then `if log.len() > 0 { lemma(…, log.drop_last(), …); }` | R1 |
| a fact about an intermediate replay | call the lemma at exactly those arguments: `lemma_redo_len(s, log.drop_last());` | R2 |
| unfold a spec fn on `a + b` | `assert((a + b).drop_last() =~= a + b.drop_last());` (induct on `b`) | R3 |
| a forall ensures from a forall ensures on the shorter log | `assert forall\|j: int\| 0 <= j < log.len() - 1 implies #[trigger] log[j] == log.drop_last()[j] by {}` | R4 |
| a per-index fact with lemma calls | `assert forall\|p: int\| 0 <= p < 8 implies #[trigger] f(p) == g(p) by { if m[p] { … } else { … } }` | R5 |
| an equation from a pointwise fact | `assert(x =~= y);` (lengths known first) | R6 |
| split a sequence at `i` | `assert(log =~= log.take(i) + log.skip(i));` | R7 |
| a lemma about two starting states | state it for any `s1`, `s2` that agree on `p`; recurse on both | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
