# H118 · DRAM rank controller and the tFAW window: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, enums and `match`, `Option`,
structs and `&mut self` with `old(self)`/`final(self)`, `Vec` and `v@`, `spec fn`, `proof fn`,
recursive spec fns with `decreases`, `Seq` (`push`, `last`, `drop_last`), a `Ghost<Seq<…>>` log
with cache fields tied to it by `well_formed`, and the push/`drop_last` extensionality step for a
"latest event" spec fn. **New here:** writing the cache invariant yourself, with an explicit
`#![trigger …]` on a per-bank `forall`; a window of the latest entries kept by `push` and
`remove(0)`; a `Vec` of a `Copy` struct with struct update syntax and `set`; the push step for a
filtered log; induction with a two-index `ensures`; a counting lemma whose `requires` ranges over
an index that the recursive call shifts.

**Domain words.** A DRAM *rank* is a group of banks behind one command bus. A *bank* has rows and
one row buffer: at most one row is *open*. **ACT** (activate) opens a row, **RD**/**WR** read or
write it, **PRE** (precharge) closes it. JEDEC timing parameters are minimum gaps in clock cycles.
Per bank: **tRCD** ACT to RD/WR, **tRAS** ACT to PRE, **tRP** PRE to ACT, **tWR** WR to PRE.
Rank-wide, between ACTs of any banks: **tRRD**, the gap between two ACTs, and **tFAW**, the
*four-activate window*: an ACT comes at least tFAW after the ACT four before it. The exercise
freezes one rank of 8 banks, tRCD = 14, tRAS = 33, tRP = 14, tWR = 16, tRRD = 4, tFAW = 24 and
nothing else (no tCCD, no refresh, no bank groups). The **window theorem**: no 24-cycle window
holds more than four ACTs, so the rank's peak current stays bounded. tFAW is what gives it here:
tFAW > 4 · tRRD, and under tRRD and the bank rules alone, ACTs to six different banks at cycles
0, 4, …, 20 would all fall in one 24-cycle window.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H118` checks that.
To try a step of the exercise itself, copy `problem.rs`, edit the copy and run
`tools/check-file <copy>.rs`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| Could not automatically infer triggers for this quantifier | a `forall` whose body starts with `let`s (or has no suitable term) has no trigger; nothing is verified | write `#![trigger e]` after `forall\|b: usize\|`, with `e` a term your code mentions (R1) |
| precondition not satisfied, on `in_range(prev)` at a `ready` call | the per-bank `forall` of `well_formed` did not fire at `bank`, so the cached cycle has no bound | a trigger the exec read `self.banks[bank]` mentions (R1) |
| possible arithmetic underflow/overflow, at `self.recent[…] + 4` and at `self.recent[…] + 24` | no bound on the window's entries (Verus prints the ✔/✘ tree under the first error only) | a `< 2^62` bound in the window clause (R2) |
| postcondition not satisfied, on `final(self).well_formed()` | after the update some cache does not match the new log | the push lemma call before the log changes (R4), the `set` (R3), or the window update (R2) |
| postcondition not satisfied, on `final(self).recent.len() <= 4` | the window kept a fifth entry | `remove(0)` when it was full (R2) |
| postcondition not satisfied, on `r == legal_next(…)` | a `true` without the condition, or a `false` without a reason | the early `if !ok { return false; }` with the right `ok` |
| postcondition not satisfied, on a two-index `forall` of an induction lemma | the hypothesis is missing, or the solver did not see the new entry as the last entry of a push | the recursive call, and the push-form assert (R5) |
| precondition not satisfied, on `0 <= m <= s.len()` at a recursive call | the index in the `requires` does not fit the shorter Seq | shift it: `if m == s.len() { m - 1 } else { m }` (R6) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees, `final(self)` appears as `(mut_ref_future(old(self)))`, `v.len()` as
`spec_vec_len(v)` and `v[k]` as `v.view().index(k)`.

---

## Part 1 · `well_formed`

Statement: not frozen. `well_formed` is the invariant you write: `new` must establish it for the
empty log, and `try_issue` must keep it while returning exactly `legal_next`. So it has to say
everything the O(1) check reads: per bank, each `BankCache` field is its spec fn of
`bank_log(log, b)`, with a bound on the cached cycles; and `recent` is the tail of `acts(log)`
(at most 4 entries), with a bound on its entries.

### Choosing the trigger of the per-bank forall

**R1 · `#![trigger e]`** right after `forall|k: usize|` changes the **context**: the `forall`
becomes a fact about a particular `k` only where a term of `e`'s shape is mentioned. A body that
starts with `let`s has no automatic trigger (Verus stops: "Could not automatically infer
triggers"), so name one. Several `#![trigger …]` lines are alternatives: any one fires it. Pick
the term your code mentions: in the guide (and in `try_issue`) the exec read `lanes[k]` mentions
`lanes@[k]`; `lane_log(log, k)` is never mentioned there. Placeholders: `booths_ok(lanes, log)`,
3 lanes, cache bound `1_000_000`, the exec `p + 5`.

| Experiment | Verifier |
|---|---|
| off R1 `#![trigger lanes[k as int]]` | ✗ overflow `Some(p) => p + 5,` · ✘ `p + 5 < 18446744073709551616` |

With only the second trigger left, nothing in `r1_next_free` mentions `lane_log(log, k)`, so the
bound on `p` is never known. In the exercise, `#![trigger bank_log(self.log@, b)]` fails the same
way, as "precondition not satisfied" on `ready`'s `in_range(prev)`.

### The window of the latest ACTs

**R2 · a window of the latest entries kept in a `Vec`** changes the **goal list** of every
append: the window clause (its length is `min(K, s.len())`, and entry `i` is entry
`s.len() - w.len() + i` of `s`) must hold for `s.push(t)`. `w.push(t)` adds the new entry; when
the window was full, `w.remove(0)` drops the oldest, so the window is `old(w)@.push(t)` without
its first entry. Both index facts follow by themselves. Placeholders: `tail_ok(w, s)` with
`K = 3`, `r2_slide(w, s, t)`.

| Experiment | Verifier |
|---|---|
| probe `assert(w@[w.len() - 1] == t);` | ✓ known |
| off R2 `w.remove(0);` | ✗ postcondition `tail_ok(final(w)@, s.push(t)),` · ✗ postcondition `&&& w.len() == if s.len() < 3 { s.len() } else { 3 }` · ✘ `(mut_ref_future(old(w))).view().len() == if old(s).push(old(t)).len() < 3 { old(s).push(old(t)).len() } else { 3 }` |

In the exercise `K = 4` and `s = acts(log)`. Add the `< 2^62` bound to the same per-index
`forall`: `try_issue` adds 4 and 24 to window entries in exec code.

## Part 2 · `new`

Statement: a `Rank` with an empty log that satisfies your `well_formed`.

### A Vec of a Copy struct

**R3 · a `Vec` of a `Copy` struct** changes the **context** in three ways. `let c = v[k];` is a
copy, with `c == v@[k]`. `Lane { closed: true, ..c }` (struct update syntax) is `c` with one field
replaced; the other fields are `c`'s. `v.set(k, c2)` gives `final(v)@ == old(v)@.update(k, c2)`:
slot `k` changes, every other slot keeps its value. `vec![c, c, c]` and `vec![c; 3]` each build
three copies. An `Option` field is read in exec code with `c.last.is_some()` / `is_none()`,
which return `c.last is Some` / `c.last is None`, or with `if let Some(p) = c.last { … }` (or
`match`), which knows `c.last == Some(p)` inside the branch.
Placeholders: `Lane { last, closed }`, `r3_close(v, k)`.

| Experiment | Verifier |
|---|---|
| probe `assert(c2.last == c.last);` | ✓ known |
| probe `let b = c.last.is_none(); assert(b == (c.last is None));` | ✓ known |
| probe `if let Some(p) = c.last { assert(c.last == Some(p)); }` | ✓ known |
| probe `let w = vec![c, c, c]; assert(w.len() == 3 && w@[2] == c);` | ✓ known |
| probe `let w = vec![c; 3]; assert(w.len() == 3 && w@[2] == c);` | ✓ known |
| off R3 `v.set(k, c2);` | ✗ postcondition `final(v)@[k as int].closed,` · ✘ `(mut_ref_future(old(v))).view().index(old(k)).closed` |

`new` uses the `vec![c; n]` form: one `BankCache` with all four fields `None`, eight times. `bank_log`
and `acts` of the empty log unfold to the empty `Seq` by themselves, so your foralls hold with no
proof line.

## Part 3 · `try_issue`

Statement: `try_issue(bank, cmd, now)` returns `legal_next(old log, bank, cmd, now)`, appends
`(bank, cmd, now)` iff it returns `true`, keeps `well_formed`, and never lets `recent` grow past 4
entries. The log is ghost, so the check reads only `banks[bank]` and `recent`.

### The push step for a filtered log

**R4 · `assert(log.push(x).drop_last() =~= log);`** changes the **context** for a *filtered* log
(`lane_log` in the guide, `bank_log` and `acts` in the exercise). With it, the filter of
`log.push((k, t))` steps back to the filter of `log` for **every** key: the pushing key gains `t`
at the end, the others are unchanged. One assert serves the whole `forall|k2|`. Placeholders:
`r4_push(log, k, t)`.

| Experiment | Verifier |
|---|---|
| probe `assert(log.push((k, t)).last() == (k, t));` | ✓ known |
| off R4 `assert(log.push((k, t)).drop_last() =~= log);` | ✗ postcondition `forall\|k2: usize\| #[trigger] lane_log(log.push((k, t)), k2)` |

Milestone 1 needs it twice: once for the rank log (`bank_log` for every bank, and `acts`), and
once for bank `b`'s own log (`open_row` and `last_time` of `bank_log(log, b).push((c, t))`). In
`try_issue`, call the milestone in a `proof { }` block before `self.log` changes; then R3's `set`
for bank `bank` plus the milestone's `forall` cover every bank, and R2's update covers `recent`.

## Part 4 · `window_bound`

Statement: for every log with `legal_log(log)` and every cycle `t`, at most 4 entries of
`acts(log)` lie in `[t, t + 24)`. Three milestones lead there: the ACT cycles are sorted and four
places apart means 24 cycles apart (milestone 2); a count over a Seq whose first `m` entries are
below the window (milestone 3); the window bound for any such Seq (milestone 4).

### Induction with a two-index ensures

**R5 · induction on a log with a two-index `ensures`** changes the **goal list**. The recursive
call on `log.drop_last()` puts the hypothesis in the **context** for *every* pair `i <= j` (and
`i + 2 <= j`), not only neighbours; the new entry needs facts about the old last entries, and the
legality of the last step supplies them. When that legality is a spec fn of the filtered Seq of
`log.drop_last()` (`spaced_ok(cars(…), …)` in the guide, `rank_ok(acts(…), …)` in the exercise)
and the filter tests an enum variant (`is Car`, `is Act`), the solver does not line the filter of
`log` up with the push by itself. Assert the push form: it names the new entry's place.
Placeholders: `cars(log)` (seconds of `Car` events), `gapped(log)`, spacing 2 and 10.

| Experiment | Verifier |
|---|---|
| off R5 `r5_sorted(log.drop_last());` | ✗ postcondition `forall\|i: int, j: int\| 0 <= i <= j < cars(log).len() ==> cars(log)[i] <= cars(log)[j],` · ✗ postcondition `==> cars(log)[i] + 10 <= cars(log)[j],` · ✘ `cars(old(log)).index(i) <= cars(old(log)).index(j)` · ✘ `cars(old(log)).index(i) + 10 <= cars(old(log)).index(j)` |
| probe `assert(cars(log).last() == log.last().1);` | ✓ known |
| off R5 `assert(cars(log) == cars(log.drop_last()).push(log.last().1));` | ✗ postcondition `forall\|i: int, j: int\| 0 <= i <= j < cars(log).len() ==> cars(log)[i] <= cars(log)[j],` · ✗ postcondition `==> cars(log)[i] + 10 <= cars(log)[j],` |

The probe shows the last entry is known: what is missing is the link between the indices of
`cars(log)` and those of the shorter Seq.

### A count whose requires ranges over an index

**R6 · a lemma whose `requires` quantifies over an index range** (`forall|k| 0 <= k < m ==> …`),
called recursively on `s.drop_last()`, changes the **goal** at the call: `m` must fit the shorter
Seq. When `m == s.len()` the last entry is itself below `lo`, so it is not a hit, and the call
moves to `m - 1`. Placeholders: `hits(s, from, to)` (entries in `[from, to)`), `r6_after`.

| Experiment | Verifier |
|---|---|
| probe `r6_after(s.drop_last(), lo, hi, m);` | ✗ precondition `0 <= m <= s.len(),` · ✘ `tmp%% <= tmp%%` |
| off R6 `r6_after(s.drop_last(), lo, hi, if m == s.len() { m - 1 } else { m });` | ✗ postcondition `hits(s, lo, hi) <= s.len() - m,` |

The exercise's milestone 3 is this lemma on `count_in`.

### Worked combination

**W1 · R5 + R6:** a sorted Seq where entries two places apart are at least 10 apart (what
`r5_sorted` gives) has at most 2 entries in any `[t, t + 10)`; the neighbour spacing 2 alone
would allow 5. Induction peeling the last entry:
the recursive call covers a last entry outside the window. Inside it, `s[n - 3] + 10 <= s[n - 1]
< t + 10` puts `s[n - 3]`, and by sortedness every earlier entry, below `t`; `r6_after` at
`m = n - 2` leaves at most one hit in `r`. With `n <= 2`, `r6_after` at `m = 0`.

| Experiment | Verifier |
|---|---|
| off W1 `w1_window(r, t);` | ✗ postcondition `hits(s, t, t + 10) <= 2,` |
| off W1 `r6_after(r, t, t + 10, n - 2);` | ✗ postcondition `hits(s, t, t + 10) <= 2,` |
| off W1 `r6_after(r, t, t + 10, 0);` | ✗ postcondition `hits(s, t, t + 10) <= 2,` |

The exercise's milestone 4 is the same shape with four places and 24 cycles: work out which
entry the tFAW forall puts below `t`, how many leading entries that makes, and from which length
on that entry exists. The verifier finds the "every earlier entry is below `t`" step from the
two foralls by itself; you only choose `m`.

## Traps

- **`well_formed` is yours, and it must be inductive.** `new` proves it for the empty log and
  `try_issue` keeps it, so a clause that a legal command can break (a length bound on the log,
  say) makes `try_issue` unprovable. `true` is not enough either: `ready` needs `in_range`.
- **Name the trigger.** The per-bank `forall` has `let`s in its body, so Verus infers none; a
  trigger on `bank_log(…)` compiles but never fires in `try_issue` (R1).
- **Bound everything exec code adds to.** `ready`'s `p + gap` needs `in_range` on `act`, `pre`,
  `wr`; the tRRD and tFAW checks add 4 and 24 to `recent` entries, so the window clause carries
  `< 2^62` (R2).
- **Call milestone 1 with the old log**, before `self.log = Ghost(…)`.
- **The other banks need no line** in `try_issue`: their slots are unchanged by `set`, and the
  milestone's `forall` says their `bank_log` is unchanged too.
- **`recent` is read before it changes.** Compute `n = self.recent.len()` and the check first;
  slide the window only for an accepted ACT.
- **Two-index foralls, not neighbour facts.** "Each ACT 4 after the previous" does not give the
  window theorem: five ACTs 4 apart span only 16 cycles and fit in `[t, t + 24)`. The tFAW fact
  (four places apart means 24 cycles apart) does, and the induction states it, with the
  sortedness, for all pairs (R5).
- **The shifted `m`.** `lemma_count_after`'s recursive call needs `m <= s.len() - 1` (R6).
- **The time-order `requires`** (`now` at least the last logged cycle) models the command bus.
  The proof does not use it.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a per-bank fact that the exec read fires | `forall\|b: usize\| #![trigger self.banks@[b as int]] b < 8 ==> { let c = …; … }` | R1 |
| keep the last K entries of a log in a Vec | `w.push(t); if n == K { w.remove(0); }` with clause `w@[i] == s[s.len() - w.len() + i]` | R2 |
| copy, change one field, write back | `let c = v[k]; let c2 = S { f: x, ..c }; v.set(k, c2);` | R3 |
| n copies of a Copy value | `vec![c; 8]` | R3 |
| test an `Option` field in exec code | `c.f.is_none()`, `c.f.is_some()`, or `if let Some(p) = c.f { … }` | R3 |
| filter of a pushed log, every key | `assert(log.push(x).drop_last() =~= log);` | R4 |
| sorted / k-apart for all pairs | recursive call on `log.drop_last()`, then `assert(f(log) == f(log.drop_last()).push(t));` | R5 |
| recursive call with an index `requires` | `lemma(s.drop_last(), …, if m == s.len() { m - 1 } else { m })` | R6 |
| at most K entries in a window | peel the last; if it is in the window, the count lemma with `m` = the number of leading entries the K-apart forall puts below `t` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
