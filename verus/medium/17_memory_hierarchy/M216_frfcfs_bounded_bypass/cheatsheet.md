# M216 · FR-FCFS with a row-hit cap: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `while` loops with
invariants and `decreases`, `assert`, enums and `match`, structs with spec fns, `&mut self` with
`old(self)`/`final(self)` in `ensures`, `Vec` and its view `v@`, `Seq`, tuples. **New here:**
induction over an event trace (one recursive call per `match` arm), a recursive "first index from
`i`" spec fn and the search loop for it, `Seq::new` as the view of two parallel Vecs, `Vec::remove`,
and `==` between structs that hold a `Seq`.

Symbols. A DRAM **bank** reads and writes through a **row buffer** that holds one **open row**.
A request to the open row is a **row hit**; any other request first closes the row and opens its
own. **FR-FCFS** (first-ready, first-come first-served) serves the oldest row hit before older
requests to other rows; it is the usual memory-controller policy, because hits are cheap. Left
alone it can starve the oldest request (the **head**, `q[0]`) forever while hits keep arriving, so
controllers cap the hits that may pass over the head: here at 4 in a row (`streak < 4`).
**Bounded bypass** is the safety form of "no starvation": a count, not "eventually served". On
a `Seq` `q`: `q.push(x)` appends `x`, `q.remove(i)` drops entry `i` (later entries move down one
place), `q.drop_first()` drops `q[0]`. `Seq::new(n, |k: int| f(k))` is the sequence of length `n` with
entry `k` equal to `f(k)`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M216` checks that.
To try a step of the exercise, copy `problem.rs`, edit the copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on the `ensures` of a proof fn that recurses over a trace | an arm of the `match` has no induction hypothesis for the rest of the trace | the recursive call in that arm (R1, W1) |
| postcondition not satisfied, at a `return i` or the final `i` of a search loop | the invariant does not tie `i` to the spec's answer, or the exit does not give `i == len` | the "answer from `i` is the answer from 0" invariant, and `i <= len` (R3) |
| postcondition not satisfied on a `final(self).view() == spec(old(self).view())` clause | the struct `==` needs its `Seq` field compared entry by entry, or a field was not updated | `assert(new.q =~= …);` first (R6, W2); check both Vecs were changed (R5) |
| precondition not satisfied, pointing into `std_specs/vec.rs` | a `v[i]` read or `v.remove(i)` whose index is not known to be below `v.len()` | a bound from the branch, the invariant or `well_formed` (R5) |
| assertion failed on an `=~=` assert | the two sequences differ at some entry, or their lengths differ: often one parallel Vec was not changed | change both Vecs the same way (W2) |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `v[k]` as `v.view().index(k)` and a parameter `t` as `old(t)`. For a
`&mut` parameter, `mut_ref_current(old(v))` is `old(v)` (the start) and `mut_ref_future(old(v))`
is `final(v)` (the end). `clip(nat, e)` is `e as nat`.

---

## Part 1 · `bounded_bypass`

Statement: from any state `s` with `s.streak <= 4`, and for every trace `evs` of arrivals and
picks, `bypasses(s, evs) <= 4 - s.streak`: the head is passed over at most `4 - streak` more times
before it is served. `bypasses` is 0 when `s.q` is empty (no head). With the given `head_stays`
(a bypassing Pick and an Arrive keep `q[0]`), every counted bypass is against the same request.

### Induction over a trace

**R1 · induction over an event trace** changes the **context**. A recursive call of the lemma on
the rest of the trace, `evs.drop_first()`, at the state the spec fn recurses on, adds the lemma's
`ensures` for that smaller trace: the induction hypothesis. A trace spec matches on `evs[0]`, so
the proof matches too, with one call per arm, because each arm moves the state differently. The
`decreases evs.len()` of the lemma makes each call legal. Placeholders: the guide's `outstanding(p,
evs)`, the unacknowledged packets after a trace of `Send`/`Ack` events.

| Experiment | Verifier |
|---|---|
| off R1 `r1_outstanding(p + 1, evs.drop_first());` | ✗ postcondition `outstanding(p, evs) <= p + evs.len(),` |
| off R1 `r1_outstanding(if p > 0 { (p - 1) as nat } else { 0 }, evs.drop_first());` | ✗ postcondition `outstanding(p, evs) <= p + evs.len(),` |

Each arm fails on its own: the hypothesis of one arm says nothing about the state of the other.

### Worked combination

**W1 · R1 with a capped counter:** a retry budget. `retries(l, evs)` counts the resends before
the link gives up (`tries` reached 3). The bound `3 - l.tries` shrinks by one on each resend, and
the `Timeout` arm recurses only where `tries < 3`, so the call there has `tries + 1 <= 3` and its
`requires` holds. The exercise is this shape with `streak`, cap 4, and `choice(s) > 0` as the
"resend" condition.

| Experiment | Verifier |
|---|---|
| off W1 `w1_retry_budget(Link { tries: l.tries, sent: l.sent + 1 }, evs.drop_first());` | ✗ postcondition `retries(l, evs) <= 3 - l.tries,` |
| off W1 `w1_retry_budget(Link { tries: l.tries + 1, sent: l.sent + 1 }, evs.drop_first());` | ✗ postcondition `retries(l, evs) <= 3 - l.tries,` |

## Part 2 · `find_hit`

Statement: return `first_hit(self.view().q, self.open_row, 0)`: the index of the oldest request to
the open row, or the queue length when there is none.

### Unfolding a first-index spec fn

**R2 · a recursive spec fn with an index parameter** changes the **context** one level at a time:
each call that a line mentions unfolds once, and the call that unfolding produces stays folded
until a line mentions it. `first_at(s, x, 0)` unfolds to `first_at(s, x, 1)` (because `s[0] != x`),
and that needs its own mention. Placeholders: the guide's `first_at(s, x, i)` on a shelf of item
codes `s: Seq<u8>`.

| Experiment | Verifier |
|---|---|
| probe `assert(first_at(s, x, 0) == first_at(s, x, 1));` | ✓ known |
| off R2 `assert(first_at(s, x, 1) == 1);` | ✗ postcondition `first_at(s, x, 0) == 1,` |

### The search loop

**R3 · invariant "the answer from `i` is the answer from 0"** changes the **goal list**: with
`f(i) == f(0)` the loop needs no `forall`. It holds at `i == 0` by itself. A pass that moves on
from a non-match keeps it, because the body's mention of `f(i)` unfolds to `f(i + 1)` (R2). A match
at `i` returns `i`, which is `f(i)`. At the exit, `i <= len` and the failed guard give `i == len`,
and `f(len) == len`. Placeholders: `v: &Vec<u8>`, `x: u8`.

| Experiment | Verifier |
|---|---|
| off R3 `i <= v.len(),` | ✗ postcondition `r == first_at(v@, x, 0),` |
| off R3 `first_at(v@, x, i as nat) == first_at(v@, x, 0),` | ✗ postcondition `r == first_at(v@, x, 0),` |
| probe `assert(first_at(v@, x, i as nat) == first_at(v@, x, (i + 1) as nat));` | ✓ known |

Without `i <= v.len()` only the final `i` fails (the exit no longer gives `i == len`). Without the
`first_at` invariant both returns fail. The probe sits after the `if`, where `v[i] != x` is known.

### The view of parallel Vecs

**R4 · `Seq::new(n, |k: int| (a[k], b[k]))`** changes the **context**: it is the spec view of two
parallel Vecs as one sequence of pairs. Its length `n` and every entry below `n` are known with no
step, so a loop over `a` can talk about the view directly. An entry at or past `n` is unknown.
Placeholders: the guide's `Shelf` (`titles`, `holders`) and its `state().slots`.

| Experiment | Verifier |
|---|---|
| probe `assert(sh.state().slots.len() == 3);` | ✓ known |
| probe `assert(sh.state().slots[1] == (sh.titles[1], sh.holders[1]));` | ✓ known |
| probe `assert(sh.state().slots[1].1 == sh.holders[1]);` | ✓ known |
| probe `assert(sh.state().slots[3] == (sh.titles[3], sh.holders[3]));` | ✗ assertion `assert(sh.state().slots[3] == (sh.titles[3], sh.holders[3]));` · ✘ `sh.state().slots.index(3).0 =~= sh.titles.view().index(3)` |

In the exercise the view's length is `self.rows.len()`, so `find_hit` loops over `self.rows` and
compares `self.rows[i]`, while its invariant names `first_hit(self.view().q, …)`.

## Part 3 · `serve`

Statement: the exec pick. Choose `c == choice(old view)`, remove request `c` from both Vecs, open
its row, update `streak`, keep `well_formed`, and leave the view at `pick(old view)`.

### Removing an entry

**R5 · `v.remove(i)`** changes the **goal**, then the **context**: it adds the goal
`i < v.len()` ("precondition not satisfied", pointing into `std_specs/vec.rs`). Afterwards it has
returned the old `v[i]`, and `v@` is the old `v@.remove(i)`: later entries moved down one place,
and the length is one less. Placeholders: `v: &mut Vec<u64>` of length 4.

| Experiment | Verifier |
|---|---|
| off R5 `r = v.remove(1);` | ✗ postcondition `r == old(v)[1],` · ✗ postcondition `final(v)@ == old(v)@.remove(1),` · ✘ `r == (mut_ref_current(old(v))).view().index(1)` |
| probe `let bad = v.remove(3);` | ✗ precondition `let bad = v.remove(3);` · ✗ postcondition `final(v)@ == old(v)@.remove(1),` |

The probe runs after the first `remove`, when only 3 entries are left; it also breaks the length,
so the postcondition fails too.

### `==` between structs

**R6 · `==` between two structs that hold a `Seq`** changes the **goal** only field by field, and
the solver compares the `Seq` fields as whole values. The entry-by-entry comparison that `==`
between two `Seq`s gets when written directly in an `assert` or `ensures` is not applied inside a
struct. So assert the field with `=~=` first; afterwards the struct `==` follows. Placeholders: the
guide's `ShelfState { slots, loans }`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(s.push((7, 7)).drop_last() =~= s);` | ✗ postcondition `(ShelfState { slots: s.push((7, 7)).drop_last(), loans: 0 }) == (ShelfState { slots: s, loans: 0 }),` · ✘ `old(s).push((7, 7)).drop_last() == old(s)` |

The tree prints the field as `==`, not `=~=`: no extensionality was tried.

### Worked combination

**W2 · R4 + R5 + R6:** lend the book in slot `k` of the shelf. Remove slot `k` from both parallel
Vecs (R5), so the pair sequence (R4) loses entry `k`; then assert the pair sequence with `=~=`
(R6), so the struct `==` in the `ensures` follows.

| Experiment | Verifier |
|---|---|
| off W2 `self.holders.remove(k);` | ✗ assertion `assert(self.state().slots =~= old(self).state().slots.remove(k as int));` · ✗ postcondition `final(self).titles.len() == final(self).holders.len(),` |
| off W2 `assert(self.state().slots =~= old(self).state().slots.remove(k as int));` | ✗ postcondition `final(self).state() == (ShelfState {` · ✘ `(mut_ref_future(old(self))).state().slots == (mut_ref_current(old(self))).state().slots.remove(old(k))` |

`serve` is W2 with the choice of `c` in front: `find_hit` only when `streak < 4`, and its result
only when it is a real index.

## Traps

- **Call the Pick-arm lemma only where `bypasses` recurses** (`choice(s) > 0`). There the
  `requires` `pick(s).streak <= 4` holds because `choice(s) > 0` forces `s.streak < 4`. Where
  `choice(s) == 0`, `bypasses` is 0 and nothing is needed.
- **The head does not move until it is served.** `pick` with `choice > 0` removes a later entry
  and `arrive` appends, so `q[0]` stays the same request (the given lemma `head_stays` states it),
  and `bypasses` keeps counting against it. That is why the bound depends only on `streak`, and
  why the proof never looks at the queue.
- **`choice` falls back to the head** in two cases: the cap is reached (`streak == 4`), or no
  request hits the open row (`first_hit == q.len()`). Test both before using `find_hit`'s result,
  and skip `find_hit` at the cap: calling it anyway breaks `c == choice(..)` and, through
  `streak + 1`, `well_formed`.
- **`first_hit` takes a `nat` index:** write `first_hit(self.view().q, self.open_row, i as nat)`.
- **Remove from both Vecs.** Forgetting `ids` breaks `well_formed` (`ids.len() == rows.len()`) and
  the `=~=` assert.
- **`find_hit` before the removes is about `old(self)`.** Nothing has changed yet, so its `ensures`
  is exactly `choice(old(self).view())`'s `first_hit`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction over a trace, one call per arm | `if evs.len() > 0 { match evs[0] { A(..) => { lemma(step_a(s), evs.drop_first()); }, B => { … } } }` | R1 |
| a capped counter bound through the induction | call the lemma only where the spec recurses (the cap is not reached) | W1 |
| see one level of a first-index spec fn | `assert(first_at(s, x, 1) == 1);` mentions the next call | R2 |
| a search loop for a first-index spec fn | `while i < v.len() invariant i <= v.len(), f(i as nat) == f(0) decreases v.len() - i { if v[i] == x { return i; } i = i + 1; } i` | R3 |
| read the view of two parallel Vecs | `Seq::new(n, \|k: int\| (a[k], b[k]))[k] == (a[k], b[k])` for `k < n`: no step | R4 |
| take entry `i` out of a Vec | `let x = v.remove(i);` (needs `i < v.len()`) | R5 |
| `==` between structs with a `Seq` field | `assert(new.field =~= expected);` first | R6 |
| remove entry `k` from parallel Vecs and match the view | `a.remove(k); b.remove(k); assert(self.view().q =~= old(self).view().q.remove(k as int));` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
