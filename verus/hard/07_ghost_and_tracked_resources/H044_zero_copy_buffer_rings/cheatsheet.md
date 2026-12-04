# H044 · Zero-copy buffer handoff through submission and completion queues: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`/`spec fn`/`proof fn` with `requires`/`ensures`, `&mut` parameters
with `old`/`final`, structs, `Vec` and `v@`, `Seq` (`push`, `drop_first`), `Map` (`dom().contains`,
`m[k]`, `insert`, `remove`), `forall` with `#[trigger]`, recursion with `decreases`. From E097: a
tracked `Map` of permissions with `tracked_insert` and `tracked_remove`. From E098: `PCell<u64>`
and its permission `PointsTo<u64>`, the link `perm.id() == c.id()`, the contents `*perm.value()`,
`c.read(Tracked(..))` and `c.write(Tracked(..), v)` (here the permission is an owned local `q`,
so it is lent: `c.read(Tracked(&q))`, `c.write(Tracked(&mut q), v)`). From M087 and M089: `Tracked<T>` fields
changed through `.borrow_mut()`, `let tracked` locals, `Tracked(..)` in parameters, results and
patterns, a `Ghost` field set from a spec expression, a `wf()`-style predicate, and computing a
spec fn's body in exec code. **New here:** a tracked `Seq` of permissions kept in step with an exec
`Vec` (`tracked_push`, `tracked_pop_front` next to `push`, `remove(0)`); `PointsTo::is_exclusive`,
which turns "I hold two permissions" into "they are for different cells"; lending one element of a
tracked `Seq` or `Map` with `tracked_borrow` (under an `if` for a map); a recursive proof fn over a
tracked collection that takes a permission as `&mut` and gives it back unchanged; and writing the
invariant yourself.

**The model.** io_uring is Linux's asynchronous I/O interface. The application posts requests on
a submission queue (SQ); the device takes them, works on the buffers by itself, and posts the
finished ones on a completion queue (CQ). "Zero-copy" means the buffers are never copied: only the
right to touch them moves. The subset modeled is one SQ and one CQ whose entries are buffer
indices, run sequentially: the device's steps `device_fetch` and `device_complete` are ordinary
calls, with no timing and no interrupts. Buffer `i` is the cell `bufs[i]: PCell<u64>`; touching it
needs a permission `p: PointsTo<u64>` with `p.id() == bufs[i].id()`. Whoever holds the permission
owns the buffer. A permission is a tracked value: Verus never lets it be copied, but it lets it be
dropped silently, so the frozen `ensures` say where each one goes: every function pins `sq_perms@`,
`dev@` and `cq_perms@` exactly, and only `device_complete` may change a buffer, posting a
permission that holds `dev_result` of what `dev` held. That `reap` hands back the device's result
of the input is then `wf()`'s job.

| Spec | Meaning |
|---|---|
| `r.bufs@[i]` | buffer `i`, a `PCell<u64>` |
| `r.sq@`, `r.cq@` | the SQ and the CQ: buffer indices, head first |
| `r.sq_perms@`, `r.cq_perms@` | the permissions of the SQ and CQ entries, in the same order as `sq`, `cq` (a tracked `Seq`) |
| `r.dev@` | the permissions of the buffers the device is working on, keyed by index (a tracked `Map<nat, _>`) |
| `r.submitted@` | ghost `Map<nat, u64>`: each submitted buffer's input value |
| in flight | submitted and not yet reaped: in `sq`, a key of `dev`, or in `cq` |
| `dev_result(x)` | `x % 251`, the device's work: a spec fn, so exec code computes `x % 251` itself |
| `s.last()` | the last entry of a `Seq` `s` (`device_complete`'s `ensures`: the permission it posted) |
| `r.wf()` | the invariant: **yours to write**. `new` (given) ensures it; every other `ensures` is frozen |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H044` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `final(self).wf()`, `✘` on a **length** clause of your `wf` | a permission was not moved along with its index (or was dropped) | the tracked push or pop next to the exec one (R1, R2) |
| the same, `✘` on a **contents** clause (`… == self.submitted@[…]`) | `submitted` changed at an index that is still in flight elsewhere, as far as the verifier knows; or the device did not write its result | the milestone calls before the permission moves (W2); in `device_complete`, the write |
| precondition not satisfied at `tracked_pop_front()` (into `seq.rs`) | the tracked `Seq` is not known to be non-empty | a length clause in `wf` that ties it to the exec `Vec` (R2) |
| precondition not satisfied at `self.bufs[i]` (into `std_specs/vec.rs`) | `i < bufs.len()` is not known | the device-key bound in `wf` |
| E0308 `mismatched types`, expected `&PointsTo<u64>` (or `&mut PointsTo<u64>`), found `PointsTo<u64>`, at `.read(Tracked(q))` / `.write(Tracked(q), ..)` | the owned local passed where `read` wants a shared and `write` a mutable reference | `Tracked(&q)` for `read`, `Tracked(&mut q)` for `write` (rustc's "consider borrowing here" / "consider mutably borrowing here") |
| precondition not satisfied at `.read(..)` / `.write(..)` (into `cell/pcell.rs`) | the permission is not known to be for this cell (`p.id() == bufs[i].id()`) | `wf`'s device-key id clause |
| postcondition not satisfied on a frozen `final(self).sq_perms@ == …`, `dev@ == …` or `cq_perms@ == …` | a permission was not moved as the `ensures` says (dropped, or not the one popped) | the tracked push, pop, insert or remove next to the exec one (R1, R2) |
| postcondition not satisfied on `*final(self).cq_perms@.last().value() == dev_result(..)` | `device_complete` did not write the device's result | read, then write `x % 251` through the permission |
| precondition not satisfied at `s.tracked_borrow(k)` | `0 <= k < s.len()` is not known | a `requires` or the recursion's range (R4) |
| precondition not satisfied at `m.tracked_borrow(k)` (into `map.rs`) | the key is not known to be present | `if m.dom().contains(k) { … }` (R5) |
| `cannot take mutable borrow of ghost-mode place` | `self.sq_perms@.tracked_push(..)` or `…@.tracked_pop_front()`: `@` is a spec copy | `self.sq_perms.borrow_mut().…` (R1, R2) |
| `expression has mode spec, expected mode proof` | `&self.sq_perms@` passed where a tracked `&Seq` is expected | `self.sq_perms.borrow()` (W2) |
| E0507 ``cannot move out of `self.sq_perms` which is behind a mutable reference`` | `let tracked Tracked(s) = self.sq_perms;` | lend it: `self.sq_perms.borrow()` |
| E0308 `mismatched types` at the call, after `let tracked Tracked(s) = &self.sq_perms;` | rustc's help for the error above: the pattern still makes `s` a `Seq`, not a reference | `self.sq_perms.borrow()`, not a pattern |
| E0507 `cannot move out of a shared reference` | `&s` after that pattern (rustc's next help) | the same |
| E0596 ``cannot borrow `p` as mutable`` | `&mut p` on a by-value parameter `Tracked(p)` | `let tracked mut q = p;`, then `&mut q` (R3) |
| `ill-formed unwrap_parameter header` | `Tracked(mut p)` in the parameter list (rustc's help for E0596) | the same rebinding |
| E0382 ``borrow of moved value`` | the permission was used after `tracked_push` (or a return) moved it | use it first: the milestone calls go before the push |
| ``The Verus types 'nat' and 'int' can only be used in ghost code`` | a milestone called in plain exec code | put the calls in `proof { … }` |
| E0308 `mismatched types` at `tracked_insert(i, p)` or `Ghost(…insert(i as nat, q.value()))` | a `usize` where the map wants a `nat`; a `&u64` where it wants a `u64` | `i as nat`; `*q.value()` |

The ✔/✘ trees print `final(s)` as `mut_ref_future(old(s))` and `old(s)` as `mut_ref_current(old(s))`,
drop the `@` of a `Tracked`/`Ghost` field (`(mut_ref_future(old(s))).lids.len()` is
`final(s).lids@.len()`), write `v.len()` as `v.view().len()` and a by-value parameter `k` as
`old(k)`, and `m.dom().contains(k)` as `m.dom().to_iset().contains(k)`.

---

## Part 1 · `wf`

Statement: write the invariant. `new` must establish it on empty queues, every function requires it
and gives it back, and `reap`'s frozen facts about the permission it returns (its id, and that it
holds `dev_result` of the input) must follow from it. So it says, stage by stage, where each
in-flight buffer's permission sits and what it holds: the SQ and the CQ line up with their tracked
`Seq`s, entry by entry, and every key of `dev` is a buffer index whose permission is for that
buffer.

### A tracked `Seq` next to an exec `Vec`

**R1 · `proof { s.lids.borrow_mut().tracked_push(pc); }`** next to `s.jars.push(j);` changes the
**context**: `s.lids@` is the old one with `pc` appended, as `s.jars@` is the old one with `j`
appended. The `Seq` lives in a `Tracked` field behind `&mut`: `.borrow_mut()` lends it to the proof
fn `tracked_push`, which may only be called in proof code. Leaving the line out drops `pc` without
an error; only `tidy()` notices, because the lengths differ. Placeholders: `s: &mut Shelf`,
`j: usize`, `pc: PointsTo<u64>` (owned), `tidy()` (the lists line up, lid `k` is for jar
`jars[k]`'s cell).

| Experiment | Verifier |
|---|---|
| off R1 `proof { s.lids.borrow_mut().tracked_push(pc); }` | ✗ postcondition `final(s).tidy(),` · ✘ `(mut_ref_future(old(s))).lids.len() == (mut_ref_future(old(s))).jars.view().len()` |
| probe `assert(s.lids@.last() == pc);` | ✓ known |

**R2 · `let j = s.jars.remove(0);` with `let tracked pc = s.lids.borrow_mut().tracked_pop_front();`**
adds the **goals** `s.jars.len() > 0` and `s.lids@.len() > 0` (their `requires`), then changes the
**context**: `j` and `pc` were the heads, and both lists lost their first entry. `tidy()`'s `forall`
then holds for the shifted lists by itself (entry `k` of the new lists is entry `k + 1` of the old
ones), and `remove(0)` gives `drop_first` without an `=~=`. A `let tracked` is allowed directly in
an exec body. Placeholders: `s: &mut Shelf`.

| Experiment | Verifier |
|---|---|
| off R2 `old(s).jars.len() > 0,` | ✗ precondition `let j = s.jars.remove(0);` · ✗ precondition `let tracked pc = s.lids.borrow_mut().tracked_pop_front();` |
| probe `assert(s.jars@ == old(s).jars@.drop_first());` | ✓ known |

The `tracked_pop_front` goal comes from `tidy()`'s length clause: the exec `requires` speaks only
of `jars`. In the exercise, `wf`'s length clauses play that part.

The exercise's `wf` is R1's and R2's `tidy()` shape three times: for `sq`, for `cq` (whose contents
are `dev_result` of the input) and, keyed by index, for `dev`, each with the contents clause added.
It needs no "an index appears only once" clause (Part 2), and no `submitted@.dom().contains(..)`
clause either: R7's facts about the other keys need only that the key differs.

## Part 2 · `submit`, with the milestones `lemma_absent_seq` and `lemma_absent_map`

Statement: `self` is `wf()`, `i` is a buffer index and `p` is its permission, passed by value. Put
`i` on the SQ and `p` itself at the back of `sq_perms` (`final(self).sq_perms@ ==
old(self).sq_perms@.push(p)`: the application does not touch the buffer), and record `*p.value()`
as `i`'s input in `submitted`.
Nothing in the `requires` says that `i` is not already in flight; if it were, overwriting
`submitted[i]` would break `wf`'s contents clause for its other entry. What rules it out is that you
hold `p`.

### Two permissions held at once

**R3 · `a.is_exclusive(pb)`** (in proof code; `a` lent as `&mut`, `pb` as `&`) changes the
**context**: `a.id() != pb.id()`, and `a` is unchanged (its `ensures` says `*final(a) == *old(a)`).
Two permissions held at the same time are for different cells: that is what linearity buys. The
call needs a tracked `&mut`, so a by-value parameter is rebound first with
`let tracked mut a = pa;` (`&mut pa` itself is E0596). Placeholders: `pa: PointsTo<u64>` (owned),
`pb: &PointsTo<u64>`.

| Experiment | Verifier |
|---|---|
| probe `assert(a.id() != pb.id());` | ✗ unknown |
| off R3 `proof { a.is_exclusive(pb); }` | ✗ postcondition `pa.id() != pb.id(),` |
| probe `assert(a == pa);` | ✓ known |

### Lending one element of a tracked collection

**R4 · `lids.tracked_borrow(k)`** lends entry `k` of a tracked `Seq` that is itself lent with `&`.
It adds the **goal** `0 <= k < lids.len()`, then changes the **context**: the reference lent is
`lids[k]`. Here it goes straight into R3. Placeholders: `a: &mut PointsTo<u64>`,
`lids: &Seq<PointsTo<u64>>`, `k: int`.

| Experiment | Verifier |
|---|---|
| off R4 `0 <= k < lids.len(),` | ✗ precondition `a.is_exclusive(lids.tracked_borrow(k));` |

**R5 · `if m.dom().contains(key) { a.is_exclusive(m.tracked_borrow(key)); }`.** `m.tracked_borrow(key)`
lends the value at `key` of a tracked `Map`, and adds the **goal** `m.dom().contains(key)`, which
is not known for an arbitrary key. Test it with an `if`: inside, the goal is known; the fact is then
stated under `m.dom().contains(key) ==>`. Placeholders: `a`, `m: &Map<nat, PointsTo<u64>>`,
`key: nat`.

| Experiment | Verifier |
|---|---|
| probe `a.is_exclusive(m.tracked_borrow(key));` | ✗ precondition `a.is_exclusive(m.tracked_borrow(key));` |
| off R5 `a.is_exclusive(m.tracked_borrow(key));` | ✗ postcondition `m.dom().contains(key) ==> final(a).id() != m[key].id(),` · ✘ `!((mut_ref_future(old(a))).id() == old(m).index(old(key)).id())` |

The probe is the borrow without the `if`.

### Recursion over a tracked collection

**R6 · a recursive proof fn** with `decreases` changes the **goal list**: R3 + R4 at one index,
plus the recursive call for the rest of the range. Its `ensures` `*final(a) == *old(a)` matters
twice: inside, it lets the fact from the earlier `is_exclusive` (about `a` before the call) speak
about `a` after it; outside, a caller needs it to know that `a` is still the permission it lent
(the second failure of the first row is in W2, a caller). The guide's version counts up from `lo`;
the milestone counts down from `n`: when `n > 0`, the recursive call for `n - 1` and R3 + R4 at
index `n - 1` (in the map milestone, key `(n - 1) as nat`, under R5's `if`). Placeholders: `a`, `lids`, `lo: int`.

| Experiment | Verifier |
|---|---|
| off R6 `*final(a) == *old(a),` | ✗ postcondition `forall\|k: int\| lo <= k < lids.len() ==> (#[trigger] lids[k]).id() != final(a).id(),` · ✗ postcondition `forall\|k: int\| 0 <= k < s.jars.len() ==> s.jars[k] != j,` |
| probe `assert(forall\|k: int\| lo <= k < lids.len() ==> lids[k].id() != a.id());` | ✗ unknown |
| off R6 `r6_none_from(a, lids, lo + 1);` | ✗ postcondition `forall\|k: int\| lo <= k < lids.len() ==> (#[trigger] lids[k]).id() != final(a).id(),` · ✘ `!(old(lids).index(k).id() == (mut_ref_future(old(a))).id())` |

The probe sits before the recursive call: only index `lo` is known there.

### The ghost bookkeeping map

**R7 · `m.insert(j, v)` and `m.remove(j)`** on a ghost `Map` change the **context** at key `j`
only: at every other key `x` the value and the membership stay the old ones. The verifier uses that
only when it knows `x != j`; here the `requires` supplies it, in the exercise W2 does.
Placeholders: `m: Map<nat, u64>`, `j x: nat`, `v: u64`.

| Experiment | Verifier |
|---|---|
| off R7 `x != j,` | ✗ postcondition `m.insert(j, v)[x] == m[x],` · ✗ postcondition `m.remove(j).dom().contains(x) == m.dom().contains(x),` · ✘ `old(m).insert(old(j), old(v)).index(old(x)) == old(m).index(old(x))` |

### Worked combination

**W2 · R6 + `tidy()`:** whoever holds the permission of jar `j`'s cell knows that `j` is not on the
shelf. R6 gives "no lid is for `pc`'s cell"; `tidy()` says lid `k` is for the cell of jar
`jars[k]`; equal indices would give equal cells. The tracked field is lent to the proof fn with
`s.lids.borrow()` (not `&s.lids@`, a spec copy). Placeholders: `s: &Shelf`, `j: usize`,
`pc: PointsTo<u64>`.

| Experiment | Verifier |
|---|---|
| off W2 `proof { r6_none_from(&mut a, s.lids.borrow(), 0); }` | ✗ postcondition `forall\|k: int\| 0 <= k < s.jars.len() ==> s.jars[k] != j,` |

The milestones are R6 with the recursion running down from `n`: `lemma_absent_seq` with R4,
`lemma_absent_map` with R5 (keys `0 .. n - 1`, so `n` is `bufs.len()` and `wf` must bound the
keys).

The exercise is W2 three times in **one** `proof { }` block, on three **different** borrowed fields
of `self`, with the same `&mut` local: `lemma_absent_seq` on `self.sq_perms.borrow()` and on
`self.cq_perms.borrow()` (`n`: `self.sq_perms@.len() as int`, `self.cq_perms@.len() as int`),
`lemma_absent_map` on `self.dev.borrow()` (`n`: `self.bufs@.len()`). Then exec `sq.push(i)`, the
`submitted` insert (R7, with `*q.value()`), and R1's tracked push of the local, which moves it into
the ring: so the calls come first.

## Part 3 · `device_fetch` and `device_complete`

Statement: `device_fetch` moves the SQ head to the device: its index leaves `sq` and becomes a key
of `dev`, and its permission moves along unchanged (`dev@ == old(self).dev@.insert(i as nat,
old(self).sq_perms@[0])`). `device_complete(i)` (`dev` holds `i`) does the device's work, writing
`dev_result` of the cell's value through the permission, and posts `i` on the CQ with its
permission: the `ensures` says `cq_perms` gained one entry at the back, for the same cell as
`dev[i]`, holding `dev_result(*old(self).dev@[i as nat].value())`. Neither changes `submitted`.

### Worked combination

**W1 · R2 + R1:** move the head jar of shelf `a` to the back of shelf `b` (both hold the same
cells): exec `remove(0)` and `push` on the jar lists, tracked `tracked_pop_front` and
`tracked_push` on the lids. Placeholders: `a b: &mut Shelf`.

| Experiment | Verifier |
|---|---|
| off W1 `proof { b.lids.borrow_mut().tracked_push(pc); }` | ✗ postcondition `final(b).tidy(),` · ✘ `(mut_ref_future(old(b))).lids.len() == (mut_ref_future(old(b))).jars.view().len()` |

The exercise is W1 split over the two calls, with `dev` between: `device_fetch` is R2 on
`sq`/`sq_perms`, then E097's `tracked_insert(i as nat, p)` into `self.dev.borrow_mut()`.
`device_complete` is E097's `tracked_remove(i as nat)` into a `let tracked mut` local, M089's
read-then-write (`x % 251`) through it (`Tracked(&p)` for `read`, `Tracked(&mut p)` for `write`:
the local is owned), then R1 on `cq`/`cq_perms`.

## Part 4 · `reap`

Statement: `self` is `wf()` with a non-empty CQ. Hand back the CQ head's index `i` and its
permission unchanged (`r.1@ == old(self).cq_perms@[0]`), which is for `bufs[i]` and holds
`dev_result` of `i`'s input; remove `i` from `submitted`. The popped permission's id and contents come from `wf` at once. Removing `i` from
`submitted` is where the work is: every other in-flight entry must keep its recorded input, so `i`
must be in flight nowhere else (R7).

The exercise is R2 on `cq`/`cq_perms` (pop into a `let tracked mut` local), then Part 2's three
milestone calls in one `proof { }` block on the three borrowed fields (`cq_perms` already without
its head), then the `submitted` remove (R7), and `(i, Tracked(p))`.

## Traps

- **Dropping a permission is silent.** Forgetting a `tracked_push` is not an error at that line:
  `wf`'s length clause fails at the return (R1).
- **The bookkeeping needs the index to be unique, and only the permissions say so.** `submit`'s
  `requires` does not rule out a buffer already in flight; the permission you hold does
  (R3, W2). Without the milestone calls, `final(self).wf()` fails on a contents clause.
- **Use a permission before it moves.** The milestone calls come before `tracked_push` (E0382
  after it).
- **`is_exclusive` needs a tracked `&mut`.** Rebind a by-value parameter with
  `let tracked mut q = p;`; `&mut p` is E0596, and rustc's help `Tracked(mut p)` is "ill-formed
  unwrap_parameter header".
- **Lend a tracked field with `.borrow()` / `.borrow_mut()`, never with `@` or a pattern.**
  `&self.sq_perms@` is a spec copy ("expression has mode spec, expected mode proof");
  `let tracked Tracked(s) = self.sq_perms;` is E0507, and rustc's help `&self.sq_perms` is E0308 at
  the call, whose help `&s` is E0507 again.
- **`m.tracked_borrow(k)` needs `k` present.** Inside the map milestone, borrow only under
  `if m.dom().contains(k)` (R5).
- **A milestone's `*final(p) == *old(p)` is load-bearing.** Without it nothing is known about the
  permission after the call, not even its id (R6).
- **`wf` must bound `dev`'s keys** by `bufs.len()`: `device_complete` indexes `bufs[i]` in exec
  code, and `lemma_absent_map` only looks at keys below its `n`. It must also link `dev[j]` to
  `bufs[j]`'s cell: `read` and `write` require it (into `cell/pcell.rs` otherwise).
- **`usize` vs `nat`.** `dev` and `submitted` are keyed by `nat`: write `i as nat` (E0308 otherwise).
  The recorded input is `*q.value()`, not `q.value()` (a `&u64`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| import the cell types | `use vstd::cell::pcell::{PCell, PointsTo};` | |
| append a permission, in step with an exec push | `v.push(j); proof { s.f.borrow_mut().tracked_push(p); }` | R1 |
| take the head, in step with an exec `remove(0)` | `let j = v.remove(0); let tracked mut p = s.f.borrow_mut().tracked_pop_front();` | R2 |
| "the tracked `Seq` lines up with the `Vec`" | `perms@.len() == v@.len()` and `forall\|k: int\| 0 <= k < v@.len() ==> … perms@[k].id() == cells@[v@[k] as int].id() …` | R1, R2 |
| two held permissions are for different cells | `proof { a.is_exclusive(pb); }` (`a` a `let tracked mut`, `pb` a `&PointsTo`) | R3 |
| lend element `k` of a tracked `Seq` | `s.tracked_borrow(k)` (needs `0 <= k < s.len()`) | R4 |
| lend the value at `k` of a tracked `Map` | `if m.dom().contains(k) { … m.tracked_borrow(k) … }` | R5 |
| a fact about every element, from one permission | recursive `proof fn (tracked p: &mut PointsTo<_>, tracked s: &Seq<_>, n: int)` with `ensures *final(p) == *old(p), forall …`, `decreases n` | R6 |
| lend a tracked field to a proof fn | `self.f.borrow()` (shared), `self.f.borrow_mut()` (mutable) | W2 |
| a ghost map changed at one key only | `Ghost(m@.insert(i as nat, *p.value()))`, `Ghost(m@.remove(i as nat))`; other keys need `x != i` known | R7 |
| move a permission from one queue to another | R2 on the first, R1 on the second | W1 |
| read and write a cell through an owned permission `q` | `let x = c.read(Tracked(&q)); c.write(Tracked(&mut q), v);` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
