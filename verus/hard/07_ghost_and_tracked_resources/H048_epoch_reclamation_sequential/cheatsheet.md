# H048 · Epoch-based reclamation, sequential model: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`/`spec fn`/`proof fn` with `requires`/`ensures`, `&mut` parameters
with `old`/`final`, structs, `Vec` and `v@`, `Option` with `is`/`->`, `Map` (`contains_key`, `m[k]`,
`insert`, `remove`), `forall`/`exists` with `#[trigger]`, `choose`, `for` and `while` loops with
invariants. From E097: a tracked `Map` of permissions with `tracked_empty`, `tracked_insert` and
`tracked_remove`. From E098: a cell and its permission, the link `perm.id() == c.id()`, reading
through the permission. From E099: `GhostMapAuth`/`GhostPointsTo`, `pt.agree(auth)` and `Loc` ids.
From M086 and M087: `Tracked<T>` fields changed through `.borrow_mut()`, `let tracked`,
`Tracked(..)` in parameters, results and patterns, and a `wf()`-style predicate. **New here:** the
maybe-uninitialized cell flavor (`is_init()`, `value()` by value); creating a ghost map authority
(`GhostMapAuth::new`), handing out points-to tokens with `insert` and taking them back with
`delete_points_to`; a proof fn with a `tracked &self` receiver; lending one value of a tracked map
field with `.borrow().tracked_borrow(k)`; where to put `#[trigger]` in a loop invariant that sets
flags; a running minimum with an "attained" `exists`, moved to another collection with `choose`;
and writing the invariant yourself.

**The model.** Epoch-based reclamation (EBR) is how crossbeam-epoch (Rust) and RCU (the Linux
kernel) decide when a node that readers may still hold can be freed. A reader **pins** before it
looks at shared nodes and **unpins** afterwards; the pin records the global **epoch**. A writer that
unlinks a node **retires** it, recording the current epoch; it may not free it yet, since readers
pinned earlier may still hold it. **Advance** moves the epoch on. **Reclaim** frees the retired
nodes that no pinned reader can hold. The subset here is sequential (one call at a time, no
threads) over 8 nodes, and a reader is just the owner of a guard token. Tracked values (the
permissions, the guards) are never copied, but Verus lets them be dropped silently, so "nothing is
lost" is stated by `wf`, `unpin`'s and `reclaim`'s `ensures`.

| Spec | Meaning |
|---|---|
| `s.cells@[i]` | node `i`, a `PCell<u64>` from `vstd::cell::pcell_maybe_uninit` |
| `new(vals)` | `vals: &Vec<u64>` with 8 entries: node `i` starts out holding `vals@[i]` |
| `s.perms@` | tracked `Map<nat, PointsTo<u64>>`: node `i`'s permission at key `i`, while it is not freed |
| `p.is_init()`, `p.value()` | the cell holds a value; that value, a `u64` (not a reference, unlike `pcell`) |
| `s.epoch` | the global epoch, a `u64` |
| `s.gauth@`, `s.gauth@@` | the guard table's authority (a `GhostMapAuth<nat, nat>`), and its map: guard id → the epoch the guard pinned |
| `g: GhostPointsTo<nat, nat>` | a guard, held by a reader: `g.key()` its id, `g.value()` its epoch, `g.id() == s.gauth@.id()` for this domain's table |
| `s.pins@` | the exec copy of the table: `pins[k]` is `Some(e)` while guard `k` is pinned at `e`, `None` after unpin |
| `s.retired@[i]` | `Some(e)`: node `i` was retired at epoch `e`; `None`: not retired |
| `s.freed@[i]` | node `i` has been freed: its permission was handed back by `reclaim` |
| `s.can_read(i, e)` | a guard pinned at `e` may still see node `i`: not retired, or retired at `e` or later |
| `s.eligible(i)` | node `i` may be freed now: retired, not freed, retired before `epoch` and before every guard's epoch in `gauth@@` |
| `s.wf()` | the invariant: **yours to write**. `new` must ensure it; every other `ensures` is frozen |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H048` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `final(self).wf()`, `✘` on a clause of your `wf` | that clause is not kept by this function | the missing exec or tracked update, or a stronger `wf` (Part 1) |
| precondition not satisfied at `….insert(k, v)` (into `resource/impls/map.rs`) | `k` is not known to be a fresh key of the table | a `wf` clause that makes it fresh (R3, W1) |
| precondition not satisfied at `self.pins.set(k, None)` | `k < pins.len()` is not known: nothing ties the guard to the table yet | `g.agree(self.gauth.borrow())` first (W2) |
| precondition not satisfied at `tracked_borrow(k)` / `tracked_remove(k)` (into `map.rs`) | the key is not known to be in the tracked map | the fact that says so: the lemma call in `read` (R5), the `!self.freed[i]` test in `reclaim` |
| precondition not satisfied at `c.read(Tracked(p))` (into `pcell_maybe_uninit.rs`) | `p.id() == c.id()` or `p.is_init()` is not known | the same fact (R2, R6) |
| assertion failed at `assert(!self.freed@[i]);` in `lemma_read_safe` | `wf` does not rule out a freed node that a pinned guard can read | the freed-node clause of `wf`, with the guard bound (Part 1) |
| invariant not satisfied at end of loop body, plus loop invariant not satisfied … at this loop exit | a `for` loop invariant is not kept by one pass; the second message is the same failure at the loop's exit | the missing step, or an explicit `#[trigger]` (R7) |
| `cannot take mutable borrow of ghost-mode place` | `self.gauth@.insert(..)` or `self.perms@.tracked_remove(..)`: `@` is a spec copy. Mode errors come before verification: there is no `verification results` line | `self.gauth.borrow_mut().…` |
| `expression has mode spec, expected mode proof` | `self.perms@.tracked_borrow(..)`; or `self.gauth.borrow()` inside a proof fn whose receiver is a plain `&self` | `self.perms.borrow().…`; a `tracked &self` receiver (R5) |
| ``cannot call function `…delete_points_to` with mode proof`` | a proof fn called as a plain exec statement | put it in `proof { }` |
| `The Verus types 'nat' and 'int' can only be used in ghost code` | `let g = …insert(k as nat, …)` without `tracked`, or the lemma call outside `proof { }` | `let tracked g = …`; `proof { … }` |
| E0507 ``cannot move out of `self.gauth` which is behind a mutable reference`` (or `self.perms` … shared reference) | `let Tracked(a) = self.gauth;` on a borrowed struct | lend it: `.borrow()` / `.borrow_mut()` |
| E0507 `cannot move out of a shared reference` (or `of a mutable reference`) | `let Tracked(a) = &self.gauth;` (or `&mut`): rustc's "consider borrowing here" help for the error above. The `Tracked(a)` pattern still moves; its further help (`clone`, `Copy`) does not apply to a tracked value | `.borrow()` / `.borrow_mut()`, not a pattern |
| E0308 `mismatched types` at `insert(k, …)` | a `usize` where the table wants a `nat` | `k as nat` |

The ✔/✘ trees print `final(s)` as `mut_ref_future(old(s))` and `old(s)` as `mut_ref_current(old(s))`,
drop the `@` of a `Tracked` field (`(mut_ref_future(old(self))).gauth.view()` is
`final(self).gauth@@`), write `v.len()` as `spec_vec_len(v)`, `m.contains_key(k)` as
`m.dom().to_iset().contains(k)`, `x as nat` as `clip(nat, x)`, `r->0` as `r.0`, `p.is_init()` as
`p.mem_contents() is Init`, and a by-value parameter `k` as `old(k)`. A failed `==` between maps or
sequences prints as `=~=`.

---

## Part 1 · `wf`

Statement: write the invariant. `new` must establish it; `pin`, `unpin`, `retire`, `advance` and
`reclaim` must keep it; and `read`'s frozen `ensures` (node `i`'s permission is in `perms`, for
`cells[i]`, initialized) must follow from it for every guard `g` of this domain with
`can_read(i, g.value())`. It has four roles:
sizes (the three per-node `Vec`s have 8 entries), live nodes (an unfreed node's permission is in
`perms`, for its cell, initialized), freed nodes (out of every guard's reach), and the pin table
(`pins` mirrors `gauth@@`). The formulas are yours; the skeleton gives the roles.

The freed-node role is the heart of EBR: a freed node was retired **before every pinned guard's
epoch**, so no guard can read it. That alone is not enough to keep: `pin` adds a guard at the
current epoch, so `wf` must also say that a freed node was retired **before the current epoch**.
Leave that out and `pin` fails: a reader pinning now, at the epoch a freed node was retired in,
could still reach it. That is why `eligible` asks for both.

The roles use W1's shape (a `forall` over the keys of a ghost map) and the facts R2 and R6 need.
Trigger the two per-node `forall`s on `self.freed@[i]`: `reclaim` and `lemma_read_safe` mention that
term. The checkpoints in the skeleton show which function fails without each role.

## Part 2 · `new`

Statement: build a `Domain` of 8 nodes, node `i` a fresh cell holding `vals@[i]` with its
permission in `perms`, epoch 0, nothing retired or freed, and an empty guard table, and establish
`wf`. The values come from the caller, so `read` cannot know them without reading the cell.

### A fresh ledger

**R1 · `let tracked (gate, _) = GhostMapAuth::<nat, nat>::new(m);`** changes the **context**: it
creates a new ghost map whose authority `gate` has `gate@ == m`. The second part of the pair is a
`GhostSubmap` that owns all of `m`'s entries; with `m` empty it owns nothing and `_` drops it. The
new `gate.id()` is a `Loc`, and the only fact about it is that it equals the submap's id. There is no step to
toggle: without the line there is no `gate`. In the exercise this is `gauth`, wrapped as
`Tracked(gauth)`, so `s.gauth@@` is its map. Placeholders: `gate: GhostMapAuth<nat, nat>`.

| Experiment | Verifier |
|---|---|
| probe `assert(!gate@.contains_key(0));` | ✓ known |

### The maybe-uninitialized cell

**R2 · `let (locker, Tracked(key)) = PCell::new(v);` and `locker.read(Tracked(&key))`** (from
`vstd::cell::pcell_maybe_uninit`). `new` changes the **context**: `key.id() == locker.id()`,
`key.is_init()` and `key.value() == v`. `read` takes the permission lent (`Tracked<&PointsTo<u64>>`),
so an owned `key` is passed as `Tracked(&key)` (`Tracked(key)` is E0308 "mismatched types",
expected `&PointsTo<u64>`), and one that is already a reference as `Tracked(key)`. It adds the
**goals** `key.id() == locker.id()` and `key.is_init()` (a cell made with `PCell::empty()` has a
permission that is not init), then returns `key.value()`. In this flavor `value()` is the `u64`
itself: no `*`. Placeholders: `locker: PCell<u64>`, `key: PointsTo<u64>` (tracked; in the guide's
`r2_open` it is lent, `key: &PointsTo<u64>`, so the call there is `locker.read(Tracked(key))`).

| Experiment | Verifier |
|---|---|
| off R2 `key.is_init(),` | ✗ precondition `locker.read(Tracked(key))` · ✘ `key.mem_contents() is Init` |
| probe `assert(key.value() == 7);` | ✓ known |

The exercise makes 8 cells in a `for` loop, `PCell::new(vals[i])`, pushing each cell and, in a
`proof { }` block, putting its permission into a `let tracked mut` map with E097's
`tracked_insert(i as nat, p)`. The loop invariant restates `vals.len() == 8` (a loop does not see
the `requires`) and names, for every `j < i`, the key, the id, `is_init()` and the value
`vals@[j]`; mark its `perms.contains_key(j as nat)` as the trigger.

## Part 3 · `pin` and `unpin`

Statement: `pin` hands out a fresh guard id `k` and a guard token for it, pinned at the current
epoch, and records it in `gauth@@` and in `pins`. `unpin(k, g)` takes the guard back: `k` leaves
`gauth@@`. Neither touches the nodes.

### Handing out a token

**R3 · `gate.insert(k, v)`** (a proof fn with a `tracked &mut self` receiver) adds the **goal**
`!gate@.contains_key(k)`: a key is handed out once. Then it changes the **context**: the map gains
`k -> v`, the id stays, and the result `t` has `t.id() == gate.id()`, `t.key() == k` and
`t.value() == v`. Behind `&mut self` the call goes through `.borrow_mut()` (W1), as a
`let tracked t = …;` statement. Placeholders: `gate: &mut GhostMapAuth<nat, nat>`, `n hour: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|k: nat\| #[trigger] old(gate)@.contains_key(k) ==> k < n,` | ✗ precondition `gate.insert(n, hour)` |
| probe `assert(!gate@.contains_key(n));` | ✓ known |

**W1 · R3 through `.borrow_mut()`:** a `Booth` issues tickets numbered `next, next + 1, …`; its
`ok()` (every ticket number in the ledger is below `next`) makes `next` fresh, which is R3's goal.
After the insert, `next` moves on so that `ok()` holds again. Placeholders: `b: &mut Booth`
(`next: u64`, `gate: Tracked<GhostMapAuth<nat, nat>>`), `hour: u64`.

| Experiment | Verifier |
|---|---|
| off W1 `self.next = self.next + 1;` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).ok()` |

The exercise's fresh key is `pins.len()`, made fresh by `wf`'s pin-table clause; `pins.push` is
the step that keeps that clause, as the counter is here.

### Taking a token back

**R4 · `gate.delete_points_to(t);`** moves `t` in (it is gone afterwards) and changes the
**context**: `final(gate)@ == old(gate)@.remove(t.key())`. Its only **goal** is
`t.id() == gate.id()`. It does not tell you that `t.key()` was in the map; `agree` (E099) does.
Dropping `t` instead is allowed (tracked values are affine) and leaves its entry in the map: only
the `ensures` notices. Placeholders: `gate: &mut GhostMapAuth<nat, nat>`, `t: GhostPointsTo<nat,
nat>` (owned).

| Experiment | Verifier |
|---|---|
| probe `assert(gate@.contains_key(t.key()));` | ✗ unknown |
| off R4 `gate.delete_points_to(t);` | ✗ postcondition `final(gate)@ == old(gate)@.remove(t.key()),` · ✘ `(mut_ref_future(old(gate))).view() =~= (mut_ref_current(old(gate))).view().remove(old(t).key())` |

**W2 · `agree` + R4, both on the `Booth`'s `gate` field:** a car leaves. `agree` comes first, while
the ticket is still held: it puts the ticket in the ledger, so `ok()` gives `t.key() < next`. Then
`delete_points_to` takes the ticket. Both go through the field (`.borrow()`, then
`.borrow_mut()`) in proof code. Placeholders: `b: &mut Booth`, `t: GhostPointsTo<nat, nat>`
(owned).

| Experiment | Verifier |
|---|---|
| off W2 `t.agree(self.gate.borrow());` | ✗ postcondition `t.key() < old(self).next,` · ✘ `old(t).key() < (mut_ref_current(old(self))).next` |
| off W2 `self.gate.borrow_mut().delete_points_to(t);` | ✗ postcondition `final(self).gate@@ == old(self).gate@@.remove(t.key()),` |

The exercise is W2 with an exec step between the two proof calls on the **same** borrowed field
`self.gauth`: `agree` in one `proof { }` block (it gives `k < pins.len()` through `wf`), then
`self.pins.set(k, None)`, then `delete_points_to` in a second block.

## Part 4 · `retire` and `advance`

Statement: `retire(i)` (node `i` not retired yet) records the current epoch in `retired[i]`;
`advance` adds 1 to `epoch` (`epoch < u64::MAX` is given). Each is one exec assignment; the work is
in `wf`. A node that was not retired is not freed (if `wf` says freed nodes were retired), so
`retire` changes no other clause; and "retired before the current epoch" only gets easier when the
epoch grows. If either fails on `final(self).wf()`, the ✘ points at the clause of `wf` to revisit.

## Part 5 · `read`, with the milestone `lemma_read_safe`

Statement: `self` and the guard `g` are borrowed. `g` belongs to this domain's table and may see
node `i` (`can_read(i, g.value())`). Return the value in node `i`'s cell; the frozen `ensures` also
say that its permission is in `perms`, for `cells[i]`, initialized, and that the result is that
permission's `value()`. The milestone states the safety argument as a lemma; `read` calls it, then lends the
permission and reads.

### A lemma that borrows tracked fields

**R5 · a proof fn with a `tracked &self` receiver** can lend the struct's `Tracked` fields to other
proof fns: `self.gate.borrow()` is a tracked `&GhostMapAuth`. With a plain `&self` the fields are
spec values, and `self.gate.borrow()` is "expression has mode spec, expected mode proof". Exec code
calls it on its own `&self` in a `proof { }` block; afterwards the lemma's `ensures` are in the
**context**. Placeholders: `b: &Booth`, `t: &GhostPointsTo<nat, nat>`.

| Experiment | Verifier |
|---|---|
| off R5 `t.agree(self.gate.borrow());` | ✗ postcondition `self.gate@@.contains_key(t.key()),` · ✗ postcondition `self.gate@@[t.key()] == t.value(),` · ✘ `old(self).gate.view().dom().to_iset().contains(old(t).key())` |
| probe `assert(self.gate@@.contains_key(t.key()));` | ✗ unknown |
| off R5 `self.r5_in_ledger(t);` | ✗ postcondition `t.key() < self.next,` |

The milestone is R5 with one more line. After `agree`, `wf`'s freed-node clause says the node is
not freed, but only once something mentions its trigger term: `assert(!self.freed@[i]);` does,
and then the live-node clause gives the permission. Without the assert the three `ensures` fail;
without `agree` the assert fails.

### Lending one value of a tracked map field

**R6 · `let tracked key = s.keys.borrow().tracked_borrow(k);`** lends the value at key `k` of a
tracked `Map` that sits in a `Tracked` field of a borrowed struct: `.borrow()` lends the map,
`tracked_borrow(k)` one value, as a `&PointsTo<u64>`. It adds the **goal**
`s.keys@.contains_key(k)`. A `let tracked` may stand directly in an exec body. Placeholders:
`s: &Shelf` (`lockers: Vec<PCell<u64>>`, `keys: Tracked<Map<nat, PointsTo<u64>>>`), `j: usize`.

| Experiment | Verifier |
|---|---|
| off R6 `s.keys@.contains_key(j as nat),` | ✗ precondition `let tracked key = s.keys.borrow().tracked_borrow(j as nat);` |

The exercise is R5 (the milestone call), then R6 on `self.perms` with `i as nat`, then R2's read
on `self.cells[i]`. `*self.perms.borrow().tracked_borrow(..)` as a value is E0507 "cannot move
out of a shared reference": a permission is lent, never copied.

## Part 6 · `reclaim`, with the milestone `min_active_epoch`

Statement: free exactly the eligible nodes. Afterwards `freed[i]` is the old `freed[i]` or
`eligible(i)` (judged on the state at entry), and the returned tracked map `out` holds exactly the
newly freed nodes' permissions, each for its cell and initialized. Nothing else changes. The exec
code cannot read `gauth@@`; it scans `pins` instead (the milestone `min_active_epoch`), and `wf`'s
pin-table clause carries the result over to `gauth@@`.

### Triggers in a loop that sets flags

**R7 · `#[trigger]` on the flag `Vec` in "every flag so far is the old flag or the condition"**
changes which instances of the invariant the solver makes, not the **goal list**. Left to itself,
Verus picks the spec fn call `old(self).overdue(j)` as the trigger (run `verus --triggers` to see
it), and with that trigger the invariant cannot be carried from one pass to the next: "invariant
not satisfied at end of loop body", even though it is true. Marking `self.towed@[j]`, a term every
pass and the postcondition mention, fixes it. Placeholders: `l: &mut Lot` (`towed: Vec<bool>`,
`since: Vec<u64>`, `now: u64`), `overdue(j)`: not towed and parked 3 hours or more before `now`.

| Experiment | Verifier |
|---|---|
| off R7 `#[trigger]` | ✗ invariant maintained `self.towed@[j] == (old(self).towed@[j] \|\| old(self).overdue(j)),` · ✗ postcondition `forall\|j: int\| 0 <= j < 4 ==> #[trigger] final(self).towed@[j] == (old(self).towed@[j] \|\| old(self).overdue(j)),` · ✘ `(mut_ref_current(old(self))).overdue(j)` |

The guide uses a `while` loop. In a `for` loop the same mistake also prints "loop invariant not
satisfied … at this loop exit" for that invariant. The exercise has two such invariants: "done so
far" (`#[trigger] self.freed@[j]`) and the keys of `out` (`#[trigger] out.contains_key(j)`).

### A running minimum, stated about another collection

**R8 · a running extremum in an `Option`, with an "attained" `exists`.** "best is the maximum" is
two facts: an upper bound of every entry seen so far, and an entry equal to it. Each is an
invariant, and the `exists` one is a **goal** every pass; Verus finds its witness by itself (the
entry just read, or the old one). Placeholders: `hours: &Vec<u64>`, `best: Option<u64>`.

| Experiment | Verifier |
|---|---|
| off R8 `best is Some ==> exists\|q: int\| 0 <= q < j && hours[q] == best->0,` | ✗ postcondition `m is Some ==> exists\|q: int\| 0 <= q < hours.len() && hours[q] == m->0,` |

**R9 · `let q = choose|q: int| P(q);` then an `assert` about `q`.** `choose` names a witness of a
known `exists`. To get an `exists` over a **different** collection (the keys of a map instead of
the positions of a sequence), the solver needs a term of the new collection to match: the
`assert(ledger.contains_key(q as nat));` supplies it, and then the new `exists` is proved.
Placeholders: `hours: Seq<u64>`, `ledger: Map<nat, nat>` with `ledger[q] == hours[q]` at every
position.

| Experiment | Verifier |
|---|---|
| off R9 `assert(ledger.contains_key(q as nat));` | ✗ postcondition `exists\|k: nat\| #[trigger] ledger.contains_key(k) && ledger[k] == b,` |

The milestone `min_active_epoch` is R8 turned into a minimum over `pins`, whose entries are
`Option`s (skip the `None`s), then R9 after the loop to move the "attained" fact from `pins` to
`gauth@@` through `wf`. The bound moves by itself.

The exercise's loop: `m = self.min_active_epoch()`, an empty `let tracked mut out`, then
`for i in 0..8usize` with `self.wf()`, `is_min_epoch(old(self).gauth@@, m)`, R7's two triggered
invariants, and "not yet" for `j >= i`. In the body, a node that is not freed and retired at `r`
is freed when `r` is below the epoch and below `m`'s value (or `m` is `None`): set `freed[i]`, then
in one `proof { }` block move the permission from the borrowed field `self.perms`
(`tracked_remove` through `.borrow_mut()`) into the local `out` (`tracked_insert`), both under
`i as nat`. The `!self.freed[i]` test is what tells `tracked_remove` that the key is there.

## Traps

- **"Below every pinned epoch" is not enough to free.** A reader that pins *after* reclaim pins
  the current epoch. If a node retired at that same epoch had been freed, the new reader could
  still reach it. `eligible` asks for "before the current epoch" too, and `wf` must say it of every
  freed node, or `pin` fails (Part 1).
- **Dropping a tracked value is silent.** A guard that `unpin` forgets to `delete_points_to`, or a
  permission `reclaim` removes and never puts into `out`, is simply gone: the error is at the
  `ensures` or an invariant, not at the line (R4).
- **`delete_points_to` does not say the key was there.** `agree` does; call it while the guard is
  still held (W2).
- **`@` is a spec copy, not the tracked value.** `self.gauth@.insert(..)`,
  `self.perms@.tracked_remove(..)` and `self.perms@.tracked_borrow(..)` are mode errors. Lend the
  field: `self.gauth.borrow_mut()`, `self.perms.borrow()`.
- **A tracked field cannot be moved out of a borrowed struct.** `let Tracked(a) = self.gauth;` is
  E0507, and rustc's help `&self.gauth` is E0507 again ("cannot move out of a shared reference").
- **A lemma that borrows fields needs `tracked &self`** (R5); with `&self`, `self.gauth.borrow()`
  is "expression has mode spec, expected mode proof".
- **Triggers decide what the solver instantiates.** Mark the `Vec` term in a flag-setting loop's
  invariant (R7), trigger `wf`'s per-node clauses on `self.freed@[i]`, and mention that term
  (`assert(!self.freed@[i]);`) where you need the clause. Triggering the live-node clause on
  `self.perms@.contains_key(i as nat)` instead makes `reclaim`'s `tracked_remove` fail.
- **`requires` are forgotten inside loops.** `reclaim`'s loop needs `self.wf()` and the minimum
  as invariants; the fields the loop does not assign keep their values by themselves.
- **`usize` vs `nat`.** The maps are keyed by `nat`: write `i as nat`, `k as nat` (E0308
  otherwise).
- **This cell flavor's `value()` is a `u64`**, not a reference: no `*` (E098's `pcell` has one).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| import the cell and ghost map types | `use vstd::cell::pcell_maybe_uninit::{PCell, PointsTo};` `use vstd::resource::map::{GhostMapAuth, GhostPointsTo};` | |
| a new empty ghost map | `let tracked (a, _) = GhostMapAuth::<nat, nat>::new(Map::empty());` | R1 |
| a new initialized cell | `let (c, Tracked(p)) = PCell::new(v);` | R2 |
| read a cell | `c.read(Tracked(&p))` for an owned `p`, `c.read(Tracked(p))` for a lent one (needs `p.id() == c.id()`, `p.is_init()`) | R2 |
| hand out a token for a fresh key | `let tracked t = s.a.borrow_mut().insert(k as nat, v as nat);` (needs `!s.a@@.contains_key(k)`) | R3, W1 |
| take a token back | `proof { s.a.borrow_mut().delete_points_to(t); }` | R4, W2 |
| learn that a token's key is in the map | `proof { t.agree(s.a.borrow()); }` | E099, W2 |
| a lemma that lends the struct's tracked fields | `proof fn l(tracked &self, …) { t.agree(self.a.borrow()); }`, called as `proof { self.l(…); }` | R5 |
| lend one value of a tracked map field | `let tracked p = s.m.borrow().tracked_borrow(k);` (needs `s.m@.contains_key(k)`) | R6 |
| move a permission between tracked maps | `proof { let tracked p = s.m.borrow_mut().tracked_remove(k); out.tracked_insert(k, p); }` | E097 |
| a flag-setting loop invariant | `forall\|j: int\| 0 <= j < i ==> #[trigger] v@[j] == (old(v)@[j] \|\| P(j))` | R7 |
| "best is attained" | `best is Some ==> exists\|q: int\| 0 <= q < j && #[trigger] v@[q] == best` | R8 |
| move an `exists` to another collection | `let q = choose\|q: int\| …; assert(m.contains_key(q as nat));` | R9 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
