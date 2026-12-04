# H042 · Generational arena with stale-handle safety: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R1's
step in `Safe::ok` and R3's in `Desk::card_ok` sit in the struct the entry uses). Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old`/`final`,
structs, `Vec` and its view `v@` (`push`, `pop`, `set`), `spec fn`, `proof { }` blocks in exec
code, `assert forall … implies … by { }`, the spec types `Map<K, V>` and `Set<A>`. M090 (*Slot
arena with per-slot permissions*): `vstd::cell::pcell_maybe_uninit` cells and their `PointsTo`
permissions (`PCell::new`/`empty`, `put`, `take`, `read`, `p.id()`, `p.is_init()`, `p.value()`),
a tracked map of permissions in a `Tracked` field, the `tracked_remove`/`tracked_insert` round
trip and `tracked_borrow`; the closing table repeats their call shapes. M087: `.borrow_mut()` on
a `Tracked` field behind `&mut`. E071 and E097: tracked maps, and a permission dropped silently
when it is not put back.
**New here:** an exec copy of a permission's state (the `full` flags); a named per-slot predicate
as a forall's trigger, fired at `old(self)` after a change; a ghost set of everything ever issued,
with a bound that makes a bumped generation fresh; a stack of slot indices with no repeats; a
view built as `Map::new(S.filter(…), …)`.

**The model.** A slot is a cell plus a permission, as in M090. On top of that each slot has a
generation, and a handle names a slot *and* a generation. Removing a value leaves the slot empty
and puts it on the free stack; inserting into it later must hand out a generation never issued
for that slot (the contract asks only for that; bumping by one is enough), so the old handle's
generation no longer matches. Nothing in the exec code compares old and new handles: the
generation test does all the work, and your `wf()` is the proof that it is enough.

| Spec | Meaning |
|---|---|
| `key(h)` | `(h.idx as nat, h.gen as nat)`: a handle as a spec pair |
| `self.cells@[i].id()`, `self.perms@[i].id()` | the cell's identity, and the identity of the cell the permission is for (`CellId`) |
| `self.perms@[i].is_init()`, `.value()` | slot `i` holds a value, and which one (the `u64` itself, no `*`) |
| `self.gens@[i]`, `self.full@[i]`, `self.free@` | slot `i`'s generation, the exec flag "slot `i` holds a value", the free stack (top = `last()`) |
| `self.issued@` | the ghost set of every key handed out so far |
| `self.live(k)` | slot `k.0` holds a value and its generation is `k.1` |
| `self@` (the frozen `view`) | `Map::new(issued@.filter(live), …)`: the issued live keys, each mapped to its slot's value |
| `r matches Some(h) ==> P` | when `r` is `Some(h)`, `P` holds of that `h` |
| `CAP` | 64, the most slots there can be |

`id()`, `is_init()` and `value()` are closed in vstd: everything known about them comes from the
`ensures` of `PCell::new`, `put`, `take` and `read`, and each of those needs the permission's id to
equal the cell's. `wf()` is yours to write. It is safe to leave to you because `new` (given) must
satisfy it and every `ensures` you are judged by is about `self@`, `issued`, `free` and the
number of cells. `stale_handle_demo` (given) shows that those `ensures` alone rule out the
stale-handle bug: once removed, a handle stays dead even after its slot is reused.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H042` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| assertion failed on an `assert forall … implies #[trigger] self.slot_ok(q) by { … }` | the old per-slot fact was not fired for `q`, or a field that `slot_ok` reads changed without the matching change (a permission not put back, `full` not updated) | `assert(old(self).slot_ok(q));` in the `by` block (R2); then check the change |
| postcondition not satisfied on `final(self).wf()`, tree `….slot_ok(i) ✘` | no `assert forall` over `slot_ok` after the change: the known forall is about `old(self)` | the `assert forall` (R2) |
| precondition not satisfied at a `tracked_remove(i)`/`tracked_borrow(i)` and at the cell call after it | `i` is not known to be a key of `perms`: `wf()`'s per-slot forall was not fired at `i` | `assert(old(self).slot_ok(i as nat));` or `lemma_live(h)` first (R2) |
| precondition not satisfied at a `put`, tree `…mem_contents() == Uninit ✘` | the cell is not known to be empty | `slot_ok` must tie `full` to the permission (R1), and free slots must be not full (R4) |
| precondition not satisfied at `self.full[…]` / `self.gens[…]` | the index is not known to be below `full.len()` / `gens.len()` | `wf()` gives the three lengths |
| possible arithmetic underflow/overflow at `self.gens[i] + 1` | the generation of a free slot may be `u32::MAX` | `wf()`: every free slot's generation is below `u32::MAX` (R4) |
| postcondition not satisfied on `!old(self).issued@.contains(key(h))` | the new key is not known to be fresh | `wf()`'s bound on issued keys (R3), and bump the generation |
| postcondition not satisfied on `lemma_live`'s first ensures | the exec test and the view disagree: a full slot whose key is not issued, or `full` not tied to the permission | `wf()`: full slots' keys are issued (R5), and `slot_ok` (R1) |
| postcondition not satisfied on `r is None <==> …` | `insert` returns `None` in its last case, but with `free` empty and `cells.len() >= CAP` the verifier cannot conclude `cells.len() == CAP` | `wf()`: `cells.len() <= CAP` |
| `cannot take mutable borrow of ghost-mode place` | `self.perms@.tracked_remove(..)`: `@` is a spec copy of the map. Mode errors come before verification: there is no `verification results` line | `self.perms.borrow_mut().tracked_remove(..)` (M090) |
| E0507 `cannot move out of self.perms which is behind a mutable reference` | `let Tracked(m) = self.perms;` would leave the arena without its map | change it in place with `.borrow_mut()` |
| E0507 `cannot move out of a shared reference` (or `of a mutable reference`) | `let Tracked(m) = &self.perms;` (or `&mut self.perms`), which is rustc's "consider borrowing here" help line for the error above. A `Tracked(..)` pattern still moves the value out | `.borrow_mut()` |
| ``cannot call function `…::lemma_live` with mode proof`` | a proof fn called as a plain exec statement | wrap the call in `proof { }` |
| The Verus types 'nat' and 'int' can only be used in ghost code | an exec condition such as `self.perms@[h.idx as nat].is_init()`: spec state is not exec data | test `self.full[h.idx]` (R1) |
| E0596 `cannot borrow self.perms as mutable, as it is behind a & reference` | `.borrow_mut()` in `get`, whose `self` is shared | `self.perms.borrow().tracked_borrow(..)` (M090) |

The ✔/✘ trees print these names:

| The tree shows | It means |
|---|---|
| `mut_ref_current(old(self))`, `mut_ref_future(old(self))` | `old(self)` and `final(self)` |
| `m.dom().to_iset().contains(k)`, `s.to_iset().contains(k)` | `m.contains_key(k)`, `s.contains(k)` |
| `old(i)`, `old(h)` for a by-value parameter | `i`, `h` as passed in |
| `….mem_contents() is Init`, `== Uninit`, `is Uninit` | `is_init()`, `is_uninit()` (the tree unfolds them) |
| `spec_vec_len(v)`, `v.view().index(j)` | `v.len()`, `v@[j]` |
| `A =~= B ✘` | a failed `==` between maps, sets or options, compared part by part |

---

## Part 1 · `wf`

Statement: write the body of `wf()` (and of the milestone `slot_ok`, if you use it). Every function
below has `wf()` in its `requires` and `ensures`: it must say enough for `insert`, `get` and
`remove` to use the cells and to prove their view clauses, and `new` (given: no cells) and every
function must keep it true. There are five parts; each entry below is one of them.

### What exec code may test

**R1 · an exec copy of a permission's state** changes the **context**. `p.is_init()` is spec:
exec code cannot branch on it. A `bool` that the well-formedness predicate keeps equal to it can be
tested in exec code, and in each branch the verifier then knows the permission's state. Every
change to the cell must update the `bool` in the same function, or the predicate fails at the
return. Placeholders: the room safe `Safe { box_, perm, locked }`, whose `ok()` ties `locked` to
`perm@.is_init()`; `r1_empty` empties it if it is locked.

| Experiment | Verifier |
|---|---|
| off R1 `&&& self.locked == self.perm@.is_init()` | ✗ postcondition `final(self).perm@.is_uninit(),` · ✗ postcondition `r == if old(self).perm@.is_init() { Some(old(self).perm@.value()) } else { None },` · ✗ precondition `let x = self.box_.take(Tracked(self.perm.borrow_mut()));` · ✘ `(mut_ref_future(old(self))).perm.mem_contents() is Uninit` |
| probe `assert(self.perm@.is_init());` | ✓ known |
| off R1 `self.locked = false;` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).locked == (mut_ref_future(old(self))).perm.mem_contents() is Init` |
| probe `assert(self.perm@.is_uninit());` | ✓ known |

Without the clause in `ok()` the flag says nothing about the cell: `take` may find it empty, and
the `else` branch may leave a value in it. The probes sit in the two branches.

In the exercise the flag is `full[i]`, one per slot, and the clause is the third part of
`slot_ok(i)`: `get` and `remove` test `full[h.idx]`, and `reuse_slot`/`remove` set it.

### One forall per slot, and how to use it

**R2 · a named per-item predicate as the trigger of a forall** changes the **context**. The
fact `forall|i: nat| i < n ==> #[trigger] self.room_ok(i)` says nothing about room `i` until a
line mentions `self.room_ok(i)`: `assert(self.room_ok(i as nat));` "fires" it, and `room_ok`'s
body at `i` is known afterwards. After a change to `self`, the predicate is a goal about the new
`self`, while the known forall is about `old(self)`. Prove it with
`assert forall|q: nat| q < n implies #[trigger] self.room_ok(q) by { assert(old(self).room_ok(q)); }`:
inside the block, the old fact at `q` plus what the change did give the new fact at `q`.
Placeholders: `Floor { codes, booked }`, where `room_ok(i)` says a booked room has a code above 0.

| Experiment | Verifier |
|---|---|
| probe `assert(self.codes@[i as int] > 0);` | ✗ unknown |
| off R2 `assert(self.room_ok(i as nat));` | ✗ postcondition `c > 0,` |
| probe `assert(self.room_ok(i as nat));` | ✓ known |
| off R2 `assert(old(self).room_ok(q));` | ✗ assertion `assert forall\|q: nat\| q < self.codes.len() implies #[trigger] self.room_ok(q) by {` |

The first probe is the fact `room_ok(i)` would give, asked before the step that fires it. The
second probe, in `r2_book`, is about the room just changed: its new values prove it without the
old fact. The rooms that did not change need the old fact.

In the exercise the predicate is the milestone `slot_ok(i)`: the permission at key `i` is in
`perms`, its id is `cells@[i]`'s, and `full@[i]` equals its `is_init()` (R1). `wf()` holds it for
every `i < cells.len()`.

### Fresh keys

**R3 · a ghost set of everything ever issued, with a bound,** changes the **goal list**. A
`Ghost<Set<…>>` field is spec-only state: `self.cards = Ghost(self.cards@.insert(k));` adds `k`,
and the `ensures` about the set become goals about that expression. A freshness `ensures`,
`!old(..).contains(new key)`, needs a fact about every member: here each card's code is at most
its room's current code, so the code one above is on no card, while the current code itself may
be. Placeholders: `Desk { codes, cards }`, `card_ok(c)` for one card, `r3_recode` gives room `i`
a new code and a card for it.

| Experiment | Verifier |
|---|---|
| off R3 `&&& c.1 <= self.codes@[c.0 as int]` | ✗ postcondition `!old(self).cards@.contains((i as nat, c as nat)),` · ✘ `!((mut_ref_current(old(self))).cards.to_iset().contains((old(i), c)))` |
| probe `assert(!self.cards@.contains((i as nat, self.codes@[i as int] as nat)));` | ✗ unknown |
| off R3 `self.cards = Ghost(self.cards@.insert((i as nat, c as nat)));` | ✗ postcondition `final(self).cards@ == old(self).cards@.insert((i as nat, c as nat)),` · ✘ `(mut_ref_future(old(self))).cards == (mut_ref_current(old(self))).cards.insert((old(i), c))` |

In the exercise the cards are `issued` and the codes are `gens`. The bound also needs "the slot
index is below `cells.len()`", which makes `push_slot`'s key `(old length, 0)` fresh.

### The free stack

**R4 · a stack with no repeats** changes the **context**. The clause
`forall|j: int, l: int| 0 <= j < l < len ==> #[trigger] s[j] != #[trigger] s[l]` (two triggers,
one per bound variable) says no entry is there twice. After `let x = s.pop().unwrap();` the rest
are all different from `x`, so a change made to `x`'s room leaves every other stacked room as it
was. Pushing `x` keeps the stack free of repeats only if `x` is known not to be on it: here
because `x` is booked and every stacked room is vacant. Placeholders: `vacant`, a stack of vacant
room numbers, and `booked` as in R2.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|j: int, l: int\| 0 <= j < l < old(vacant).len() ==> #[trigger] old(vacant)@[j] != #[trigger] old(vacant)@[l],` | ✗ postcondition `forall\|j: int\| 0 <= j < final(vacant).len() ==> !final(booked)@[#[trigger] final(vacant)@[j] as int],` |
| probe `assert(!vacant@.contains(r));` | ✓ known |
| off R4 `booked@[i as int],` | ✗ postcondition `forall\|j: int, l: int\| 0 <= j < l < final(vacant).len() ==> #[trigger] final(vacant)@[j] != #[trigger] final(vacant)@[l],` |

Without the clause, the room just booked may still be on the stack further down, now booked.

In the exercise the stack is `free`. Each entry is a slot index below `cells.len()`, its slot is
not full, and its generation is below `u32::MAX` (so `reuse_slot` can bump it); plus this clause.

### What the view shows

**R5 · a view built as `Map::new(S.filter(|k| P(k)), |k| f(k))`** changes the **goal**: its keys
are the members of `S` with `P`, and its value at `k` is `f(k)`. The verifier unfolds both whenever
a line mentions `view.contains_key(k)` or `view[k]`, with no step, and an `ensures` `==` between
two such maps is compared key by key. So an exec lookup that tests `P` matches the view only if
every `k` that passes the test is also in `S`: a fact the `requires` (or the well-formedness
predicate) must give. Placeholders: the lobby `Board { vals, shown, names }`, where `board()`
shows the message of each named room whose message is up.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|i: int\| 0 <= i < self.vals.len() && #[trigger] self.shown@[i] ==> self.names@.contains(i as nat),` | ✗ postcondition `r == if self.board().contains_key(k as nat) { Some(self.board()[k as nat]) } else { None },` · ✘ `if old(self).board().dom().to_iset().contains(old(k)) { Some(old(self).board().index(old(k))) } else { None } is Some` |
| probe `assert(self.board().contains_key(k as nat) <==> self.names@.contains(k as nat) && k < self.vals.len() && self.shown@[k as int]);` | ✓ known |

In the exercise `S` is `issued` and `P` is `live`: a full slot's current key `(i, gens@[i])` must
be in `issued`, or `get` would find a value the view does not have.

## Part 2 · `insert`

Statement: if `free` is non-empty, reuse the slot on its top; else, if there are fewer than `CAP`
cells, add a slot at the end; else return `None` (exactly when `free` is empty and there are `CAP`
cells). On `Some(h)`, `key(h)` was never issued, it is now, and the view gains `key(h) ↦ v`.

### Worked combination

**W1 · R3 + R2:** check a guest into room `i` of `Hotel { codes, booked, cards }`. The lock gets a
new code one above the old one, the guest's card `(i, new code)` goes into `cards`, and `ok()`
holds again: a booked room's current code is on a card (the per-room predicate, R2), and every
card's code is at most its room's (R3), which is what makes the new card fresh.

| Experiment | Verifier |
|---|---|
| off W1 `self.codes.set(i, c);` | ✗ assertion `assert forall\|q: nat\| q < self.codes.len() implies #[trigger] self.room_ok(q) by {` · ✗ postcondition `final(self).ok(),` |
| off W1 `self.cards = Ghost(self.cards@.insert((i as nat, c as nat)));` | ✗ assertion `assert forall\|q: nat\| q < self.codes.len() implies #[trigger] self.room_ok(q) by {` |
| off W1 `assert(old(self).room_ok(q));` | ✗ assertion `assert forall\|q: nat\| q < self.codes.len() implies #[trigger] self.room_ok(q) by {` |

Without the new code, room `i`'s card `(i, c)` is not its current code's card, and the old card
may name a code above the room's.

The exercise is `insert` choosing between two milestones. `reuse_slot` is W1 plus the free stack
and the cell, all on `self`, one field after another: pop `i` off `free` and fire
`old(self).slot_ok(i)` (R4, R2); bump `gens[i]` and set `full[i]` (R3, R1); move the permission out
of `perms`, `put` `v` into `cells[i]` and move it back (M090); add the key to `issued` (R3); then
W1's `assert forall` over `slot_ok`. `push_slot` is the same without the stack: `PCell::new(v)`,
three pushes, the permission inserted at the old length, generation `0`, and an `if q < i` in the
`assert forall` (only the old slots have an old fact).

## Part 3 · `get`

Statement: return `Some(self@[key(h)])` if `key(h)` is a key of the view, else `None`. Here `self`
is a shared `&Arena`.

The exercise uses no new entry. The milestone `lemma_live(h)` says the view has `key(h)` exactly
when the exec test `h.idx < self.cells.len() && self.full[h.idx] && self.gens[h.idx] == h.gen`
passes, and then gives the permission at `h.idx` with its id link and value. Its proof is one
fire of `slot_ok` at `h.idx` (R2); R5 and R1 make it true. `get` calls it in `proof { }`, runs the
test (R1: exec code tests `full`, never `is_init()`), and reads the cell through
`self.perms.borrow().tracked_borrow(h.idx as nat)` (M090).

## Part 4 · `remove`

Statement: if `key(h)` is a key of the view, return its value and remove it from the view;
`issued` and the number of cells stay the same. The slot goes on top of `free` only if
`h.gen < u32::MAX`; at `u32::MAX` it is retired for good, so a generation never wraps around.

The exercise is `get`'s start (`lemma_live`, the exec test), then M090's round trip with `take`,
`full[h.idx]` set to `false` (R1), the conditional push onto `free` (R4: `h.idx` is not on it,
since its slot was full and every free slot is empty), and the `assert forall` over `slot_ok` (R2).

## Traps

- **Exec code cannot look at a permission.** `self.perms@[h.idx as nat].is_init()` in an `if` is
  rejected before verification ("'nat' and 'int' can only be used in ghost code"). Keep the exec
  flag `full` and tie it to the permission in `wf()` (R1).
- **A forall about `old(self)` says nothing about the new `self`.** After any change, prove the
  per-slot forall again with an `assert forall` that fires `old(self).slot_ok(q)` (R2). The tree
  of a failed `final(self).wf()` then shows `….slot_ok(i) ✘`.
- **A slot is not known to be in `perms` until `slot_ok` is fired there.** `tracked_remove(i)`
  fails with "precondition not satisfied" (the analog of a missing `if contains_key`); fire
  `old(self).slot_ok(i as nat)` first, or call `lemma_live(h)`.
- **Freshness needs a bound on every issued key, not just the current one** (R3). "The current
  generation is issued" does not make the next one fresh; "every issued generation is at most the
  current one" does.
- **Bump before you reuse, and stop at `u32::MAX`.** Reusing a slot at its old generation gives a
  key that may be issued already ("postcondition not satisfied" on the freshness clause). Free
  slots must have a generation below `u32::MAX`, or the bump may overflow; that is why `remove`
  retires a slot instead of pushing it at `u32::MAX`.
- **A permission that is not put back is dropped silently.** Without the `tracked_insert` the
  code still compiles; only the `assert forall` over `slot_ok` fails.
- **`@` is a spec copy, and the map cannot be moved out.** `self.perms@.tracked_remove(..)` is
  "cannot take mutable borrow of ghost-mode place"; `let Tracked(m) = self.perms;` is E0507, and
  rustc's suggested `&self.perms` is E0507 again. Use `self.perms.borrow_mut()`.
- **Proof fns go in `proof { }`.** `self.lemma_live(h);` as an exec statement is "cannot call
  function … with mode proof".
- **`r matches Some(h)` binds `h` only in what follows its own `==>`.** In
  `r matches Some(h) && A ==> B(h)`, `h` is unknown in `B` (E0425 "cannot find value `h`"). Write
  `r matches Some(h) ==> (A ==> B(h))` in your milestones' contracts.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| import the cell types | `use vstd::cell::pcell_maybe_uninit::{PCell, PointsTo};` | |
| a new full cell and its permission | `let (c, Tracked(p)) = PCell::new(v);` (`c: PCell<u64>`, `p: PointsTo<u64>` with `p.id() == c.id()`, `p.value() == v`) | M090 |
| fill / empty / read a cell | `c.put(Tracked(&mut p), v);` · `let x = c.take(Tracked(&mut p));` · `let x = c.read(Tracked(p));` (`p` a shared `&PointsTo`) | M090 |
| move a permission out of `perms` behind `&mut self`, and back | `let tracked mut p = self.perms.borrow_mut().tracked_remove(i as nat);` … `proof { self.perms.borrow_mut().tracked_insert(i as nat, p); }` | M090 |
| look at a permission behind `&self` | `let tracked p = self.perms.borrow().tracked_borrow(i as nat);` | M090 |
| exec code that depends on a cell being full | an exec `bool` (or `Vec<bool>`) tied to `perm@.is_init()` in the predicate; test the `bool` | R1 |
| a per-slot invariant you can fire | `spec fn slot_ok(&self, i: nat) -> bool { … }` and `forall\|i: nat\| i < n ==> #[trigger] self.slot_ok(i)` | R2 |
| use it at one slot | `assert(self.slot_ok(i as nat));` (`old(self)` after a change) | R2 |
| prove it again after a change | `assert forall\|q: nat\| q < n implies #[trigger] self.slot_ok(q) by { assert(old(self).slot_ok(q)); }` | R2 |
| add to a ghost set field | `self.issued = Ghost(self.issued@.insert(k));` | R3 |
| a fresh key | keep "every issued generation <= the slot's current one", then bump | R3 |
| a stack with no repeats | `forall\|j: int, l: int\| 0 <= j < l < s.len() ==> #[trigger] s@[j] != #[trigger] s@[l]` | R4 |
| take the top of a non-empty stack | `let i = self.free.pop().unwrap();` | R4 |
| a filtered view matches an exec test | every key the test accepts is in the filtered set (`full ==> issued`) | R5 |
| change several fields of `&mut self`, then the predicate | the writes, then the `assert forall` over the per-slot predicate | W1 |
| call a proof fn from exec code | `proof { self.lemma_live(h); }` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
