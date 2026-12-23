# H039 · Arena doubly linked list with O(1) unlink: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `Vec` and its view `v@`, `spec fn`,
`proof fn`, structs with `spec fn` methods; `old(x)`/`final(x)` on a `&mut` parameter (including
`&mut self`); `Ghost<T>` fields and parameters and `let ghost`; `assert forall … implies … by { }`;
`==` between sequences compared element by element; the arena list of M080 (a `Vec` of nodes
linked by `usize` index, a `NIL` sentinel, a ghost order, a `Seq::new` view). **New here:** a
list invariant whose `forall` is triggered by a named predicate (`link_ok`), and how to fire it at
the position you need; the sentinel test that needs that fact; a write to one field of one `Vec`
entry (`v[i].f = x`); positions after `Seq::remove`; distinctness, which keeps two writes apart;
re-proving the invariant at every position after a change, on a snapshot of the old state.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H039` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied, at `self.nodes[h]` or a write `self.nodes[pr].next = …`, pointing into `std_specs/vec.rs` | the index is not known to be below `nodes.len()`. `well_formed` says it is, but only at positions where `link_ok` is mentioned | `assert(link_ok(a, o, p));` at that index's position, before the read or write (R1) |
| postcondition not satisfied on `final(self).well_formed()`, tree `forall \|p\| … link_ok(…) ✘` | some position is not shown to be linked after the change | an assert forall over all positions (W2), or the milestone lemma that does it |
| postcondition not satisfied on `final(self).well_formed()`, tree `….tail == if … ✘` (or `head`) | the end fields do not match the new order, often because the `NIL` test did not tell "empty" from "non-empty" | fire `link_ok` at position 0 (or the last) before the test (R2) |
| assertion failed, on an `assert forall … implies link_ok(…) by {` | inside the block, the old fact was not fired at the right old position | `assert(link_ok(a, o, k));` with `k` the old position of `q` (R4) |
| postcondition not satisfied on a `view() == …` clause | an entry of the view is not known; usually a node's value is not known to be untouched | an assert forall over positions that fires `link_ok` there (the push-front view) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus H039` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus H039`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `final(self)` as `mut_ref_future(old(self))` and `old(self)` as
`mut_ref_current(old(self))`, `NIL` as `NIL()`, `usize::MAX` as `UnsignedMax(usize::BITS)`,
`self.nodes.len()` as `spec_vec_len(….nodes)`, `v[k]` as `v.view().index(k)` and a struct-update
expression as a `let tmp%% = …` that lists every field.

---

## Part 1 · `push_front`

Statement: the list lives in an arena `nodes: Vec<Node>`; a node's `prev`/`next` are arena indices
of its neighbours, or `NIL == usize::MAX` at the ends. `head`/`tail` are the first and last node's
indices (`NIL` when empty). The ghost field `order` lists the arena indices in list order.
`distinct(o)`: no index twice. `link_ok(nodes, o, p)`: `o[p]` is an arena index, its `next` is
`o[p + 1]` (`NIL` at the end) and its `prev` is `o[p - 1]` (`NIL` at position 0). `well_formed`
(given): fewer than `usize::MAX` nodes, `distinct(order)`, `link_ok` at every position, `head` and
`tail` right. `view()` is the values in list order. `push_front(x)` allocates a node with
`nodes.push`, puts it first, and returns its handle (its arena index):
`final order == seq![h] + old order` and `final view == seq![x] + old view`. The milestone
`lemma_link_front` proves the new links and distinctness.

### Firing the list invariant

**R1 · `assert(coupled(t.cars@, t.line@, p));`** changes the **context**. The invariant's `forall`
has the trigger `coupled(…, p)` (in the exercise, `link_ok(…, p)`): the verifier uses it only at
positions where some line mentions that term. A read `t.cars[c]` with `c == line@[p]` does not
mention it; in M080 the trigger was the read itself, here it is a named predicate. After the
assert, the three facts at `p` are known: `c` is below `cars.len()`, so the read is in bounds and
`c != NO_CAR` (`cars.len() < usize::MAX`), and both links. Placeholders: `t: &Train` with `t.ok()`,
the position `p` (a `Ghost<int>` parameter) and `c == t.line@[p]`.

| Experiment | Verifier |
|---|---|
| probe `assert(c < t.cars.len());` | ✗ unknown |
| off R1 `assert(coupled(t.cars@, t.line@, p));` | ✗ precondition `t.cars[c].aft` · ✗ postcondition `d == if p + 1 < t.line@.len()` |
| probe `assert(c != NO_CAR);` | ✓ known |

The probe above the step fails and the one below it holds: the fact appears exactly at the assert.

### The sentinel test

**R2 · `proof { if t.line@.len() > 0 { assert(coupled(t.cars@, t.line@, 0)); } }`** changes the
**context** for the test `t.lead == NO_CAR`. That test means "the train is empty" only if a real
lead can never be `NO_CAR`, and that is R1's fact at position 0 (the lead is below
`cars.len() < usize::MAX`). The condition `t.line@.len() > 0` is a spec value, so the `if` goes
inside `proof { }`. Placeholders: `t: &Train` with `t.ok()`.

| Experiment | Verifier |
|---|---|
| off R2 `proof { if t.line@.len() > 0 { assert(coupled(t.cars@, t.line@, 0)); } }` | ✗ postcondition `b == (t.line@.len() == 0),` · ✘ `old(t).line.len() == 0` |

In the exercise the same test comes twice: `head == NIL` in `push_front` (position 0), and
`tail == NIL` in `pop_back` (the last position, inside the milestone `lemma_tail`).

### Writing one field of one Vec entry

**R3 · `cars[c].aft = d;`** changes the **context**: afterwards `cars@` is the old `cars@` with
entry `c` replaced by the old car with only that field changed,
`old(cars)@.update(c, Car { aft: d, ..old(cars)@[c] })`. Every other entry and the car's other
fields are unchanged, and the length is the same. The write adds the goal `c < cars.len()`
(R1 supplies it). Placeholders: `cars: &mut Vec<Car>`, `c < cars.len()`, the new link `d`.

| Experiment | Verifier |
|---|---|
| off R3 `cars[c].aft = d;` | ✗ postcondition `final(cars)@ == old(cars)@.update(` |
| probe `assert(cars@[c as int].load == old(cars)@[c as int].load);` | ✓ known |

This is why the milestones' `requires` ("which fields changed, and to what") hold after the writes
with no proof: the verifier reads them off these updates.

### Worked combination

**W1 · R1 inside an assert forall:** the arena index `cars.len()`, where the next push will land,
is not on the train. Every `line@[q]` is below `cars.len()`, but only `coupled` at `q` says so, so
the assert forall over `q` fires it at each `q`. In the exercise this is the "the new index is not
in the old order" half of `distinct(seq![i] + o)` in `lemma_link_front`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(coupled(t.cars@, t.line@, q));` | ✗ assertion `implies t.line@[q] != t.cars.len() by {` |

## Part 2 · `remove`

Statement: `remove(h, Ghost(p))` takes the handle `h` of the node at list position `p` (`p` is a
ghost argument: exec code cannot read `order`) and unlinks it by rewriting at most two links, with
no walk. Afterwards `order == old order.remove(p)` and `view == old view.remove(p)`. The removed
node stays in the arena, detached. The milestone `lemma_unlink` proves that every new position is
linked.

### Positions after `remove`

**R4 · `assert(in_yard(cars, line, k));` with `k` the old position of `q`** changes the **context**
inside an assert forall over `line.remove(p)`. Position `q` of `s.remove(p)` is position `q` of `s`
before `p`, and `q + 1` from `p` on; the verifier knows that shift by itself (the probe). But a
`forall` whose trigger is a named predicate still fires only where that term is mentioned, and the
fact you have is about the OLD sequence. So name the old position,
`let k = if q < p { q } else { q + 1 };`, and mention the predicate there. Placeholders:
`cars: Seq<Car>`, `line: Seq<usize>`, `in_yard(cars, line, k)` (car `line[k]` is in the yard),
`0 <= p < line.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(line.remove(p)[q] == line[k]);` | ✓ known |
| off R4 `assert(in_yard(cars, line, k));` | ✗ assertion `implies #[trigger] in_yard(cars, line.remove(p), q) by {` |

In `lemma_unlink`, R4 is the whole loop body of the proof: fire `link_ok(a, o, ·)` at the old
position of `q`. The removed position's own fact (`link_ok(a, o, p)`) is also needed, once, before
the forall: the neighbours inherit its links.

### Distinctness keeps writes apart

**R5 · `t.no_repeats()`** in the context changes it: a write to car `line@[0]` leaves car
`line@[q]` (`q > 0`) untouched only because the two indices differ, and that is what distinctness
says. Its `forall` is triggered by any two entries `line@[i]`, `line@[j]` the proof mentions, so the
verifier uses it by itself; what matters is that it is in the context at all (in the exercise it is
part of `well_formed`, as `distinct(order)`). Placeholders: `t: &Train`, `0 < q < t.line@.len()`,
both cars in the yard, a new load `w`.

| Experiment | Verifier |
|---|---|
| off R5 `t.no_repeats(),` | ✗ postcondition `== t.cars@[t.line@[q] as int],` · ✘ `.index(old(t).line.index(old(q))).load` |
| probe `assert(t.line@[q] != t.line@[0]);` | ✓ known |

In `remove`, the two writes go to nodes `o[p - 1]` and `o[p + 1]`; distinctness says those differ
from each other and from every other listed node. That is why `lemma_unlink`'s `requires` hold after
the writes with no proof, and why no "these indices differ" assert is needed anywhere.

### Worked combination

**W2 · R1 + R3 + R5:** change the load of the car at position `p` in place, and give `ok()` back.
Snapshot the cars first (`let ghost cs = t.cars@;`). The write needs `c < cars.len()`: R1 at `p`
on the snapshot. Afterwards `ok()` must be re-proved at every position: an assert forall over `q`
whose body fires the snapshot's fact at `q` (R1); the write changed only one field that no link
depends on (R3). The loads clause needs no step: distinctness keeps the other cars apart (R5).

| Experiment | Verifier |
|---|---|
| off W2 `assert(coupled(cs, t.line@, p));` | ✗ precondition `t.cars[c].load = w;` |
| off W2 `assert(coupled(cs, t.line@, q));` | ✗ assertion `implies #[trigger] coupled(t.cars@, t.line@, q) by {` |

`remove` and `lemma_unlink` follow the same pattern with two link writes instead of a load write,
and with R4's shifted position in the assert forall. `push_front` and `lemma_link_front` follow it
with the shift the other way (new position `q` is old position `q - 1`).

## Part 3 · `pop_back`

Statement: remove the tail node and return its value: `None` exactly when the list is empty (the
view and the order unchanged), otherwise `Some(old view.last())` with `view == old view.drop_last()`
and `order == old order.drop_last()`, so the handles left on the list are the old ones, in order.

No new entry. The milestone `lemma_tail` is R1 + R2 at the last position: `tail == NIL` exactly
when the order is empty, and otherwise `tail` is an arena index holding the view's last value.
Then `pop_back` is a call to `remove` with the ghost position `self.order@.len() - 1`, built inside
`Ghost(..)` in the call. `remove`'s view and order at the last position are `drop_last`: the `==`
in the `ensures` is compared element by element, so no step is needed.

## Traps

- **A read is not a mention.** `well_formed`'s `forall` is triggered by `link_ok(…, p)`, not by
  `nodes[o[p]]`. Until a line mentions `link_ok(a, o, p)`, nothing about position `p` is known, not
  even that `o[p]` is an arena index (R1).
- **`head == NIL` does not mean "empty" by itself.** It does once `link_ok` at position 0 says the
  first index is below `nodes.len() < usize::MAX == NIL` (R2). The same holds for `tail` and for a
  neighbour `pr == NIL` in `remove`.
- **Fire the old facts before the writes, on a snapshot.** After `self.nodes[pr].next = nx` the
  invariant about the current `self.nodes` no longer holds; `let ghost a = self.nodes@;` taken
  before the writes keeps the facts you fire on `a` true (W2).
- **Old position, not new.** In the assert forall over `o.remove(p)`, fire `link_ok(a, o, ·)` at
  `q` before `p` and at `q + 1` from `p` on (R4). In `push_front` the shift is `q - 1`.
- **The removed node's own links.** Its neighbours take over its `next` and `prev`, which only
  `link_ok(a, o, p)` states: fire it once, outside the forall.
- **`Ghost(p)` arguments are spec values.** `self.remove(t, Ghost(self.order@.len() - 1))` passes a
  spec expression; exec code still cannot read `self.order@`.
- **A removed node is not freed.** It stays in the arena with stale links; `well_formed` says nothing
  about nodes off the list, so nothing needs to be cleaned.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the invariant's facts at position `p` | `assert(link_ok(a, o, p));` (in exec code: inside `proof { }` when guarded by a spec `if`) | R1 |
| `head == NIL` means empty | `proof { if o.len() > 0 { assert(link_ok(a, o, 0)); } }` before the test | R2 |
| change one field of one node | `self.nodes[k].next = v;` (needs `k < nodes.len()`, R1) | R3 |
| what a field write did | `v@ == old v@.update(k, Node { next: v, ..old v@[k] })` | R3 |
| a fact at new position `q` of `o.remove(p)` | `let oq = if q < p { q } else { q + 1 };` then fire at `oq` | R4 |
| two listed nodes are different | nothing: `distinct(order)` in the context does it | R5 |
| the old state, for proofs after the writes | `let ghost o = self.order@; let ghost a = self.nodes@;` | W2 |
| re-prove the invariant everywhere | `assert forall\|q: int\| 0 <= q < n implies #[trigger] link_ok(b, o2, q) by { … }` | W2 |
| the new arena index is not on the list | an assert forall firing `link_ok` at each position | W1 |
| a ghost argument | `self.remove(t, Ghost(self.order@.len() - 1));` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
