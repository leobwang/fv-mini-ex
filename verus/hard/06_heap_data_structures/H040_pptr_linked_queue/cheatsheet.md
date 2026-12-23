# H040 · Linked queue with head and tail PPtrs: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`/`spec fn`/`proof fn` with `requires`/`ensures`, `&mut` with
`old`/`final`, `Seq` (`push`, `drop_first`, `last`), `Map` (`dom().contains`, `m[k]`), `forall`
with `#[trigger]`, `assert forall … implies … by { … }`. E094: `PPtr<T>`, `PointsTo<T>` with
`pptr()`/`is_init()`/`value()`, `PPtr::new`, `borrow`, `into_inner`, passing a permission as
`Tracked(..)`. M082: a `Tracked<Map<nat, PointsTo<T>>>` field with `tracked_insert` and
`tracked_remove` through `borrow_mut()`, assigning a `Ghost` field in `proof { }`, naming one
instance of a `forall` (`assert(self.wf_node(k));`), and re-proving a `forall` about `self` after a
write to `self`. **New here:** rewriting a cell in place with `take` and `put` through a `&mut`
permission, lending one permission out of the map with `tracked_borrow_mut`, renumbering the keys
of a tracked map with `tracked_map_keys_in_place` and a key map built by `Map::new` over
`Set::range`, and proving a callee's `forall` requires from a `forall` of another shape.

**The model.** M082's stack had one exec pointer, at the end where nodes come and go. A queue
adds nodes at one end and removes them at the other, so it keeps two: `head` (the next node to
leave) and `tail` (the newest), both pointing into the same chain. The last node is then reached
two ways, from its predecessor's `next` and from `tail`. A `Box` cannot be shared like that (it
has exactly one owner); a `PPtr` is only an address, so it can be copied freely, and what is
unique is the permission, which sits once in the tracked map. Positions run from the head:
`ptrs[0]` is the head node, and `perms` holds node `i`'s permission at key `i`.

| Spec | Meaning |
|---|---|
| `self.owns@` (guide), `self.perms@` (exercise) | the `Map<nat, PointsTo<T>>` inside the `Tracked` field |
| `self.lamps@` (guide), `self.ptrs@` (exercise) | the `Seq<PPtr<T>>` inside the `Ghost` field |
| `perm.is_init()`, `perm.value()` | the cell holds a value; that value (only meaningful when it holds one) |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H040` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied at `….tracked_borrow_mut(k)` or `….tracked_remove(k)` (pointing into `map.rs`), tree `….dom().to_iset().contains(tmp%)` | the map is not known to hold `k` | name the `forall` instance that says so: `assert(self.wf_node(k));` (M082 R4) |
| precondition not satisfied at a call such as `set_next(…)`, `p.into_inner(..)` | the permission is not known to be for that pointer, or not known to hold a value | the same: the facts sit in a `forall` that has not fired at that position |
| precondition not satisfied at `….tracked_map_keys_in_place(key_map)`, tree `….contains(j) ==> ….contains(tmp%.index(j))` | some old key that `key_map` names is not known to be in the map | a `requires` or an `assert forall` that says the map holds every key `key_map` names (R3, R4) |
| precondition not satisfied at a call whose `requires` is a `forall` (`lemma_shift(…)`) | the `forall` is true but in another shape than the one you know | an `assert forall` in the callee's shape that names your facts inside (R4) |
| assertion failed, on the first line of an `assert forall` | at some `i` in range, the body is not proved | inside `by { }`, name the fact at the right position: `assert(old(self).wf_node(…));` |
| assertion failed, on an `assert(old(self).wf_node(i));` inside an `assert forall` | that old fact does not hold at some of these `i`: the old queue had no such position (✘ on `….dom().to_iset().contains(i)`) | guard it to the old positions, or name the position the node had in the old queue |
| postcondition not satisfied on `final(perm).is_init()` | the cell was left empty: a `take` with no `put` after it | `put` a value back (R1) |
| postcondition not satisfied on `final(self).well_formed()`, ✘ on the `tail` clause | the exec pointer `tail` does not match the ghost `ptrs` | set it in every case (the queue that becomes empty) |
| note: recommendation not met (at `m[k]`, pointing into `map.rs`) | `m[k]` is used where `m.dom().contains(k)` is not known. Information beside a real error | the fact that the map holds `k` |
| note: function body check: not all errors may have been reported | Verus stopped listing failures for that function | fix the ones shown and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus H040` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus H040`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

The trees print maps and permissions unfolded:

| The tree shows | It means |
|---|---|
| `m.dom().to_iset().contains(k)` | `m.dom().contains(k)` |
| `m.index(k)` | `m[k]` |
| `(mut_ref_future(old(perm)))`, `(mut_ref_current(old(perm)))` | `final(perm)`, `old(perm)` of a `&mut` parameter |
| `PPtr(perm.addr(), PhantomData) == l`, `perm.addr() == l.0` | `perm.pptr() == l` |
| `perm.mem_contents() is Init`, `perm.mem_contents().0` | `perm.is_init()`, `perm.value()` |
| `clip(nat, i + 1)` | `(i + 1) as nat` |

---

## Part 1 · `enqueue`, with the milestone `set_next`

Statement: add `x` at the tail. The view gains `x` at its end, and `well_formed` holds again. The
new node is the last one, so its `next` is `None`; the old last node (if any) must now point to
it.

The guide's strip of lamps plays the queue: `Lamp { watts: u32, color: u32 }` is a cell, `lamps`
the ghost pointer sequence, `owns` the tracked permission map, `lamp_ok(k)` the per-position fact
and `all_ok` the `forall` over it. A strip has no links and no exec pointers.

### Rewriting a cell in place

**R1 · `let v = l.take(Tracked(perm));` then `l.put(Tracked(perm), e);`**, with
`perm: &mut PointsTo<T>`, change the **context**. `take` needs `perm` for `l` and holding a value;
it returns that value and leaves the cell **empty** (`perm.is_init()` is now false). `put` needs
the cell empty and fills it with `e`. Together they rewrite a cell and keep its address: the
pointers to it stay valid. `write` would do it in one call, but only for a `Copy` type (Traps).
A `&mut` permission's `ensures` restate `final(perm).pptr()` and `final(perm).is_init()`, because
a caller knows only what the `ensures` say. Placeholders: a lamp `l` with permission `perm`, the
new wattage `w`.

| Experiment | Verifier |
|---|---|
| probe `assert(perm.is_init());` | ✗ unknown |
| off R1 `l.put(Tracked(perm), Lamp { watts: w, color: lamp.color });` | ✗ postcondition `final(perm).is_init(),` · ✗ postcondition `final(perm).value().watts == w,` · ✘ `(mut_ref_future(old(perm))).mem_contents() is Init` |

The probe sits between `take` and `put`: in a `&mut` parameter's body, `perm` is its current
value, and that cell is empty. The milestone `set_next` is R1 on a `Node`: keep `val`, set `next`.

### Lending one permission out of the map

**R2 · `self.owns.borrow_mut().tracked_borrow_mut(k)`** adds the **goal** that the map holds `k`,
then lends the permission at `k` as `&mut` without taking it out. Wrapped in `Tracked(..)` it goes
straight to a fn that takes `Tracked<&mut PointsTo<T>>`. Afterwards (**context**) the map is the
old map with `k` mapped to the permission as the callee left it, so the callee's `ensures` about
`final(perm)` become facts about `self.owns@[k]`. The key is a spec value of type `nat`: here
`k as nat` from an exec `u32`, but a `let ghost k = …;` in exec code works the same way inside
`Tracked(..)` (measured on the solution). Placeholders: a position `k` the `requires` says is
held, its lamp `l`.

| Experiment | Verifier |
|---|---|
| off R2 `old(self).owns@.dom().contains(k as nat),` | ✗ precondition `r1_rewatt(l, Tracked(self.owns.borrow_mut().tracked_borrow_mut(k as nat)), w);` |
| probe `assert(self.owns@.dom() == old(self).owns@.dom());` | ✓ known |

M082's pair `tracked_remove` + `tracked_insert` does the same in three lines:
`let tracked mut pt = ….tracked_remove(k);`, the call with `Tracked(&mut pt)`, then
`proof { ….tracked_insert(k, pt); }` (measured: the exercise verifies that way too).

In `enqueue` the old last node is at position `n - 1` (`n = |ptrs|`), and `tail` points to it.
Name `wf_node(n - 1)` first (M082 R4): both `tracked_borrow_mut` and `set_next` need its facts.
Then the new permission goes in at key `n` and the new pointer onto `ptrs` (M082 R1, R3), and
`well_formed`'s `forall` is re-proved (M082 R5). Each new position has one source. Position `n`
comes from the insert. Position `n - 1` comes from `set_next`'s `ensures`, by itself: its node
changed, so `old(self).wf_node(n - 1)` (still true, but about the old map) no longer describes it.
The other positions come from `old(self).wf_node(i)`, which the old queue has only at its own
positions `i < n`.

## Part 2 · `dequeue`, with the milestone `lemma_shift`

Statement: on an empty queue return `None` and change nothing. Otherwise remove the head node,
free it, and return `Some` of its value: the view loses its first element, and `well_formed` holds
again. The permissions left in the map sit at keys `1 ..= n - 1` (`n = |ptrs|`; ranges `a ..= b`
include both ends), but `wf_node` wants them at `0 ..= n - 2`: every key moves down by one.
`lemma_shift`'s own parameter counts the keys after the shift, so the call passes `n - 1`.

### Renumbering the keys of a tracked map

**R3 · `m.tracked_map_keys_in_place(key_map)`**, inside proof code, renames the keys of a tracked
map. `key_map: Map<nat, nat>` sends each **new** key to the **old** key whose value it receives;
build it with `Map::new(Set::range(lo, hi), |i: nat| …)`, whose keys are `lo ..= hi - 1`. The call
adds the **goal** that every old key `key_map` names is in the map (and that no two new keys name
the same old key, which the verifier sees by itself for `i + 1` or `i - 1`). Then it changes the
**context**: the map's keys are exactly `key_map`'s keys, and `m[j] == old m[key_map[j]]`. Keys
that `key_map` does not name are dropped. Placeholders: the guide shifts every key **up** by one
(new key `i` gets old key `i - 1`, for `0 < i <= n`), freeing key 0; the exercise goes down.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|i: nat\| i < n ==> #[trigger] old(m).dom().contains(i),` | ✗ precondition `m.tracked_map_keys_in_place(key_map);` · ✘ `(tmp%.dom().to_iset().contains(j) ==> (mut_ref_current(tmp%)).dom().to_iset().contains(tmp%.index(j)))` |
| probe `assert(m.dom().contains(0));` | ✗ unknown |

The probe shows a key outside `key_map`'s domain is gone. `Map::tracked_map_keys(m, key_map)`
does the same on a map passed by value (an associated fn: `m.tracked_map_keys(..)` does not
compile), so a map inside a `Tracked` field must first be moved out with
`vstd::modes::tracked_swap`; the in-place version does that for you.

### A callee's `forall` in another shape

**R4 · `assert forall|i: nat| i < n implies #[trigger] self.owns@.dom().contains(i) by { assert(self.lamp_ok(i)); }`**
changes the **context**: it proves a `forall` in the shape a callee's `requires` asks for (R3's
"the map holds every key below `n`") from a `forall` of another shape (`all_ok`, whose trigger is
`self.lamp_ok(i)`). The `requires` mentions only `dom().contains(i)`, so `all_ok` never fires by
itself. Inside the `by` block, name `lamp_ok(i)` at the arbitrary `i`. Placeholders: a strip with
`all_ok`, `n = |lamps|`.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|i: nat\| i < n ==> #[trigger] self.owns@.dom().contains(i));` | ✗ unknown |
| off R4 `assert(self.lamp_ok(i));` | ✗ assertion `assert forall\|i: nat\| i < n implies #[trigger] self.owns@.dom().contains(i) by {` |

In the exercise the keys `lemma_shift` needs are `1 ..= n - 1` of the **old** queue, so the facts
to name are `old(self).wf_node(i)`, at those positions.

### Worked combination

**W1 · R4 + R3, then M082's `tracked_insert`, ghost update and `forall` re-proof:** put a new lamp
at position 0 and move every old lamp up one position. R4 proves R3's `requires`, R3 frees key 0,
the new permission goes in there, and `lamps` becomes `seq![l] + lamps`. In the re-proof, position
`i > 0` of the new strip was position `i - 1` of the old one, so that is where the old fact is
named; position 0 comes from the insert.

| Experiment | Verifier |
|---|---|
| off W1 `assert(self.lamp_ok(i));` | ✗ assertion `assert forall\|i: nat\| i < n implies #[trigger] self.owns@.dom().contains(i) by {` |
| off W1 `assert(old(self).lamp_ok((i - 1) as nat));` | ✗ assertion `assert forall\|i: nat\| i < self.lamps@.len() implies #[trigger] self.lamp_ok(i) by {` |

`dequeue` is the mirror image: positions move **down**, so new position `i` was an old position
further along, and there is no new position to add. Before the renumbering, `dequeue` is M082's
`pop` at the front: name `wf_node(0)`, `tracked_remove(0)`, `into_inner`, and `head` becomes the
freed node's `next`.

## Traps

- **`take` leaves the cell empty.** Without the `put` after it, `final(perm).is_init()` fails (R1).
  `put` on a cell that still holds a value fails its precondition.
- **`write` needs a `Copy` type.** `t.write(Tracked(perm), Node { … })` gives "the trait bound
  `Node: std::marker::Copy` is not satisfied" (measured). Use `take` then `put`.
- **The old queue has no position `n`.** In `enqueue`, naming `old(self).wf_node(i)` at every
  new position, `n` included, gives "assertion failed" on that assert, ✘ on `wf_node`'s
  `perms@.dom().contains(i)`: the old map has no key `n`. Guard it with `i < n` (measured). At
  `n - 1` the old fact is still true (it is about `old(self)`), only not the one the new queue
  needs there, so naming it is harmless.
- **`tail` must follow `head` to `None`.** When `dequeue` removes the only node, the freed node's
  `next` is `None`; leaving `tail` as it was gives "postcondition not satisfied" on
  `final(self).well_formed()`, ✘ on the `tail` clause.
- **`lemma_shift`'s `requires` does not fire `well_formed`.** Calling it straight away gives
  "precondition not satisfied" at the call: prove its `forall` first (R4).
- **`nat` arithmetic changes type.** `i + 1` with `i: nat` is a `nat`, but `i - 1` is an `int`:
  write `(i - 1) as nat` where a `nat` is expected (W1). A `Seq` index wants an `int`:
  `self.ptrs@[i as int + 1]`.
- **Freeing is `into_inner`.** It needs the permission by value: take it out of the map with
  `tracked_remove` (M082 R2), not `tracked_borrow_mut`, which only lends it.
- **The verifier does not check the free.** A tracked permission may be dropped unused (it is
  affine, not linear): a `dequeue` that only `borrow`s the node and drops its permission also
  verifies (measured). It leaks the node; free it with `into_inner`.
- **No `=~=` is needed for the views.** The `ensures` compare sequences with `==`, which Verus
  proves element by element by itself (measured on the solution).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

`owns` is the tracked map (the exercise's `perms`), `lamps` the ghost pointers (`ptrs`), `lamp_ok`
the per-position fact (`wf_node`), `all_ok` the `forall` (inside `well_formed`).

| Need | Write | Entry |
|---|---|---|
| rewrite a non-`Copy` cell in place | `let v = l.take(Tracked(perm)); l.put(Tracked(perm), e);` | R1 |
| a `&mut` permission's `ensures` | `final(perm).pptr() == l, final(perm).is_init(), final(perm).value()… == …` | R1 |
| lend the permission at `k` to a call | `f(l, Tracked(self.owns.borrow_mut().tracked_borrow_mut(k)))` | R2 |
| a key map: new key `i` gets old key `g(i)` | `let ghost km = Map::<nat, nat>::new(Set::<nat>::range(lo, hi), \|i: nat\| g(i));` | R3 |
| renumber a tracked map's keys | `m.tracked_map_keys_in_place(km);` (in proof code; `m` a `&mut` map) | R3 |
| a callee's `forall` from yours | `assert forall\|i: nat\| … implies #[trigger] m.dom().contains(i) by { assert(self.lamp_ok(i)); }` | R4 |
| re-prove the `forall` after a shift | `assert forall\|i: nat\| i < n implies #[trigger] self.lamp_ok(i) by { assert(old(self).lamp_ok(…shifted i…)); }` | W1 |
| use the `forall` at one position `k` | `assert(self.wf_node(k));` | M082 R4 |
| take the permission at `k` out, then free | `let tracked pj = self.owns.borrow_mut().tracked_remove(k); let v = q.into_inner(Tracked(pj));` | M082 R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
