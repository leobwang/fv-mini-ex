# M082 · PPtr stack with a tracked permission map: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `spec fn`, `&mut self` with
`old(self)`/`final(self)`, `Seq` (`push`, `update`, `drop_last`, `last`), `Map` (`dom().contains`,
`m[k]`), `forall` with `#[trigger]`, `assert forall … implies … by { … }`; and E094: `PPtr<T>`,
`PointsTo<T>` with `pptr()`/`is_init()`/`value()`, `PPtr::new`, `into_inner`, passing a
permission as `Tracked(..)`. **New here:** many permissions in one tracked map stored in a struct
field (`Tracked<Map<nat, PointsTo<T>>>`), `tracked_insert` and `tracked_remove` through
`borrow_mut()`, assigning a `Ghost` field in a `proof` block, naming one instance of a
`forall` (`assert(self.f(k));`), and re-proving a `forall` about `self` after a write to `self`.

**The model.** A pointer is only an address; the right to use its cell is a permission (E094).
A structure with many cells keeps their permissions together, in a **tracked map**: a ghost value
(erased from the compiled code, never copied) from a position to the permission for the cell at
that position. Next to it, a **ghost sequence** says which pointer sits at each position. Neither
changes unless a line in a `proof { }` block (or a `let tracked`) changes it: allocating or freeing
a cell does not touch them.

| Spec | Meaning |
|---|---|
| `self.owns@` (guide), `self.perms@` (exercise) | the `Map<nat, PointsTo<T>>` inside the `Tracked` field |
| `self.jars@` (guide), `self.ptrs@` (exercise) | the `Seq<PPtr<T>>` inside the `Ghost` field |
| `m.dom().contains(k)` | the map holds position `k` |
| `m[k].pptr()`, `m[k].is_init()`, `m[k].value()` | the permission at `k`: its pointer, whether its cell holds a value, that value |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M082` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied at `….tracked_remove(k)` (pointing into `map.rs`), tree `….dom().to_iset().contains(tmp%)` | the map is not known to hold `k` | a `requires`, or name the `forall` instance that says so: `assert(self.jar_ok(k));` (R4) |
| precondition not satisfied at `q.into_inner(..)` or `q.borrow(..)` (pointing into `simple_pptr.rs`) | the permission is not known to be for `q`, or not known to hold a value | the same: the facts sit in a `forall` that has not fired at that position (R4) |
| assertion failed, on `self.jar_ok(i)` of an `assert forall` | at some `i` in range, the new self's fact is not proved | inside the `by { }`, name the old self's fact, `assert(old(self).jar_ok(i));`, under a guard if some new positions are not old ones (R5) |
| postcondition not satisfied on `final(self).all_ok()` (in the exercise, `final(self).well_formed()`), pointing at the `forall` | the `forall` for the new self was never re-proved | an `assert forall` before the return (R5) |
| postcondition not satisfied on a clause about `final(self).owns@` or `final(self).jars@` | a tracked or ghost field was not updated: allocating or freeing does not change it | the `tracked_insert` (R1), `tracked_remove` (R2) or ghost assignment (R3) |
| cannot call function `vstd::map::impl&%0::tracked_remove` with mode proof | the result of `tracked_remove` is bound with a plain `let`, which is exec code | `let tracked` (R2) |
| note: recommendation not met (at `m[k]`, pointing into `map.rs`) | `m[k]` is used where `m.dom().contains(k)` is not known. Information beside a real error | the fact that the map holds `k` |
| note: function body check: not all errors may have been reported | Verus stopped listing failures for that function | fix the ones shown and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus M082` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus M082`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

The trees print maps and permissions unfolded:

| The tree shows | It means |
|---|---|
| `m.dom().to_iset().contains(k)` | `m.dom().contains(k)` |
| `m.index(k)` | `m[k]` |
| `(mut_ref_future(old(self))).owns` | `final(self).owns@`: the tree drops the `@` |
| `PPtr(pj.addr(), PhantomData) == q`, `pj.addr() == q.0` | `pj.pptr() == q` |
| `pj.mem_contents() is Init`, `pj.mem_contents().0` | `pj.is_init()`, `pj.value()` |
| `old(k)` | the parameter `k` as passed in |

---

## Part 1 · `push`

Statement: the stack's nodes are heap cells `PPtr<Node>`, each holding `val` and `next` (the node
below it, `None` at the bottom). `ptrs` (ghost) lists the node pointers from the bottom, `perms`
(tracked) maps each position `i` to node `i`'s permission, and `top` is the last pointer.
`well_formed` says every position satisfies `wf_node` (the map holds it, the permission is for
`ptrs[i]`, the node holds a value whose `next` is `ptrs[i - 1]`, or `None` at 0), the map holds no
other position, and `top` is right. Put `x` on top, so the view (the values from the bottom) gains
`x` at its end, and keep `well_formed`.

The guide's shelf plays the stack: `Jar { beans: u32 }` is a cell, `jars` the ghost pointer
sequence, `owns` the tracked permission map, `jar_ok(k)` the per-position fact and `all_ok` the
`forall` over it. A shelf has no links and no top pointer.

### Putting a permission into the map

**R1 · `self.owns.borrow_mut().tracked_insert(k, pj);`** inside `proof { }` changes the
**context**: afterwards `self.owns@` is the old map with `k` mapped to `pj`. An old entry at `k` is
replaced. `pj` is tracked, so it moves into the map and cannot be used afterwards. `borrow_mut()`
lends the map inside the `Tracked` field as `&mut`; it has no goal. Placeholders: the slot
`k: u32` (as `k as nat`), a fresh jar `q` with permission `pj`.

| Experiment | Verifier |
|---|---|
| off R1 `self.owns.borrow_mut().tracked_insert(k as nat, pj);` | ✗ postcondition `final(self).owns@.dom().contains(k as nat),` · ✗ postcondition `final(self).owns@[k as nat].pptr() == q,` · ✘ `(mut_ref_future(old(self))).owns.dom().to_iset().contains(old(k))` |
| probe `assert(self.owns@ == old(self).owns@.insert(k as nat, pj));` | ✓ known |

Without the insert the permission is simply dropped, and the new jar is owned by nobody.

### Updating a ghost field

**R3 · `self.jars@ = e;`** inside `proof { }` changes the **context**: a `Ghost` field is assigned
in ghost code, and afterwards `self.jars@ == e`. Ghost state changes only when a line says so.
Placeholders: a pointer `q`, appended with `Seq::push`.

| Experiment | Verifier |
|---|---|
| off R3 `self.jars@ = self.jars@.push(q);` | ✗ postcondition `final(self).jars@ == old(self).jars@.push(q),` |

The exec form `self.jars = Ghost(self.jars@.push(q));` does the same outside a `proof` block.

### Re-proving the `forall` for the new self

**R5 · `assert forall|i: nat| i < n implies #[trigger] self.jar_ok(i) by { assert(old(self).jar_ok(i)); }`**
changes the **context**. After **any** write to `self`, even to a field the `forall` never reads,
`all_ok` of the new self is a new goal. Its terms are `self.jar_ok(i)`; the known `forall` is about
`old(self)` and fires only at `old(self).jar_ok(i)`. Nothing mentions that term, so the verifier
cannot carry the old facts over. The `assert forall` takes an arbitrary `i` and names the old term
inside; `jar_ok` of the new self then follows from what changed and what did not. Placeholders: a
shelf whose exec `label` is overwritten.

| Experiment | Verifier |
|---|---|
| probe `assert(self.owns@ == old(self).owns@);` | ✓ known |
| off R5 `assert(old(self).jar_ok(i));` | ✗ assertion `assert forall\|i: nat\| i < self.jars@.len() implies #[trigger] self.jar_ok(i) by {` |

The probe shows the verifier knows the fields are unchanged: the gap is only the trigger. In the
exercise, a new position appears that the old stack did not have, and `old(self).wf_node(i)` is
false there. Name the old fact only where it holds; the new position comes from R1 and R3.

## Part 2 · `pop`

Statement: on an empty stack return `None` and change nothing. Otherwise remove the top node,
free it, and return `Some` of its value: the view loses its last element, and `well_formed` holds
again. The freeing is asked for but not checked (Traps): the `ensures` say nothing about the heap
cell, and a tracked permission may be dropped unused.

### Naming one instance of a `forall`

**R4 · `assert(self.jar_ok(k));`** changes the **context**. `all_ok` is a `forall` whose trigger
is `self.jar_ok(i)`: it is used only at positions where that term appears. A call that needs a fact
about position `k` (the map holds `k`, the permission is for `q`) does not mention `jar_ok(k)`, so
the `forall` stays unused. The assert names the term, the `forall` fires at `k`, and the three facts
of `jar_ok(k)` become known. Placeholders: `k < |jars|`, its pointer `q == jars[k]`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.owns@.dom().contains(k as nat));` | ✗ unknown |
| off R4 `assert(self.jar_ok(k as nat));` | ✗ precondition `let tracked pj = self.owns.borrow_mut().tracked_remove(k as nat);` · ✗ precondition `let jar = q.into_inner(Tracked(pj));` · ✘ `pj.addr() == q.0` · ✘ `pj.mem_contents() is Init` |

### Taking a permission out of the map

**R2 · `let tracked pj = self.owns.borrow_mut().tracked_remove(k);`** adds the **goal** that the
map holds `k`, then changes the **context**: `pj` is the old entry at `k`, now owned (so it can be
given away, to `into_inner` say), and `self.owns@` is the old map without `k`. `let tracked` is
needed (Traps). Placeholders: a slot `k` the `requires` says is held.

| Experiment | Verifier |
|---|---|
| off R2 `old(self).owns@.dom().contains(k as nat),` | ✗ precondition `let tracked pj = self.owns.borrow_mut().tracked_remove(k as nat);` |
| probe `assert(pj == old(self).owns@[k as nat]);` | ✓ known |

Then `q.into_inner(Tracked(pj))` frees the cell and returns the value it held (E094's Traps):
one call instead of `take` followed by `free`.

### Worked combinations

**W1 · R4 + R2 + R1 + R3 + R5:** replace the jar at slot `k` by a fresh jar holding `b`, freeing
the old one. The old permission comes out of the map (R4 names the fact R2 needs) and is freed by
`into_inner`; the new one goes in at the same slot (R1); `jars` gets the new pointer at `k` (R3,
with `Seq::update`). Then `all_ok` is re-proved for the new shelf (R5). Every slot of the new shelf
was a slot of the old one, so here the old fact can be named at every `i` with no guard: at
`i != k` it gives `jar_ok` directly, and at `k` the new entry does.

| Experiment | Verifier |
|---|---|
| off W1 `assert(self.jar_ok(k as nat));` | ✗ precondition `let tracked pj_old = self.owns.borrow_mut().tracked_remove(k as nat);` · ✗ precondition `let _ = q.into_inner(Tracked(pj_old));` · ✘ `pj_old.mem_contents() is Init` |
| off W1 `assert(old(self).jar_ok(i));` | ✗ assertion `assert forall\|i: nat\| i < self.jars@.len() implies #[trigger] self.jar_ok(i) by {` |

The exercise uses the same pieces in two other shapes: `push` adds a position at the end (R1, R3,
then R5 with the old fact only below the old length), and `pop` removes the last one (R4, R2,
`into_inner`, R3 with `drop_last`, then R5).

## Traps

- **Allocating or freeing does not change the ghost state.** After `PPtr::new`, the permission
  must go into the map (R1) and the pointer into the ghost sequence (R3), each by its own line.
- **`old(self).wf_node(i)` is false at a position the old stack did not have.** Asserting it
  there inside the `assert forall` fails ("assertion failed"). Guard it.
- **`tracked_remove` needs the key in the map, `tracked_insert` does not.** The fact usually sits
  in `well_formed`'s `forall`: name it first with `assert(self.wf_node(n));` (R4).
- **The removed permission must not stay in the map** in `pop`. Reading the node through
  `tracked_borrow(n)` and leaving the entry gives "postcondition not satisfied" on
  `final(self).well_formed()`, with `✘` on `i < (mut_ref_future(old(self))).ptrs.len()`: the map
  holds a position beyond `ptrs`.
- **Write `let tracked`,** not `let`, for the result of `tracked_remove`. A plain `let` in an exec
  fn is exec code, which cannot call a proof fn. In `pop`, with the ghost key `n`, Verus says
  "cannot call function `vstd::map::impl&%0::tracked_remove` with mode proof" (measured on the
  solution). In the guide, where the key is the exec `k as nat`, it says "The Verus types 'nat'
  and 'int' can only be used in ghost code" first.
- **The verifier does not check that `pop` frees the node.** Tracked permissions are affine: one
  may be dropped unused, and the `ensures` say nothing about the heap. A `pop` that removes the
  permission, reads the node with `p.borrow(Tracked(&perm))` and never calls `into_inner` or
  `free` verifies (measured), and leaks the cell. Free it with `into_inner`: that is part of the
  exercise.
- **No `=~=` is needed for the view.** The `ensures` compare sequences with `==`, which Verus
  proves element by element by itself (measured on the solution).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

`owns` is the tracked map (the exercise's `perms`), `jars` the ghost pointers (`ptrs`), `jar_ok`
the per-position fact (`wf_node`), `all_ok` the `forall` (inside `well_formed`).

| Need | Write | Entry |
|---|---|---|
| a field holding many permissions | `owns: Tracked<Map<nat, PointsTo<T>>>`, read as `self.owns@` | R1 |
| put a permission in at `k` | `proof { self.owns.borrow_mut().tracked_insert(k, pj); }` | R1 |
| update a ghost field | `proof { self.jars@ = self.jars@.push(q); }` | R3 |
| use the `forall` at one position `k` | `assert(self.jar_ok(k));` | R4 |
| take the permission at `k` out | `let tracked pj = self.owns.borrow_mut().tracked_remove(k);` | R2 |
| free a cell and get its value | `let v = q.into_inner(Tracked(pj));` | R2 |
| re-prove the `forall` after changing `self` | `assert forall\|i: nat\| i < n implies #[trigger] self.jar_ok(i) by { if … { assert(old(self).jar_ok(i)); } }` | R5 |
| a ghost name for a position | `let ghost n = (self.jars@.len() - 1) as nat;` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
