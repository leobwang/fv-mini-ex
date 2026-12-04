# H046 · Sharded table with submap ownership: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old`/`final`,
structs, `Vec` and `v@`, `for` loops with invariants and loop isolation, `spec fn`, `proof fn`,
`proof { }` blocks, `map!` and `set!` literals. From E099: the authority `GhostMapAuth`, ids, and
`agree`. From M086: tracked values, `let tracked`, `Tracked<T>`, modules with `closed spec fn`,
lending a tracked value. From M087: `.borrow_mut()` on a `Tracked` field, and an exec field kept in
step with a tracked one (`wf`). From M093: the submap `GhostSubmap`, `split_points_to` and
`combine_points_to`, and a points-to as the proof of a bound. **New here:** a whole submap as the
permission for many keys: `agree` on a submap (a forall, and how to make Verus apply it), `update`
with a map of new values, `split` by a set of keys and `combine` of two submaps; the map
operations `restrict`, `remove_keys` and `union_prefer_right`; a loop that changes a borrowed
tracked submap; lending one `&mut` tracked parameter to several calls.

**Terms.** A ghost map (`vstd::resource::map`) is split into tracked (proof-only, never copied)
pieces that share one id (a `Loc`):

| Piece | Spec | What holding it means |
|---|---|---|
| `auth: GhostMapAuth<K, V>` | `auth@`, the whole `Map<K, V>` | you see every entry, but may change one only together with its owner |
| `s: GhostSubmap<K, V>` (a **shard**) | `s@`, a `Map<K, V>` | you own the keys of `s@`: no other piece of the map owns them |

**`@@` on a `Tracked` field.** The table stores its authority as `auth: Tracked<GhostMapAuth<nat, u64>>`.
`self.auth@` is `Tracked`'s view, the authority itself (as a spec value), so `self.auth@.id()` is its
id; `self.auth@@` is the authority's view, the whole map. A borrowed shard parameter is already the
`GhostSubmap` (the pattern `Tracked(shard)` opened it), so its map is `shard@`, with one `@`.

**Ranges.** In prose, "keys 0–3" means 0, 1, 2 and 3. In code, `lo..hi` is Rust's range,
`lo <= k < hi`: `add_range(.., 0, 4, ..)` covers keys 0–3.

For maps `m`, `m2` and a set `ks`: `m.restrict(ks)` keeps only the keys in `ks`,
`m.remove_keys(ks)` drops them, and `m.union_prefer_right(m2)` is `m` with every entry of `m2`
added (on a key in both, `m2`'s value). `ks <= m.dom()` says every key of `ks` is a key of `m`.

Ownership is **per key**, so two shards of one map never share a key. That is the **frame**: what
worker A does with its shard cannot change a key of worker B's shard, and B's values are still the
table's values.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H046` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied at `self.vals[k]` (pointing into `std_specs/vec.rs`) or at `self.vals.set(k, v)` (into `pervasive.rs`) | `k < 8` is not known: no `requires` bounds `k`, and agree's forall was not applied to `k` | `lemma_shard_agrees` (R1); in exec code after a bare `agree`, `assert(self.auth@@.contains_key(k as nat));` |
| possible arithmetic underflow/overflow at `self.vals[k] + delta` | the value read is not known to be the shard's value, so the bound in `requires` does not apply | agree first (R1) |
| postcondition not satisfied on `final(self).wf()`, ✘ `….auth.view().index(k) == ….vals.view().index(k)` | the authority and `vals` disagree at `k`: one was changed and not the other | the missing `update` (R2, via `set_entry`) or `vals.set` |
| postcondition not satisfied on a map clause (`final(shard)@ == …`), ✘ `… =~= …` with "datatype is opaque here" | the map is not the one stated. The note is how a failed map `==` prints, not a separate error | the missing `update`, `split` or `combine` |
| precondition not satisfied at `update` (✘ `tmp%.dom().subset_of(….view().dom())`) | a key of the new-values map is not owned by the shard | update only keys the shard owns |
| precondition not satisfied at `split` | a key of the set is not in the shard: never there, or already split off | split each key once (R3) |
| precondition not satisfied at a call to `add_at` (or `update`) inside a loop, ✘ `….id() == ….id()` | loop isolation: the id equality from `requires` is not known in the loop | restate it in the invariant (R5) |
| precondition not satisfied at `t.read(..)` on `shard@.contains_key(k as nat)` | the shard lent does not own that key | lend the shard that owns it (after `migrate`, key 3 is in `b`) |
| ``cannot use `vstd::prelude::spec_literal_nat` in executable context`` | `set![3nat]` (spec) written in exec code: `migrate` outside `proof { }` | `proof { migrate(a, b, set![3nat]); }` |
| expression has mode spec, expected mode proof | `&self.auth@`: `@` is a spec copy, a proof fn wants the tracked authority | `self.auth.borrow()` |
| cannot take mutable borrow of ghost-mode place | `&mut self.auth@`. Mode errors come before verification: there is no `verification results` line | `self.auth.borrow_mut()` |
| E0507 ``cannot move out of `self.auth` which is behind a mutable reference`` | `let Tracked(mut a) = self.auth;` in `add_at`: that would leave the table without its authority | `.borrow_mut()`, not a pattern |
| E0507 `cannot move out of a shared reference` (or `of a mutable reference`) | `let Tracked(mut a) = &self.auth;` (or `&mut self.auth`): rustc's "consider borrowing here" help for the error above. The pattern `Tracked(a)` still moves, and the further `clone` help does not apply to a tracked value | `.borrow_mut()` |
| The Verus types 'nat' and 'int' can only be used in ghost code | `k as nat` (or `shard@[…]`) in exec code: a call of a proof fn such as `set_entry` outside `proof { }`, or returning a spec value | put the call in `proof { }`; return the exec `vals[k]` |
| `banned for this problem: pub` (from `./check`) | your code wrote `pub` or `impl` outside the frozen regions | write helpers without `pub`; inside `table` they are private to it |

In the trees, for a `&mut` parameter `mut_ref_current(old(s))` is `old(s)` and
`mut_ref_future(old(s))` is `final(s)`; `m.contains_key(k)` prints as `m.dom().to_iset().contains(k)`;
`ks <= m.dom()` prints as `ks.subset_of(m.dom())`; a by-value parameter `k` prints as `old(k)`.

---

## Part 1 · `read`

Statement: given a `wf()` table and a borrowed shard of its map (`shard.id() == self.id()`) that
owns key `k`, return the table's value at `k`, which must be `shard@[k]`. There is no `k < 8` in
`requires`: the shard is the bound. The milestone `lemma_shard_agrees` states the per-key fact.

### A shard gives the bound and the value

**R1 · `proof { p.agree(g.ledger.borrow()); }`** on a `GhostSubmap` changes the **context**:
`p@ <= ledger@`, i.e. `p@` is a submap of the ledger. That is a `forall` over `p`'s keys: each is
a key of the ledger, holding the same value. Its trigger is the key membership
(`….dom().contains(k)`), and in exec code Verus does not reliably apply it to `i` by itself. Name
the trigger with `assert(ledger@@.contains_key(i as nat));` and both facts for `i` follow; with
`ok(g)` (`wf()`), whose domain is exactly the plots, that is also the bound and
`plants[i] == p@[i]`. In a proof fn whose `ensures` names both facts for one key (the milestone
`lemma_shard_agrees`), the call alone is enough. `.borrow()` lends the authority inside the
`Tracked` field. Placeholders: `g: &Garden`, a patch `p: &GhostSubmap<nat, u32>` owning plot `i`.

| Experiment | Verifier |
|---|---|
| probe `assert(i < 3);` | ✗ assertion `assert(i < 3);` |
| off R1 `proof { p.agree(g.ledger.borrow()); }` | ✗ assertion `assert(g.ledger@@.contains_key(i as nat));` · ✗ postcondition `r == (p@[i as nat] > 0)` |
| off R1 `assert(g.ledger@@.contains_key(i as nat));` | ✗ precondition `g.plants[i] > 0` · ✗ postcondition `r == (p@[i as nat] > 0)` |
| probe `assert(g.plants@[i as int] == p@[i as nat]);` | ✓ known |

The probe `i < 3` sits before the steps. Without the assert, `agree` happened but was not applied
to `i`: the index is not known to be in bounds, and the value read is not known to be `p@[i]`.

## Part 2 · `add_range`

Statement: given a `wf()` table and a `&mut` shard of its map that owns every key `k` with
`lo <= k < hi`, with `old + delta` fitting in `u64` on each, add `delta` to those keys, in `vals`
and in the ghost map. Afterwards the table is `wf()` with the same id, and the shard has the same
id and keys, the new values on `lo <= k < hi` and the old ones elsewhere. The milestones `set_entry` (one key of the
shard and the authority) and `add_at` (one key, in `vals` too) split the work.

### Changing entries with their owner

**R2 · `p.update(a, m);`** (a proof fn of the shard, with the authority as `&mut`) changes the
**context** for both pieces: afterwards `p@ == old(p)@.union_prefer_right(m)` and
`a@ == old(a)@.union_prefer_right(m)`, with the ids unchanged. `m` may hold several keys; with a
one-key `map![k => v]` the result is `insert(k, v)`, and Verus compares the maps by itself (no `=~=`
step). Its `requires`, a **goal** at the call: every key of `m` is owned by `p`
(`m.dom() <= p@.dom()`), and `p.id() == a.id()`. Placeholders: `a: &mut GhostMapAuth<nat, u32>`,
`p: &mut GhostSubmap<nat, u32>` owning plots 0 and 1.

| Experiment | Verifier |
|---|---|
| off R2 `p.update(a, map![0nat => 0u32, 1nat => 0u32]);` | ✗ postcondition `final(p)@ == old(p)@.insert(0, 0).insert(1, 0)` · ✗ postcondition `final(a)@ == old(a)@.insert(0, 0).insert(1, 0)` · ✘ `(mut_ref_future(old(p))).view() =~= (mut_ref_current(old(p))).view().insert(0, 0).insert(1, 0)` |
| probe `p.update(a, map![5nat => 0u32]);` | ✗ precondition `p.update(a, map![5nat => 0u32]);` · ✗ postcondition `final(p)@ == old(p)@.insert(0, 0).insert(1, 0)` · ✘ `tmp%.dom().subset_of((mut_ref_current(tmp%)).view().dom())` |

### A loop over a borrowed shard

**R5 · a loop that changes a tracked `&mut` shard** changes the **goal list**: the shard changes
in the body, so the invariant is all that is known about it, inside the loop and after it. In the
body `p@` is the current map and `old(p)@` the map at entry. The function's `requires` are not
known inside (loop isolation), so restate them: the id equality the update needs, the facts
about the keys still to come, and that the shard keeps its keys. Then the part done so far.
Placeholders: `a`, `p` as in R2, borrowed through `Tracked(..)` parameters; `n: usize`; the loop
sets every plot `k < n` to 0.

| Experiment | Verifier |
|---|---|
| off R5 `p.id() == a.id(),` | ✗ precondition `proof { p.update(a, map![i as nat => 0u32]); }` · ✘ `(mut_ref_current(tmp%)).id() == (mut_ref_current(tmp%)).id()` |
| off R5 `p@.dom() == old(p)@.dom(),` | ✗ precondition `proof { p.update(a, map![i as nat => 0u32]); }` · ✗ invariant maintained `forall\|k: nat\| k < i ==> p@[k] == 0` · ✗ postcondition `final(p)@.dom() == old(p)@.dom()` · ✘ `tmp%.dom().subset_of((mut_ref_current(tmp%)).view().dom())` |
| off R5 `forall\|k: nat\| k < n ==> old(p)@.contains_key(k),` | ✗ precondition `proof { p.update(a, map![i as nat => 0u32]); }` · ✗ invariant maintained `p@.dom() == old(p)@.dom()` · ✗ invariant maintained `forall\|k: nat\| k < i ==> p@[k] == 0` · ✘ `tmp%.dom().subset_of((mut_ref_current(tmp%)).view().dom())` |
| off R5 `forall\|k: nat\| k < i ==> p@[k] == 0,` | ✗ postcondition `forall\|k: nat\| k < n ==> final(p)@[k] == 0` · ✘ `(mut_ref_future(old(p))).view().index(k) == 0` |
| probe `assert(old(p).id() == old(a).id());` | ✗ assertion `assert(old(p).id() == old(a).id());` |

The probe is the function's own `requires`, asked inside the loop: unknown there. The exercise's
loop needs two more roles that R5 leaves out, because its ensures do not mention them: `self.wf()`
with the table's id, and "every other key of `old(shard)@` still holds its old value" (the
untouched part), since `add_range` promises that too.

### Worked combinations

**W1 · R1 + R2 through `Tracked` fields:** clear plot `i` of a garden. `agree` plus the assert
(R1) give the bound for the Vec write; the update (R2) gets the authority from
`g.ledger.borrow_mut()`; then `g.plants.set(i, 0)`, so `ok()` holds again.

| Experiment | Verifier |
|---|---|
| off W1 `assert(g.ledger@@.contains_key(i as nat));` | ✗ precondition `g.plants.set(i, 0);` |
| off W1 `proof { p.update(g.ledger.borrow_mut(), map![i as nat => 0u32]); }` | ✗ postcondition `ok(final(g))` · ✗ postcondition `final(p)@ == old(p)@.insert(i as nat, 0)` · ✘ `(mut_ref_future(old(g))).ledger.view().index(i) == (mut_ref_future(old(g))).plants.view().index(i)` |

**W3 · W1 twice on one borrowed shard:** `Tracked(p)`, with `p` a `&mut` parameter, lends it
again on each call, so `p` is still usable afterwards, and each call's `ensures` describes the
next `p@`.

| Experiment | Verifier |
|---|---|
| off W3 `w1_clear_plot(g, Tracked(p), 2);` | ✗ postcondition `final(p)@ == old(p)@.insert(0, 0).insert(2, 0)` · ✘ `(mut_ref_future(old(p))).view() =~= (mut_ref_current(old(p))).view().insert(0, 0).insert(2, 0)` |
| probe `w1_clear_plot(g, Tracked(p), 7);` | ✗ precondition `w1_clear_plot(g, Tracked(p), 7);` · ✗ postcondition `final(p)@ == old(p)@.insert(0, 0).insert(2, 0)` · ✘ `(mut_ref_current(tmp%)).view().dom().to_iset().contains(tmp%)` |

The exercise's `add_at` adds `delta` instead of clearing: read `vals[k]` after the agree, add,
then update and write. `add_range` is R5's loop with `self.add_at(Tracked(shard), i, delta)` as
its body, lending the shard as W3 does.

## Part 3 · `split_shard`

Statement: given a `&mut` shard `sub` and a set `keys` of its keys, return a shard with `sub`'s
id that owns exactly those keys (its map is `old(sub)@.restrict(keys)`), and leave `sub` the rest
(`old(sub)@.remove_keys(keys)`).

### Carving keys off a shard

**R3 · `let tracked q = p.split(ks);`** on a `&mut GhostSubmap` changes the **context**: `q` is a
new shard with `p`'s id that owns exactly `ks` (`q@ == old(p)@.restrict(ks)`), and `p` keeps the
rest (`p@ == old(p)@.remove_keys(ks)`). Verus proves both map equalities from `split`'s ensures by
itself. Its `requires`, a **goal**, is `ks <= p@.dom()`: only keys `p` owns can be split off,
once. There is no step to toggle: without the call there is no `q`. Placeholders:
`p: &mut GhostSubmap<nat, u32>`, `ks = set![0nat, 1nat]`.

| Experiment | Verifier |
|---|---|
| probe `assert(q@ == old(p)@.restrict(set![0nat, 1nat]));` | ✓ known |
| probe `assert(p@ == old(p)@.remove_keys(set![0nat, 1nat]));` | ✓ known |
| probe `let tracked again = p.split(set![1nat]);` | ✗ precondition `let tracked again = p.split(set![1nat]);` |

## Part 4 · `migrate`

Statement: given two `&mut` shards `from` and `to` of one map and a set `keys` of `from`'s keys,
move those keys, with their values, from `from` to `to`. Also return the fact that `to` owned none
of them before.

### Giving keys to another shard

**R4 · `p.combine(q);`** changes the **context**: `q`'s keys join `p`,
`p@ == old(p)@.union_prefer_right(q@)`, and `q` is used up. It also says the two had no key in
common, `old(p)@.dom().disjoint(q@.dom())`: two shards of one map never own the same key. That fact
is learned here, not required. Its `requires`, a **goal**, is `p.id() == q.id()`. Leaving `q`
unused is no error by itself (Verus lets a tracked value be dropped); the `ensures` that wants it
back is what fails. Placeholders: `p: &mut GhostSubmap<nat, u32>`, `q: GhostSubmap<nat, u32>`
(owned).

| Experiment | Verifier |
|---|---|
| probe `assert(!q@.contains_key(0) \|\| !old(p)@.contains_key(0));` | ✗ assertion `assert(!q@.contains_key(0) \|\| !old(p)@.contains_key(0));` |
| off R4 `p.combine(q);` | ✗ postcondition `final(p)@ == old(p)@.union_prefer_right(q@)` |
| probe `assert(old(p)@.dom().disjoint(q@.dom()));` | ✓ known |

The first probe sits before the combine: there, nothing says the two shards are disjoint.

### Worked combination

**W2 · R3 + R4 on one shard:** lend plot 0 out (split) and take it back (combine): the shard is as
before.

| Experiment | Verifier |
|---|---|
| probe `assert(!p@.contains_key(0));` | ✓ known |
| off W2 `p.combine(q);` | ✗ postcondition `final(p)@ == old(p)@` |

The exercise is R3 on one borrowed shard and R4 on another, in one proof fn body: split `keys` off
`from` (with your `split_shard`), then combine the piece into `to`. The disjointness postcondition
comes from R4's ensures.

## Part 5 · `worker_round`

Statement: outside `table`, with a `wf()` table `t` and two `&mut` shards of its map, `a` owning
keys 0–3 and `b` owning 4–7, worker A adds `delta` to all its keys; worker B reads key 5; key 3
then moves from A to B and is read through `b`. Afterwards `r.0 == old(b)@[5]` (B's key, untouched
by A), `r.1 == old(a)@[3] + delta`, `a` owns keys 0–2 with the new values, and
`b@ == old(b)@.insert(3, r.1)`. Here `t`'s fields are private: `read` and `add_range`, each shown
a shard, are the only way in.

The exercise needs no new entry: it is four calls of your own functions, in the order of its
SKELETON, each lending the shard that owns the keys it touches (W3 shows lending a `&mut` shard
again; a `&mut` can also be lent where `&` is expected). `migrate` takes a spec set, so it goes in
`proof { }`. Nothing is needed between `add_range` and the first `read`: `add_range` was never
given `b`, so `b@` is still `old(b)@` (the frame).

## Traps

- **Agree on a shard gives a forall** (R1). In exec code, `assert(auth@@.contains_key(k as nat));`
  after the `agree` makes Verus apply it to `k`; the milestone `lemma_shard_agrees` packages the
  per-key fact so `read` and `add_at` need only call it.
- **No bound on `k`, on purpose.** `read` and `add_range` have no `k < 8`: the shard is the bound.
- **`@` is a spec copy, not the tracked authority.** `&self.auth@` is "expression has mode spec,
  expected mode proof", and `&mut self.auth@` is "cannot take mutable borrow of ghost-mode place".
  Lend the field with `self.auth.borrow()` / `self.auth.borrow_mut()`.
- **Behind `&mut self`, the authority cannot be moved out.** `let Tracked(mut a) = self.auth;` is
  E0507, and rustc's suggested `&self.auth` is E0507 again ("cannot move out of a shared
  reference"): a `Tracked(a)` pattern always moves. Use `.borrow_mut()`.
- **Loop isolation forgets the ids** (R5). Restate `old(shard).id() == old(self).id()`, the
  requires about `lo..hi`, and the shard's `dom()`, or the call in the body fails its
  precondition.
- **The untouched part.** `add_range` also promises the keys outside `lo..hi` keep their values.
  Without that invariant even the done part is not maintained: the old value of key `i` is no
  longer known when the body reaches it.
- **Proof fns go in `proof { }`.** `set_entry` with `k as nat` outside it is "The Verus types 'nat'
  and 'int' can only be used in ghost code", and `migrate` with `set![3nat]` is "cannot use
  `vstd::prelude::spec_literal_nat` in executable context".
- **Tracked pieces can be dropped.** A split-off piece that is never combined is no error by
  itself; the `final(to)@` clause is what fails (R4).
- **A key leaves a shard once.** After `migrate`, key 3 is `b`'s: reading it through `a`, or
  running `t.add_range(Tracked(a), 0, 4, ..)` (keys 0–3) after the migrate, fails a precondition
  (✘ `….view().dom().to_iset().contains(k)`).
- **Lending a `&mut` parameter again.** `Tracked(a)` with `a: &mut GhostSubmap` lends it for one
  call, and `a` is usable afterwards (W3). `Tracked(b)` also lends a `&mut` where `&` is expected.
- **No `=~=` needed here.** Verus proves the map equalities of `update`, `split` and `combine` by
  itself at this version; a failed one still prints as `=~=`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| import the ghost map pieces | `use vstd::resource::map::{GhostMapAuth, GhostSubmap};` | |
| the bound and the value from a shard (proof fn) | `shard.agree(auth);` with ensures naming `auth@.contains_key(k)` and `auth@[k] == shard@[k]` | R1 |
| the same in exec code | `proof { s.agree(self.auth.borrow()); } assert(self.auth@@.contains_key(k as nat));` | R1, W1 |
| change keys of a shard and the authority together | `shard.update(auth, map![k => v]);` (exec: `proof { s.update(self.auth.borrow_mut(), m); }`) | R2, W1 |
| carve keys `ks` off a shard | `let tracked q = s.split(ks);` gives `q@ == old(s)@.restrict(ks)`, `s@ == old(s)@.remove_keys(ks)` | R3 |
| give a shard's keys to another | `to.combine(q);` gives `old(to)@.union_prefer_right(q@)` and disjointness | R4, W2 |
| a loop that changes a borrowed shard | restate ids, `dom()`, the requires; keep the done part (and the untouched part) | R5 |
| lend a `&mut` tracked parameter to a call, again and again | `f(Tracked(s))` | W3 |
| a set of keys | `set![3nat]` (spec: only in `proof { }` or contracts) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
