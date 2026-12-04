# M094 · Name registry with duplicable receipts: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters and `&mut self` with
`old`/`final`, structs, `Vec` (`push`, `v[i]`, `v@`), `for` loops with invariants, spec `Map` and
`Seq` (`contains_key`, `m[k]`, `insert`, `contains`), `proof fn` and `proof { }` blocks. From M037:
inside a loop the `requires` and earlier facts are not known, so an invariant restates them. From
M046: `broadcast use vstd::seq_lib::group_seq_properties;` at file level for `push`/`contains`
facts. From M087: tracked values, `let tracked`, `Tracked<T>` fields changed in place through
`.borrow_mut()`. From E099: a `GhostMapAuth` (the authority over a ghost map), a `GhostPointsTo`
(one entry of it), `agree`, and ids of type `Loc`. **New here:** allocating an authority
(`GhostMapAuth::new`); `insert` on it; turning a points-to into a **persistent** one (`persist`)
that can be copied (`duplicate`) but never changed; reading an authority in a `Tracked` field
through `.borrow()`; a `wf` (well-formedness predicate) you write yourself, tying exec `Vec`s
to a ghost map in both directions; and a search loop that has no "not found" exit.

**Terms.** A **ghost map resource** splits one ghost `Map` between tracked (proof-only, uncopyable)
pieces. The **authority** `a: GhostMapAuth<K, V>` holds the whole map `a@`; an exec struct that
keeps it in a field `auth: Tracked<GhostMapAuth<..>>` reads the map as `auth@@` (the first `@`
opens the `Tracked`, the second gives the map). A **points-to** owns one entry `key() -> value()`.
Both carry an id (`id()`, a `Loc`: vstd's identifier for one ghost resource instance) naming
the map they belong to; pieces with equal ids belong to the same map. A **persistent points-to**
(`GhostPersistentPointsTo`) is a points-to that has given up ownership: it can no longer be
updated, so its entry is fixed for good, and in exchange it can be **duplicated** as often as you
like. A **receipt** in the exercise is such a persistent points-to: proof that the name is bound to
that value, which anyone may hold copies of.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M094` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied, pointing at `self.auth.borrow_mut().insert(name, val)` (and at `!old(self)@.contains_key(k)` in vstd's `map.rs`) | the name is not known to be absent from `auth@@` | scan `names` with the "not among `names[0..i)`" invariant (R3), and give `wf` the clause "every key is among `names`" with its trigger (R1) |
| postcondition not satisfied on `r is None <==> old(self).auth@@.contains_key(name)` | at that return, the verifier cannot tell whether the name is taken: `wf` does not link `names` to `auth@@` | write `wf` in both directions (R1); restate `self.wf()` in the loop invariant |
| postcondition not satisfied on `final(self).wf()`, ✘ on `names.view().contains(k)` | after the push, the old keys are not known to be in the longer `names` | `broadcast use vstd::seq_lib::group_seq_properties;` at file level (M046) |
| postcondition not satisfied on `v == r.value()` at `return self.vals[i]` | inside the loop the agree fact is not known | restate `self.auth@@[name] == r.value()` in the invariant (R6, M037) |
| postcondition not satisfied on `v == r.value()` at the final `0` | the verifier cannot rule out that the loop ends without finding the name | the invariant "name is not among `names[0..i)`" (R3), and `wf`'s clause "every key is among `names`" (R1) |
| invariant not satisfied before loop on `self.auth@@[name] == r.value()` | nothing links the receipt to the authority yet | `proof { r.agree(self.auth.borrow()); }` before the loop (R6) |
| postcondition not satisfied on `r.auth@@ == Map::<u64, u64>::empty()` (and on `r.wf()`) | the authority came from `GhostMapAuth::dummy()`, whose map is unknown | `GhostMapAuth::<u64, u64>::new(Map::empty())` (R2) |
| `cannot take mutable borrow of ghost-mode place` | `self.auth@.insert(..)`: `@` gives a spec copy of the authority, which cannot be changed. Mode errors come before verification: there is no `verification results` line | `self.auth.borrow_mut().insert(..)` |
| E0507 `cannot move out of self.auth which is behind a mutable reference` (or `a shared reference`) | `let Tracked(a) = self.auth;` on a borrowed registry | change it in place with `.borrow_mut()` (register), or lend it with `.borrow()` (lookup, R6) |
| E0507 `cannot move out of a shared reference` (or `of a mutable reference`) | `let Tracked(a) = &self.auth;` (or `&mut self.auth`): rustc's "consider borrowing here" help for the error above. A `Tracked(a)` pattern still moves the authority out; the further `clone` help does not apply | `.borrow_mut()` / `.borrow()`, not a pattern |
| E0308 `mismatched types` on `r.agree(self.auth@)`, then `expression has mode spec, expected mode proof` on rustc's help `r.agree(&self.auth@)` | agree takes the tracked authority by reference; `self.auth@` is a spec copy | `r.agree(self.auth.borrow())` (R6) |
| ``cannot call function `…::insert` with mode proof`` (or `…::agree`) | a proof fn called in a plain exec statement | `let tracked pt = …;` or `proof { … }` |
| E0308 `mismatched types` on `Some(Tracked(pt))` | `pt` is a plain `GhostPointsTo`; the result wants a persistent one | `Some(Tracked(pt.persist()))` (R5) |
| E0532 `expected tuple struct or tuple variant, found struct Tracked` | `Some(Tracked(t)) =>` as a match arm: a `Tracked(..)` pattern works in a `let` or a parameter, not in a match arm | `Some(t) =>`, then `t.borrow()` (or `let Tracked(x) = t;`) |
| E0382 `use of moved value: t` | `(t, t)`: a tracked value is moved once and never copied | `let tracked u = t.borrow().duplicate();`, then `(t, Tracked(u))` (R7) |
| note: automatically chose triggers … low confidence, pointing at your `wf` | a `forall` in `wf` has no `#[trigger]`, and Verus picked one that may never fire | mark the term the goals mention (R1) |

In the trees, `m.contains_key(k)` prints as `m.dom().to_iset().contains(k)`, `self.auth@@` as
`self.auth.view()`, a by-value parameter `name` as `old(name)`, and for `&mut self`
`mut_ref_current(old(self))` is `old(self)` and `mut_ref_future(old(self))` is `final(self)`.

---

## Part 1 · `wf`

Statement: write the body of `wf()` (stub: `true`). `wf` stands for **well-formedness**: the
invariant every `Registry` keeps between calls. It is all that `register` and `lookup` know
about `self`, and `new` must make it true for the empty registry. The ensures about `auth@@`, the
id and the receipts are frozen, so a `wf` that says too little makes those functions fail, and one
that says something false fails in `new`.

### The direction that rules a key out

**R1 · the clause "every key of the map is in the list"**,
`forall|k| #[trigger] m.contains_key(k) ==> s.contains(k)`, changes the **context**: with it,
"`x` is in none of `s`" gives "`x` is not a key of `m`". The other direction (every list entry is
a key, with its value) is what `lookup` reads values with, but it cannot rule a key out. A `forall`
fact fires only at terms that match its trigger: here the goal `!m.contains_key(x)` is one.
Without `#[trigger]` Verus picks `s.contains(k)`, which no line mentions, and the fact stays
unused (`r1_no_trigger`). Placeholders: `m: Map<u32, u32>`, `s: Seq<u32>`, `x: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `forall\|k: u32\| #[trigger] m.contains_key(k) ==> s.contains(k),` | ✗ postcondition `!m.contains_key(x),` |
| probe `assert(!m.contains_key(x));` | ✗ assertion `assert(!m.contains_key(x));` |

The probe is in `r1_no_trigger`, whose clause has no `#[trigger]`. In the exercise `wf` has three
clauses: the two `Vec`s have the same length; each `names[i]` is a key of `auth@@` mapping to
`vals[i]` (trigger on `names[i]`); and R1's clause, with `auth@@` as `m` and `names@` as `s`.

## Part 2 · `new`

Statement: return a `wf` registry whose map `auth@@` is empty.

### Allocating an authority

**R2 · `let tracked (b, _all) = GhostMapAuth::<u32, u32>::new(m);`** changes the **context**: `b`
is a new authority with `b@ == m` and a fresh id. The second half of the pair is a submap owning
every key of `m`; with `m` empty there is nothing in it, so bind it to `_all` and let it drop.
`GhostMapAuth::dummy()` (the stub's placeholder) also has the right type, but its ensures say
nothing about its map. A `let tracked` line may stand in an exec body, so `new` needs no `proof { }`
block; wrap the authority as `Tracked(b)` in the struct literal. Placeholders: `b` (a new book,
returned on its own, not yet in a `Wall`), `m == map![1u32 => 10u32]`.

| Experiment | Verifier |
|---|---|
| probe `let tracked b = GhostMapAuth::<u32, u32>::dummy();` | ✗ postcondition `b@ == map![1u32 => 10u32],` |

## Part 3 · `register`

Statement: with `old(self).wf()`, return `None` exactly when `name` is already a key of `auth@@`,
leaving the map unchanged; otherwise the map gains `name -> val`, and the result is a receipt at
the registry's id with `@ == (name, val)`. `wf` and the id hold at the end.

### A scan that proves absence

**R3 · the invariant "`x` is not among `v[0..i)`"**, `forall|j: int| 0 <= j < i ==> v[j] != x`,
changes the **goal list** after the loop: there it holds for the whole of `v`. In `register`
that is the fact R1 turns into "not a key". In `lookup` (and in `r3_position`) `x` is known to be
in `v`, so the code after the loop is unreachable: even `false` is known there, and any value of the
right type will do as the last line. A loop that finds what it looks for has no "not found" path.
The `requires` is known again after the loop, since `v` is not modified (M037: inside the loop it
would have to be restated). Placeholders: `v: &Vec<u32>`, `x: u32`, with `v@.contains(x)`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|j: int\| 0 <= j < i ==> v[j] != x,` | ✗ postcondition `v[i as int] == x,` · ✘ `old(v).view().index(i) == old(x)` |
| probe `assert(false);` | ✓ known |

### Inserting into the authority

**R4 · `b.insert(k, c)`** on a tracked `&mut` authority changes the **context**: afterwards
`b@ == old b@.insert(k, c)` with the same id, and the result is a plain points-to with
`@ == (k, c)` at that id. Its `requires`, a **goal** at the call, is that `k` is not a key yet:
`insert` never overwrites an existing key. (Changing a key's value takes that key's exclusive
points-to, through `update`; R5 is what gives that points-to up.) In the exercise the authority
sits in `self.auth`, behind `&mut self`: call it as `self.auth.borrow_mut().insert(name, val)` in
a `let tracked` line (W1).
Placeholders: `b: &mut GhostMapAuth<u32, u32>` (tracked), `k`, `c: u32`.

| Experiment | Verifier |
|---|---|
| off R4 `let tracked _pt = b.insert(k, c);` | ✗ postcondition `final(b)@ == old(b)@.insert(k, c),` · ✘ `(mut_ref_future(old(b))).view() =~= (mut_ref_current(old(b))).view().insert(old(k), old(c))` |
| probe `let tracked _again = b.insert(k, c);` | ✗ precondition `let tracked _again = b.insert(k, c);` |

### Persisting a points-to

**R5 · `pt.persist()`** changes the **context**: it consumes the points-to `pt` and returns a
persistent one `p` with the same id and `p@ == pt@`, so the same `key()` and `value()`. A
persistent points-to has no `update`, and the owning `pt` is gone, so the binding can never change
again. There is no step to toggle: without the call there is no plaque to return. Placeholders:
`b` as in R4, `p: GhostPersistentPointsTo<u32, u32>`.

| Experiment | Verifier |
|---|---|
| probe `assert(p.key() == k && p.value() == c);` | ✓ known |

### Worked combination

**W1 · R4 + R5 in exec code:** engrave a brick on a `Wall` held by `&mut`, through
`wall.book.borrow_mut()`, and hand back the plaque as `Tracked(pt.persist())`. W1 has no step:
each line is needed for the code to compile.

The exercise adds what W1 leaves out: the scan first (R3, with `self.wf()` restated in the
invariant), and after the insert two pushes so that `wf` holds again. Those pushes keep the old
names in `names@` only with `broadcast use vstd::seq_lib::group_seq_properties;` (M046).

## Part 4 · `lookup`

Statement: with `wf`, and a receipt `r` at the registry's id with `r.key() == name`, return
`r.value()`. There is no "not found" result: the receipt proves the name is registered.

### A persistent points-to agrees with its authority

**R6 · `p.agree(wall.book.borrow())`** in proof code changes the **context**: afterwards
`wall.book@@` has the key `p.key()`, mapped to `p.value()`. Its one `requires`, a goal at the
call, is `p.id() == wall.book@.id()`. `wall.book.borrow()` lends the authority inside the `Tracked`
field as `&GhostMapAuth`, for a struct you only have by `&`; `wall.book@` would be a spec copy,
which `agree` does not take. Placeholders: `wall: &Wall`, `p` (lent, as `Tracked<&..>`).

| Experiment | Verifier |
|---|---|
| probe `assert(wall.book@@.contains_key(p.key()));` | ✗ assertion `assert(wall.book@@.contains_key(p.key()));` |
| off R6 `proof { p.agree(wall.book.borrow()); }` | ✗ postcondition `wall.book@@.contains_key(p.key()),` · ✗ postcondition `wall.book@@[p.key()] == p.value(),` · ✘ `old(wall).book.view().dom().to_iset().contains(old(p).key())` |

### Worked combination

**W2 · R6 twice:** two plaques of one wall for the same brick carry the same code. Each `agree`
says that one plaque's code is the book's entry; together they give equality.

| Experiment | Verifier |
|---|---|
| off W2 `p.agree(wall.book.borrow());` | ✗ postcondition `p.value() == q.value(),` |
| off W2 `q.agree(wall.book.borrow());` | ✗ postcondition `p.value() == q.value(),` |

The exercise does R6 once, before the loop, then the scan of R3. Inside the loop the agree fact
is not known: restate `self.auth@@[name] == r.value()` and `self.wf()` in the invariant.

## Part 5 · `register_and_share`

Statement: like `register`, but on success return two receipts for the new binding, one to keep
and one to hand to someone else.

### Copying a persistent points-to

**R7 · `p.duplicate()`** on a lent persistent points-to changes the **context**: it returns a
second one with the same id and the same `@`, and `p` is still there. A tracked value is never
copied (`(t, t)` is E0382); a persistent one is copied by `duplicate`. In the exercise the receipt
comes back from `register` inside an `Option<Tracked<..>>`: match `Some(t) =>`, lend the value
inside with `t.borrow()` (as R6 does with a field), and duplicate that. Placeholders: `p` (lent),
`q` (the copy).

| Experiment | Verifier |
|---|---|
| probe `assert(q.key() == p.key() && q.value() == p.value());` | ✓ known |

## Traps

- **`wf` needs both directions.** "Every entry is in the map" lets `lookup` read values; only
  "every key is in `names`" lets `register` conclude a name is free (R1). Without it, `insert`'s
  precondition fails.
- **Triggers in your own `wf`.** Without `#[trigger]` on `self.auth@@.contains_key(k)`, Verus picks
  `self.names@.contains(k)`, and the clause never fires: the same errors as leaving it out.
- **Loops forget.** `self.wf()` and the agree fact must be restated in each loop invariant (M037).
  After the loop they are known again, which is why `lookup`'s final `0` verifies.
- **`@` is a spec copy.** `self.auth@.insert(..)` is a mode error, and `agree` cannot take
  `self.auth@`. Use `self.auth.borrow_mut()` to change the authority and `self.auth.borrow()` to
  lend it.
- **Behind `&` or `&mut`, the authority cannot be moved out.** `let Tracked(a) = self.auth;` is
  E0507, and rustc's suggested `&self.auth` is E0507 again: a `Tracked(a)` pattern always moves.
- **`Tracked(..)` is not a match pattern.** `Some(Tracked(t)) =>` is E0532; write `Some(t) =>`.
- **`dummy()` type-checks but proves nothing.** The stub's `GhostMapAuth::dummy()` has the right
  type; only `GhostMapAuth::new(Map::empty())` gives an empty map (R2).
- **Receipts are frozen.** There is no way to change a persisted binding: `register` on a taken
  name must return `None`, and the given `first_claim_wins` checks exactly that.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| say every key of a map `m` is in a list `s` | `forall\|k: u64\| #[trigger] m.contains_key(k) ==> s.contains(k)` | R1 |
| a new authority over the empty map | `let tracked (a, _all) = GhostMapAuth::<u64, u64>::new(Map::empty());` | R2 |
| wrap it into the struct | `Registry { …, auth: Tracked(a) }` | R2 |
| prove a value is absent from a Vec | `for i in 0..v.len() invariant forall\|j: int\| 0 <= j < i ==> v[j] != x` | R3 |
| a search that cannot miss | the same invariant, `return` inside, any value after the loop | R3 |
| bind a new key in an authority behind `&mut self` | `let tracked pt = self.auth.borrow_mut().insert(k, v);` | R4, W1 |
| make it a receipt | `pt.persist()` | R5 |
| return it | `Some(Tracked(pt.persist()))` | R5, W1 |
| learn a receipt's binding from the authority | `proof { r.agree(self.auth.borrow()); }` | R6 |
| copy a receipt held as `t: Tracked<..>` | `let tracked u = t.borrow().duplicate();` | R7 |
| push/contains facts for Seq | `broadcast use vstd::seq_lib::group_seq_properties;` (file level) | M046 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
