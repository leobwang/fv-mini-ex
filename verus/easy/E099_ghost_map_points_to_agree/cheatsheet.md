# E099 · A points-to agrees with its authority: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn` with `requires`/`ensures`, `tracked` parameters (proof-only
values that cannot be copied), spec `Map` with `m.contains_key(k)`, `m[k]` and `map![k => v]`
literals. **New here:** the ghost map resource of `vstd::resource::map`: the authority
`GhostMapAuth<K, V>`, the points-to `GhostPointsTo<K, V>`, their ids, and the lemma `agree` that
links them.

**The model.** A ghost map resource is a map that exists only for the verifier, split into tracked
pieces that different owners can hold. Import the two types by name:
`use vstd::resource::map::{GhostMapAuth, GhostPointsTo};` (`vstd::resource::impls`, where they are
defined, is private).

| Spec | Meaning |
|---|---|
| `auth@` for `auth: GhostMapAuth<K, V>` | the whole map, a `Map<K, V>`: the **authority** knows every entry |
| `pt.key()`, `pt.value()` for `pt: GhostPointsTo<K, V>` | one entry, owned by whoever holds `pt`: `pt.key()` maps to `pt.value()` |
| `auth.id()`, `pt.id()` | a `vstd::resource::Loc`: which map instance the piece belongs to |

A points-to cannot be copied or built from nothing, so holding one is a guarantee about the entry.
But the verifier does not connect `pt` to `auth@` by itself: to it they are two unrelated values
until a lemma says otherwise. That lemma is `pt.agree(auth)`. Both pieces come from
`GhostMapAuth::new(m)`, which returns the authority and a `GhostSubmap` for all of `m`, with the
same id; later problems split points-to's off it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E099` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on a clause about `auth@` and `pt.key()`/`pt.value()` | the verifier does not know that the entry is in the authority's map | call `pt.agree(auth);` (R1) |
| precondition not satisfied at `pt.agree(auth)` (and into `resource/impls/map.rs`), with `pt.id() == auth.id()` and "datatype is opaque here" in the tree | the points-to is not known to belong to this authority's map | a `requires` with the id equality (R2), or the authority it does belong to |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met (at `auth@[..]`) | `m[k]` is used where `m.contains_key(k)` is not known. Information beside a real error | the `contains_key` fact (R1) |

In the trees `auth@.contains_key(k)` is printed as `auth.view().dom().to_iset().contains(k)` (with
"function is uninterpreted" under it), `auth@[k]` as `auth.view().index(k)`, and a parameter `x` as
`old(x)`.

---

## Part 1 · `read_through`

Statement: given an authority `auth` and a points-to `pt` of the same map (`pt.id() == auth.id()`),
prove that `auth@` has the key `pt.key()` and that it maps to `pt.value()`.

**R1 · `p.agree(a);`** changes the **context**. `agree` is a proof fn of `GhostPointsTo` that takes
the authority (by reference). It adds one goal, `p.id() == a.id()` (R2). Afterwards
`a@.contains_key(p.key())` and `a@[p.key()] == p.value()` are known. Before the call nothing ties
`p` to `a@`. Placeholders: `a: &GhostMapAuth<nat, int>` whose values are all positive,
`p: &GhostPointsTo<nat, int>`.

| Experiment | Verifier |
|---|---|
| probe `assert(a@.contains_key(p.key()));` | ✗ unknown |
| off R1 `p.agree(a);` | ✗ postcondition `p.value() > 0` |

The probe sits before the call: the entry is not known to be in the map until `agree` says so.

**R2 · `p.id() == a.id()`** in `requires` changes the **context**: it says that `p` is an entry of
`a`'s map and not of another one. `agree`'s only `requires` is this equality, so it is the goal R1
adds. With two authorities `a` and `b`, the id picks the one `p` agrees with. Placeholders: `a`,
`b: &GhostMapAuth<nat, int>`, `p` with `p.id() == b.id()`.

| Experiment | Verifier |
|---|---|
| off R2 `p.id() == b.id(),` | ✗ precondition `p.agree(b);` |
| probe `p.agree(a);` | ✗ precondition `p.agree(a);` |

The probe asks `p` to agree with the other authority: nothing says `p` belongs to `a`'s map, and in
general it does not.

### Worked combination

**W1 · R2 + R1:** a table whose whole map is known, `a@ == map![3nat => 7int]`. After `agree`, the
entry's key is in a one-key map, so it is 3, and its value is the value at 3.

| Experiment | Verifier |
|---|---|
| off W1 `p.agree(a);` | ✗ postcondition `p.key() == 3` · ✗ postcondition `p.value() == 7` · ✘ `old(p).key() == 3` · ✘ `old(p).value() == 7` |

The exercise is the general form: the `ensures` of `agree` itself, for any map.

## Traps

- **Holding both pieces is not enough.** Even with `pt.id() == auth.id()` known, `auth@` says
  nothing about `pt` until `pt.agree(auth)` is called (R1).
- **The id is the link, not the key.** A points-to agrees only with the authority whose `id()` it
  shares (R2). Ids are `Loc`s, not integers.
- **`agree` takes the authority by reference.** In `read_through`, `auth` is already a
  `&GhostMapAuth`, so pass it as it is; an owned `tracked auth: GhostMapAuth<..>` is passed as
  `&auth`.
- **Import by name.** `use vstd::resource::map::{GhostMapAuth, GhostPointsTo};`. The defining
  module `vstd::resource::impls` is private.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| import the ghost map pieces | `use vstd::resource::map::{GhostMapAuth, GhostPointsTo};` | |
| the whole map of an authority | `auth@` (a `Map<K, V>`) | |
| the entry a points-to owns | `pt.key()`, `pt.value()` | |
| "this points-to belongs to this authority" | `pt.id() == auth.id()` | R2 |
| learn that the entry is in the map | `pt.agree(auth);` (needs the ids equal) | R1 |
| facts it gives | `auth@.contains_key(pt.key())`, `auth@[pt.key()] == pt.value()` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
