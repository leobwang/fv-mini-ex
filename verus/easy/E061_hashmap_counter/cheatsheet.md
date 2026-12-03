# E061 · HashMap counter: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old(m)` /
`final(m)` (E055, E057), `Option` with `match` (E020), and the spec `Map`: `map![..]`,
`contains_key`, `m[k]`, `insert` (E022). **New here:** the executable
`std::collections::HashMap` and the specs vstd gives it through its view `m@`: `HashMap::new`,
`insert` and `get`, plus `contains_key` and `remove` in Part W.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E061` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the view `m@` at the return is not the Map the `ensures` asks for | the missing `insert` (R1), or the right value in it |
| assertion failed | the asserted fact is not known there | the call that would supply it; outside a `match` on `m.get(&k)` neither arm's facts are known (R2) |
| precondition not satisfied, `failed precondition` pointing into `std_specs/core.rs` | `m[&k]` on a HashMap: its index precondition cannot be proved at this pin, even when `k` is known to be present | read with `m.get(&k)` (R2) |
| possible arithmetic underflow/overflow | an exec `+` may leave `u64`; in the exercise, `*v + 1` | the `requires` bounds the stored count: use it in the `Some` arm, where `*v == m@[k]` is known |
| `… is not supported` (e.g. `copied`) | vstd has no spec for that std function at this pin | write `*v` in a `match` arm instead |

A failed postcondition about a whole Map shows no ✔/✘ tree. Instead, `note: diagnostics via
expansion` repeats the clause as the verifier sees it, followed by `datatype is opaque here`. In
the exercise it reads `(mut_ref_future(old(m))).view() =~= (mut_ref_current(old(m))).view().insert(old(k), if … .dom().to_iset().contains(old(k)) { clip(u64, … .index(old(k)) + 1) } else { 1 })`.
Read `mut_ref_future(old(m))` as `final(m)`, `mut_ref_current(old(m))` as `old(m)`, `.view()` as
`@`, `.dom().to_iset().contains(k)` as `contains_key(k)`, `.index(k)` as `[k]`, `clip(u64, e)` as
`e as u64`, and `old(k)` as the parameter `k`. "Opaque" only says the verifier did not look inside
the Maps; it is not a separate error.

---

## Part 1 · `bump`

Statement: in the counts table `m: &mut HashMap<u64, u64>`, add one to the count of key `k`,
treating an absent key as count 0: `final(m)@` is `old(m)@` with `k` mapped to the old count plus
one, or to 1 if `k` was absent. The `requires` says a present count is below `u64::MAX`.

### The view and insert

**R1 · `HashMap::new()`, `m.insert(k, v)` and the view `m@`** change the **context**. `m@` is a
spec `Map<K, V>` (E022) holding exactly the map's entries; the hashing itself never appears in a
spec. After `let mut m = HashMap::new();`, `m@` is the empty Map. After `m.insert(k, v);`, `m@` is
the old `m@.insert(k, v)`: `k` maps to `v`, an old value for `k` is replaced, and every other key
is unchanged. Placeholders: a stock table `m: HashMap<u64, u32>` (item number to items in stock).

| Experiment | Verifier |
|---|---|
| probe `assert(m@ == Map::<u64, u32>::empty());` | ✓ known |
| probe `assert(m@.contains_key(9));` | ✗ unknown |
| off R1 `m.insert(9, 5);` | ✗ postcondition `m@ == map![7u64 => 1u32, 9u64 => 5u32],` |
| probe `assert(m@[7] == 3 && m@[9] == 5);` | ✓ known |
| off R1 `m.insert(7, 1);` | ✗ postcondition `m@ == map![7u64 => 1u32, 9u64 => 5u32],` |
| probe `assert(m@.len() == 2);` | ✓ known |

The second probe sits above `m.insert(9, 5)`, so key 9 is not there yet. The last row shows the
overwrite: without `m.insert(7, 1)`, key 7 still maps to 3.

### Reading with get

**R2 · `m.get(&k)`** changes the **context** of each arm of a `match` on its result. It returns an
`Option<&V>`: `Some(v)` exactly when `m@.contains_key(k)`, and then `v` is a reference to the
stored value, `*v == m@[k]`; `None` exactly when `k` is absent. Before the `match`, neither case
is known. Indexing `m[&k]` compiles, but its precondition cannot be proved at this pin, so `get` is
the way to read. Placeholders: the stock table `m`, a key `k`, a default `d: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(m@.contains_key(k));` | ✗ unknown |
| probe `assert(m@.contains_key(k) && *v == m@[k]);` | ✓ known |
| off R2 `r = *v;` | ✗ postcondition `r == if m@.contains_key(k) { m@[k] } else { d },` |
| probe `let bad: u32 = m[&k];` | ✗ precondition `let bad: u32 = m[&k];` |
| probe `assert(!m@.contains_key(k));` | ✓ known |

The first probe sits above the `match`; the second and the `m[&k]` probe sit in the `Some(v)`
arm, the last in the `None` arm.

### Worked combinations

**W1 · R1 + `m.contains_key(&k)`:** add an item with stock `n` only if it is not listed yet.
`m.contains_key(&k)` returns a `bool` equal to `m@.contains_key(k)`, so an `if` on it splits the
two cases like the `match` in R2.

| Experiment | Verifier |
|---|---|
| off W1 `m.insert(k, n);` | ✗ postcondition `final(m)@ == if old(m)@.contains_key(k) { old(m)@ } else { old(m)@.insert(k, n) },` |

**W2 · R1 + `m.remove(&k)`:** move the stock listed under item `a` to item `b`. `m.remove(&k)`
makes `m@` the old `m@.remove(k)` and returns the removed value: `Some(old m@[k])` if `k` was
present, else `None`. Unlike `get`, it returns the value itself, not a reference.

| Experiment | Verifier |
|---|---|
| off W2 `m.insert(b, n);` | ✗ postcondition `final(m)@ == if old(m)@.contains_key(a) { old(m)@.remove(a).insert(b, old(m)@[a]) } else { old(m)@ },` |

The exercise needs only R2 then R1: one `match` on `m.get(&k)` for the new count, one `insert`.

## Traps

- **`get` returns a reference.** In the `Some(v)` arm `v: &u64`; write `*v + 1` (R2). `copied()`
  on the result is not supported at this pin.
- **Read with `get`, not `m[&k]`** (R2). Indexing compiles, but its precondition fails even where
  `k` is known to be present.
- **`*v + 1` has an overflow check.** The `requires` bounds `old(m)@[k]`, and in the `Some(v)` arm
  `*v == m@[k]` connects the two, so nothing more is needed. In the `None` arm the count is the
  literal 1.
- **`insert` replaces.** `m.insert(k, c)` overwrites the old count, so there is no need to `remove`
  first (R1).
- **The entry API is banned here** (`BANNED: entry`). `*m.entry(k).or_insert(0) += 1;` also
  verifies at this pin, in one line; it is banned so the exercise practises `get` and `insert`,
  the pair later problems need. `*m.get(&k).unwrap_or(&0) + 1` before an `insert` also verifies.
- **No `broadcast use` is needed.** With `u64` keys, vstd's default lemmas already give `get`,
  `insert`, `remove` and `contains_key` their view specs; `assume(obeys_key_model::<K>())` is
  neither needed nor allowed (`--no-cheating`).
- **`vstd::hash_map::HashMapWithView`** is vstd's own wrapper with the same view `m@` and the same
  `new`/`insert`/`get` specs. This exercise uses the std type.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an empty map (`m@ == Map::empty()`) | `let mut m: HashMap<u64, u32> = HashMap::new();` | R1 |
| set `k` to `v` (`m@` becomes `m@.insert(k, v)`) | `m.insert(k, v);` | R1 |
| read `k`, with both cases | `match m.get(&k) { Some(v) => … *v …, None => … }` | R2 |
| test for a key (`== m@.contains_key(k)`) | `m.contains_key(&k)` | W1 |
| delete `k`, getting its value (`m@` becomes `m@.remove(k)`) | `match m.remove(&k) { Some(x) => …, None => … }` | W2 |
| the one-line counter idiom (banned in this exercise) | `*m.entry(k).or_insert(0) += 1;` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
