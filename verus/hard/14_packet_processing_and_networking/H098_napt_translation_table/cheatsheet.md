# H098 · NAPT translation table: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and **W1**
is **w1_space**. Toggle its step, save, and watch the same errors appear. Generic annotations are
in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, structs,
`Vec` and `v@`, `Seq` and `Map`, `spec fn`, `proof fn`, `proof { }` blocks,
`assert forall … implies … by { }`, `&mut self` with `old(self)`/`final(self)`;
`use_type_invariant(self)` and `use_type_invariant(&*self)` (E089); a literal checked against
`inv` (E090); a scan with a not-found invariant (M173, M176). **New here:** writing the type
invariant of a table yourself, from what the methods need; taking a `Vec` out of a type-invariant
struct to push to it (swap and rebuild); a `Map` view of a `Vec` as a fold over `drop_last`, with
induction lemmas over it; an `exists` from a recursive call; `Map::len` and fresh inserts;
injectivity both ways (one port per endpoint, one endpoint per port).

**The domain.** NAPT (RFC 3022, Network Address Port Translation) is what a home router does: many
internal endpoints (address, port) share one public address, told apart by the external port.
`outbound` runs on the first packet of a flow and on every later one; `inbound` runs on each reply.
Endpoint-independent mapping (RFC 4787) means the same internal endpoint always gets the same
external port, which is the first `ensures` of `outbound`. The safety property is the reverse
direction: no external port belongs to two endpoints, or a reply could be delivered to the wrong
host. Ports 0..1023 are reserved, so ports come from `[1024, 65536)`: 64512 of them.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H098` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | a lemma call or an `assert` that supplies the missing fact; in a method, often `use_type_invariant` first (R2) |
| assertion failed (on an `assert forall`) | for an arbitrary bound variable, the block did not prove the body | the missing step inside the block: an index match (R4) or a trigger term (R5) |
| precondition not satisfied (on a lemma call) | the lemma's `requires` (here `keys_distinct`) is not known | `use_type_invariant` before the call (R2), or a conjunct of `inv` that gives it (R1) |
| constructed value may fail to meet its declared type invariant | a struct literal, also `*self = Napt { .. }`, whose fields are not known to satisfy `inv`; the ✘ marks the conjunct | facts about the new fields before the literal (R1, R8) |
| this function call takes a &mut ref of a field of a datatype with a user-defined type invariant; thus, this function should be marked no_unwind | `self.entries.push(e)` on a struct with a type invariant; Verus stops before verifying | swap the struct out and rebuild it (R8) |
| possible arithmetic underflow/overflow | an exec `+ -` may leave its type's range (`next + 1` without the cap) | a conjunct of `inv` that bounds it |
| note: recommendation not met: value may be out of range of the target type | beside a real error: `self.next as u16` when `next < 65536` is not known; the cast is then unknown, not an error | the cap in `inv` plus the `next == 65536` test |
| note: function body check: not all errors may have been reported | more errors may follow once these are fixed | fix the listed ones and run again |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`,
`m.contains_key(k)` as `m.dom().to_iset().contains(k)`, `m[k]` as `m.index(k)`, `old(self)` of a
`&mut self` method as `mut_ref_current(old(self))` and `final(self)` as
`mut_ref_future(old(self))`. In a literal's tree `tmp%` is the new value. In a `proof fn`, `old(s)`
is just the parameter `s`. An `==` between sequences, maps or tuples may print as `=~=`.

---

## Part 1 · `inv`

Statement: the type invariant of `Napt`, yours to write. Nothing in the spec mentions it: every
`ensures` is about `n@`. It must hold for `new`'s literal (Part 6) and for `outbound`'s rebuild
(Part 7), and it is all that `outbound` and `inbound` know about the fields. The SKELETON gives
the role of each conjunct; start with `true` and add one for each fact a method cannot prove.
A per-entry lower bound `1024 <= ext_port` is not needed: the count conjunct already keeps `next`
at 1024 or above, and every port handed out is a past value of `next`. Adding it is harmless; only
the "without the count" checkpoint of `outbound` changes (Part 7). Spec `+`, `==` and `<` compute
over `int`, so `entries.len()` (a `usize`), `next` (a `u32`) and `ext_port` (a `u16`) mix in
`inv` without `as int`; writing the casts also verifies.

### Writing and using the invariant

**R1 · `#[verifier::type_invariant] spec fn inv(self) -> bool`** changes the **goal list**: every
struct literal adds the goal "`inv` holds of the new value". In exchange each conjunct is a fact
any method can ask for (R2). Placeholders: `Garage` with `cars: Vec<u64>` and `free: u32`; `inv`
says the cars and the free spaces add up to 100, and no plate is parked twice.

| Experiment | Verifier |
|---|---|
| off R1 `&&& self.cars.len() + self.free == 100` | ✗ postcondition `r == (self.cars.len() == 100),` · ✘ `spec_vec_len(old(self).cars) == 100` |
| probe `let bad = Garage { cars: Vec::new(), free: 99 };` | ✗ unknown: constructed value may fail to meet its declared type invariant, ✘ on the count conjunct |

**R2 · `proof { use_type_invariant(self); }`** changes the **context**: `inv` of `self` is known
from there on. Before it nothing about the fields is known, not even for a `&self` that could only
have been built by a literal. For `&mut self` write `use_type_invariant(&*self)`.
Placeholders: `r2_is_full`, which answers from `free` alone.

| Experiment | Verifier |
|---|---|
| probe `assert(self.cars.len() + self.free == 100);` | ✗ unknown |
| off R2 `proof { use_type_invariant(self); }` | ✗ postcondition `r == (self.cars.len() == 100),` · ✘ `spec_vec_len(old(self).cars) == 100` |

The two off rows are the same error: a conjunct that is missing and a conjunct that was never asked
for look alike from inside a method.

## Part 2 · `lemma_table_push`

Statement: `table(s.push(e))` is `table(s)` with `e`'s endpoint mapped to `e.ext_port`, whether or
not the endpoint was there before (the newest entry wins).

### One step of the fold

**R3 · `assert(s.push(x).drop_last() =~= s);`** changes the **context**. A recursive spec fn unfolds
one level by itself, so `prices(s.push(x))` becomes `prices(s.push(x).drop_last())` with the last
line inserted. The verifier does not see that `s.push(x).drop_last()` is `s` until `=~=` makes it
compare them element by element. Placeholders: `prices(s)`, a price list `Seq<(u8, u64)>` read as a
`Map<u8, u64>`, a later line for the same item overriding an earlier one.

| Experiment | Verifier |
|---|---|
| off R3 `assert(s.push(x).drop_last() =~= s);` | ✗ postcondition `prices(s.push(x)) == prices(s).insert(x.0, x.1),` |

## Part 3 · `lemma_table_entries`

Statement: with one entry per endpoint (`keys_distinct(s)`), (1) every entry's endpoint is a key of
`table(s)`, with that entry's `ext_port` as its value, and (2) every key of `table(s)` is some
entry's endpoint. Without `keys_distinct`, (1) is false: an older entry's port was overridden.

### Induction over `drop_last`

**R4 · the recursive call on `t = s.drop_last()`, then `assert(t[i] == s[i]);`** change the
**context**. The call gives the statement for `t` (the induction hypothesis). Its facts are about
`t[i]`, and an entry of `t` is matched with the same entry of `s` only when a term asks for it. So
inside the `assert forall`, for `i` below `t.len()`, assert that they are equal. The last entry of
`s` needs neither: it is the key inserted last. The call's `requires`, `keys_distinct(t)`, follows
from `keys_distinct(s)` with no extra step. Placeholders: `prices`, and the fact "every line's
item is a key".

| Experiment | Verifier |
|---|---|
| off R4 `r4_listed(t);` | ✗ assertion `assert forall\|i: int\| 0 <= i < s.len() implies prices(s).contains_key((#[trigger] s[i]).0) by {` |
| off R4 `assert(t[i] == s[i]);` | ✗ assertion `assert forall\|i: int\| 0 <= i < s.len() implies prices(s).contains_key((#[trigger] s[i]).0) by {` |

For the value half of (1), the case `i < t.len()` also needs `s[i]`'s endpoint to differ from the
last entry's, or the insert would have overwritten it: that is `keys_distinct` at `i` and
`s.len() - 1`, which fires by itself once `s[i]` is mentioned.

### An `exists` from the recursive call

**R5 · `assert(prices(t).contains_key(k));`** changes the **context**. The recursive call promises,
for every `k` with `prices(t).contains_key(k)`, an index of `t` with item `k`. That `forall` fires
only where its trigger term `prices(t).contains_key(k)` appears. For a `k` other than the last
line's item, the bigger Map's `contains_key(k)` means the smaller one has it too, but the verifier
does not derive that term until you assert it. Once it fires, the index found in `t` is an index of
`s` as well, and the `exists` goal needs no `choose`. Placeholders: `prices`, and the fact "every
key comes from some line".

| Experiment | Verifier |
|---|---|
| off R5 `assert(prices(t).contains_key(k));` | ✗ assertion `assert forall\|k: u8\| #[trigger] prices(s).contains_key(k) implies exists\|i: int\| 0 <= i < s.len() && s[i].0 == k by {` |

In the exercise the same experiments point at the clause line of each `assert forall` (the first
one's `table(s).contains_key(…)` line, the second one's `exists` line), because those clauses are
written on their own lines there.

## Part 4 · `lemma_table_len`

Statement: with one entry per endpoint, `table(s)` has exactly `s.len()` keys. `outbound` needs it
for `old(self)@.len() == 64512`.

### Counting the keys of a Map

**R6 · the recursive call, for `m.len()`** changes the **context**. `m.len()` is the number of keys.
An insert adds at most one key and exactly one when the key is fresh, and both facts are known
without help (the probe). So the recursive call alone gives "at most one key per line". "Exactly
one key per line" also needs the last line's key to be fresh in the shorter Map: a fact about all
of the shorter Seq's entries, which is what Part 3's second clause gives. Placeholders: `prices`,
the bound `prices(s).len() <= s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(!prices(s.drop_last()).contains_key(s.last().0) ==> prices(s).len() == prices(s.drop_last()).len() + 1);` | ✓ known |
| off R6 `r6_count(s.drop_last());` | ✗ postcondition `prices(s).len() <= s.len(),` |

## Part 5 · `find_int` and `find_ext`

Statement: the position of the entry with endpoint `(a, p)` (or with external port `e`), or `None`
when no entry has it.

### Scanning with a not-found invariant

**R7 · `invariant forall|j: int| 0 <= j < i ==> …doesn't match…`** changes the **goal list**: it is
kept by each pass of the body (the body returns on a match, so a pass that continues adds one more
non-match), and after the loop, with `i` at the length, it is the `None` ensures.
Placeholders: `r7_find`, a plate in the garage.

| Experiment | Verifier |
|---|---|
| off R7 `forall\|j: int\| 0 <= j < i ==> self.cars[j] != plate,` | ✗ postcondition `r is None ==> forall\|i: int\| 0 <= i < self.cars.len() ==> self.cars[i] != plate,` · ✘ `!(old(self).cars.view().index(i) == old(plate))` |

## Part 6 · `new`

Statement: a new box maps nothing. One literal; it adds the goal `inv` of its fields (R1), so its
counter must start where your `inv` says: no entries, first port 1024. The table of an empty Seq is
`Map::empty()` without help. The stub's `next: 0` fails your `inv` with "constructed value may fail
to meet its declared type invariant".

## Part 7 · `outbound`

Statement: see the GOAL. Three cases: the endpoint is mapped (return its port, change nothing); it
is new and a port is left (allocate `next`, push, count up); it is new and the ports are exhausted
(`None`).

### Taking the Vec out to push

**R8 · swap and rebuild** changes the **goal list**. `self.cars.push(x)` is refused on a struct with
a type invariant (the probe): `push` could panic halfway and leave `inv` broken, so Verus passes a
`&mut` to a field of such a struct only to a callee marked `no_unwind`, and `Vec::push` is not one.
Swap the whole struct with a valid placeholder (`std::mem::swap(self, &mut tmp)`), destructure the
old value into locals (`let Garage { mut cars, free } = tmp;`), change them, and put one literal back
(`*self = Garage { … };`). That literal adds the goal `inv` of the new fields, checked once, after
both fields have changed. Without the rebuild, `self` keeps the placeholder.
Placeholders: `r8_park`, park one more car.

| Experiment | Verifier |
|---|---|
| probe `self.cars.push(plate);` | ✗ unknown: this function call takes a &mut ref of a field of a datatype with a user-defined type invariant (Verus stops before verifying) |
| off R8 `*self = Garage { cars, free: free - 1 };` | ✗ postcondition `final(self).cars@ == old(self).cars@.push(plate),` |

Ask for `inv` before the swap: afterwards `self` is the placeholder, and `inv` of the placeholder
says nothing about the locals. In `r8_park`, moving `use_type_invariant(&*self)` below the swap
gives "constructed value may fail to meet its declared type invariant" on the rebuild, ✘ on both
conjuncts. In the exercise the placeholder is `Napt::new()`, which meets `inv` by its own literal.

If your `inv` also has the optional lower bound `1024 <= ext_port`, dropping the count conjunct
gives two errors instead of one: "postcondition not satisfied" with no ✘ tree, and "constructed
value may fail to meet its declared type invariant" on the rebuild, ✘ on the lower bound (the new
port `next` is no longer known to be 1024 or above).

In the exercise, dropping `use_type_invariant(&*self)` gives more errors than R2's off row: the
postcondition, and "precondition not satisfied" on the `lemma_table_entries` and `lemma_table_len`
calls, whose `requires` is the `keys_distinct` conjunct (`lemma_table_push` has no `requires`).

## Part 8 · `inbound`

Statement: `Some(k)` exactly when endpoint `k` is mapped to `e`. Both directions of the `<==>`
matter: "the found endpoint is mapped to `e`" is the scan plus Part 3; "no other endpoint is" is
injectivity.

### Worked combination

**W1 · R2 + R7:** the space of a plate, as an exact answer: `r == Some(i)` exactly when space `i`
holds the plate. The scan gives "the found space holds it". "No other space holds it" comes only
from `inv`'s no-plate-twice conjunct, so the step asks for `inv`.

| Experiment | Verifier |
|---|---|
| off W1 `proof { use_type_invariant(self); }` | ✗ postcondition `forall\|i: usize\| r == Some(i) <==> (i < self.cars.len() && self.cars[i as int] == plate),` · ✘ `r == Some(i)` |

In the exercise the same role is played by the distinct-ports conjunct of `inv`: without it, only
`inbound` fails, with "postcondition not satisfied". With it, no `assert forall` is needed: the
conjunct fires on the two indices by itself.

## Traps

- **`self.entries.push(e)` does not compile under a type invariant** (R8). Swap the struct out,
  push to the local, rebuild.
- **The rebuild checks all of `inv` at once.** The new endpoint must be absent (find_int's `None`
  plus `keys_distinct`), `next` must be above every allocated port (so it is fresh), and the count
  must grow with `next`.
- **Ask for `inv` before anything changes.** The `ensures` speak of `old(self)@`; the lemma calls
  about `old(self)`'s entries need `keys_distinct`, which only `use_type_invariant` gives (R2).
- **`next` is a `u32`, not a `u16`:** it reaches 65536, one past the last port. `next as u16` is
  exact only when `next < 65536`, so test `next == 65536` first; `next + 1` needs the cap in `inv`.
- **The `None` case needs the count.** "next == 65536" says nothing about how many keys the Map has
  unless `inv` ties `entries.len()` to `next` and Part 4 ties `table`'s size to `entries.len()`.
- **The boundary is part of the spec:** `1024 <= e`, `next <= 65536`, `len() == 64512`
  (`65536 - 1024`). The stub's `next: 0` would hand out reserved ports.
- **The newest entry wins.** Without one entry per endpoint, an older entry's `ext_port` is not the
  table's value, and the Map has fewer keys than the Vec has entries.
- **`drop_last`'s entries are not `s`'s entries until asked** (R4), and a recursive call's
  `exists` needs its trigger term (R5).
- **A passing probe `assert` stays a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a struct whose fields keep a fact | `#[verifier::type_invariant] spec fn inv(self) -> bool { &&& … }` | R1 |
| use that fact in a method | `proof { use_type_invariant(self); }` (or `(&*self)` for `&mut self`) | R2 |
| unfold a drop_last fold on `s.push(x)` | `assert(s.push(x).drop_last() =~= s);` | R3 |
| induction over `drop_last` | `if s.len() > 0 { let t = s.drop_last(); lemma(t); … }` with `decreases s.len()` | R4 |
| match `t`'s entry with `s`'s | `if i < t.len() { assert(t[i] == s[i]); }` | R4 |
| fire a recursive call's `forall k. P(k) ==> exists …` | `if k != last key { assert(P_on_t(k)); }` | R5 |
| `m.insert(k, v).len() == m.len() + 1` | known when `!m.contains_key(k)` | R6 |
| scan with early return | `while i < v.len() invariant i <= v.len(), forall\|j: int\| 0 <= j < i ==> !match(v[j]) decreases v.len() - i` | R7 |
| push to a Vec field under a type invariant | `let mut tmp = S::new(); std::mem::swap(self, &mut tmp); let S { mut v, n } = tmp; v.push(x); *self = S { v, n: n + 1 };` | R8 |
| a unique reverse answer | an `inv` conjunct "no two entries share the value", asked for with `use_type_invariant` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
