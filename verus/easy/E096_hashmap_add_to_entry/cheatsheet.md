# E096 · Add to a HashMap entry: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old(m)` /
`final(m)` (E055, E057), the spec `Map`: `contains_key`, `dom`, `m[k]`, `insert` (E022), and
`std::collections::HashMap` with its view `m@`, `get` and `insert` (E061). **New here:** the entry
API, `m.entry(k).or_insert(v0)`, which returns a mutable reference `&mut V` into the map, and
writing through that reference with `*r = e`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E096` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the view `m@` at the return is not the Map the `ensures` asks for | write the new value through the reference (R3), or use the right default in `or_insert` (R1) |
| assertion failed | the asserted fact is not known there | in R2, only the two implications about `*r` are known, not either case alone |
| possible arithmetic underflow/overflow, tree `(mut_ref_current(r)) * 2 < 4294967296 ✘` | an exec `+`/`*` on `*r` may leave the type's range | a `requires` bounding the stored value (R4); the default covers the absent key |
| error[E0502]: cannot borrow `(Verus spec m)` as immutable because it is also borrowed as mutable | an `assert` mentions `m` while the reference `r` from `m.entry(k)` is still used later | move the `assert` after the last use of `r` (R3) |
| `banned for this problem: get` (from `./check`) | the exercise forbids reading with `get` or `remove` | read through the entry API (R2) |

In the trees Verus writes `*r` as `mut_ref_current(r)`. A failed postcondition about a whole Map
shows no ✔/✘ tree: `note: diagnostics via expansion` repeats the clause, followed by `datatype is
opaque here`. Read `mut_ref_future(old(m))` as `final(m)`, `mut_ref_current(old(m))` as `old(m)`,
`.view()` as `@`, `.dom().to_iset().contains(k)` as `dom().contains(k)`, `.index(k)` as `[k]`,
`clip(u64, e)` as `e as u64`, and `old(k)` as the parameter `k`.

---

## Part 1 · `add_to`

Statement: in `m: &mut HashMap<u64, u64>`, add `d` to the value under the key `k`, treating an
absent key as 0: `final(m)@` is `old(m)@` with `k` mapped to the old value plus `d`, or to `d` if
`k` was absent. The `requires` says a present value plus `d` fits in `u64`. Reading with `get` or
`remove` is banned, so the read and the write both go through one entry.

### Reaching the entry

**R1 · `m.entry(k).or_insert(v0);`** changes the **context**: afterwards `k` is in `m@`. If `k` was
absent it was added with the value `v0`; if it was present its value is unchanged. `m@.dom()` is
the Map's key set, so `m@.dom().contains(k)` is the same fact as `m@.contains_key(k)` (E061 used
the second form, the exercise's spec the first). Placeholders: a points table
`m: HashMap<u64, u32>` (player number to points), new players join with 100.

| Experiment | Verifier |
|---|---|
| probe `assert(old(m)@.dom().contains(k) == old(m)@.contains_key(k));` | ✓ known |
| probe `assert(old(m)@.dom().contains(k));` | ✗ unknown |
| off R1 `m.entry(k).or_insert(100);` | ✗ postcondition `final(m)@ == if old(m)@.dom().contains(k) { old(m)@ } else { old(m)@.insert(k, 100) },` |
| probe `assert(m@.dom().contains(k));` | ✓ known |
| probe `assert(m@[k] == 100);` | ✗ unknown |

The first two probes sit above the call, the last two below it. `m@[k] == 100` is unknown because
a player who was already present keeps their points.

**R2 · `let r = m.entry(k).or_insert(v0);`** changes the **context**: `r` is a mutable reference
`&mut u32` to `k`'s value inside the map, and `*r` reads it. `*r == old(m)@[k]` when `k` was
present, and `*r == v0` when it was absent. Neither case is known on its own, only the two
implications. Placeholders: the points table `m`, a key `k`, the result `n: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(*r == 100);` | ✗ unknown |
| probe `assert(old(m)@.dom().contains(k) ==> *r == old(m)@[k]);` | ✓ known |
| off R2 `n = *r;` | ✗ postcondition `n == if old(m)@.dom().contains(k) { old(m)@[k] } else { 100 },` |

### Writing through the reference

**R3 · `*r = e;`** changes the **context**: it writes `e` into the map's slot for `k`. Once `r` is
no longer used, the verifier knows `m@ == old(m)@.insert(k, e)`, whatever `k` held before. (vstd
specifies `entry` with a *prophecy*: `final(m)@` is `old(m)@` with `k` mapped to the value the
reference holds when it is last used.) Copying the value out, `let mut c = *r; c = e;`, changes only
the copy. Placeholders: the points table `m`, a key `k`.

| Experiment | Verifier |
|---|---|
| off R3 `*r = 5;` | ✗ postcondition `final(m)@ == old(m)@.insert(k, 5),` |
| probe `assert(m@ == old(m)@.insert(k, 5));` | ✓ known |

The probe sits after the write, where `r` is no longer used. Above the write it would be the borrow
error E0502: while `r` is live, even spec code cannot mention `m`.

**R4 · arithmetic on `*r`** changes the **goal list**: exec `*r * 2` on `u32` adds an overflow goal.
What is known about `*r` is R2's two cases, so a `requires` that bounds a present value covers one
case, and the default (100) the other. The `ensures` computes in `int`, so it casts back with
`as u32`; the bound makes the cast exact. Placeholders: the points table `m`, a key `k`, the bound
1000.

| Experiment | Verifier |
|---|---|
| off R4 `old(m)@.dom().contains(k) ==> old(m)@[k] <= 1000,` | ✗ overflow `*r = *r * 2;` · ✘ `(mut_ref_current(r)) * 2 < 4294967296` |
| probe `assert(*r <= 1000);` | ✓ known |

### Worked combinations

**W1 · R2 + R3 + `if`:** cap a player's points at 1000 (a new player joins with 100). The write
happens in one branch only. In the other, `k` still holds what `or_insert` left there (R1), so the
map has changed even though nothing was written.

| Experiment | Verifier |
|---|---|
| off W1 `*r = 1000;` | ✗ postcondition `final(m)@ == old(m)@.insert(k, if !old(m)@.dom().contains(k) { 100 } else if old(m)@[k] > 1000 { 1000 } else { old(m)@[k] }),` |

The exercise needs R2 (with the default 0), then R3 with R4's arithmetic: one reference, one write.

## Traps

- **Write through the reference, not a copy** (R3). `let mut c: u64 = *m.entry(k).or_insert(0);`
  copies the value out; changing `c` leaves the map holding the old value, and the postcondition
  fails.
- **The default is what an absent key counts as.** `or_insert(0)` matches the `ensures`'s `else { 0 }`;
  any other default fails the postcondition for an absent `k` (and `1 + d` can overflow).
- **`*r + d` has an overflow check** (R4). The `requires` bounds `old(m)@[k] + d` for a present key;
  for an absent key `*r == 0` and `0 + d` fits. Nothing more is needed.
- **The `as u64` cast in the frozen `ensures`.** `Map::insert` needs a `u64` value, but
  `old(m)@[k] + d` is an `int` in spec code, so the spec casts it back. The `requires` makes the
  cast exact; it is not a wraparound.
- **No `assert` about `m` while `r` is live.** Spec code mentioning `m` between `m.entry(k)` and the
  last use of `r` is borrow error E0502. Put it after the write.
- **`get` and `remove` are banned** (`BANNED: get, remove`), so E061's `match m.get(&k)` does not
  apply. That also bans the spec method `Map::get` outside the spec: write `m@[k]` and
  `m@.dom().contains(k)` instead.
- **No `broadcast use` is needed.** With `u64` keys, vstd's default lemmas already give `entry` and
  `or_insert` their specs at this pin.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| make sure `k` is present, with `v0` if it was absent | `m.entry(k).or_insert(v0);` | R1 |
| `m@.contains_key(k)`, as the spec writes it | `m@.dom().contains(k)` | R1 |
| a reference to `k`'s value (absent: `v0`) | `let r = m.entry(k).or_insert(v0);` | R2 |
| read it (`*r == old(m)@[k]` or `v0`) | `*r` | R2 |
| store `e` under `k` (`m@` becomes `old(m)@.insert(k, e)`) | `*r = e;` | R3 |
| arithmetic on the stored value without overflow | a `requires` bounding `old(m)@[k]`, plus a small default | R4 |
| write only in some cases | `if *r > c { *r = c; }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
