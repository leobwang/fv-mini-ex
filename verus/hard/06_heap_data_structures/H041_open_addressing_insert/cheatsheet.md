# H041 · Open-addressing hash map insert: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and **Wn**
is **wn_…**. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with `invariant` and
`decreases`, loop isolation (restate in the invariant what the loop needs), `u64`/`usize` and casts,
`Vec` and its view `v@`, `Vec::set`, `Option` and `match`, `spec fn`, `proof fn`; `&mut self` with
`old(self)` and `final(self)`; a struct invariant `well_formed` passed in `requires` and `ensures`
(M050); a `forall` fact fires only at its trigger (M076); `assert forall … implies … by` and
`choose` (H024); tuple results `-> (res: (usize, bool))` (H024); from M085, the open-addressing
lookup: a wrap-around walk `(h + d) % cap` with its loop invariant, naming the spec term in exec
code so that a quantifier fires, and why a search may stop at the first empty slot. R4 and R5
review those two M085 constructs on the guide's objects. **New here:** the vstd `div_mod` lemmas
`lemma_small_mod` and `lemma_mod_add_multiples_vanish`, witness asserts for an `exists` goal about
`%` arithmetic (R3, W1), a `Ghost<…>` struct field as the abstraction (R6), a frame assert that
lets the verifier re-check an invariant after one entry of a sequence changes (R7), and presence
after a write, proved both ways with `choose` (R8, `lemma_set_present`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H041` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply that clause | in `find_slot`: the naming assert (R4) or the walked-part invariant (R5); in `insert`: the frame assert (R7), the ghost update (R6) or the `lemma_set_present` call |
| The Verus types 'nat' and 'int' can only be used in ghost code | exec code wrote `x as int`, for example `lemma_set_present(t, j as int, k, v);` directly in `insert`'s body | put the call (and the frame assert) inside `proof { … }` |
| postcondition not satisfied on an `exists\|d\| …` clause | no term at the right witness is in the context | assert the fact at your witness (R3) |
| postcondition not satisfied on `final(self).well_formed()`, with ✘ on `no_gaps(…)`, on `j1 == j2` or on the values clause | after `self.slots.set(j, …)` the foralls built from `has_key` have no `has_key` terms of the new slots to fire on | the frame assert (R7) |
| assertion failed on an `assert forall … implies … by { … }` | inside the block the conclusion was not proved for an arbitrary value | the lemma call or witness assert the block needs (R8, `lemma_probe_covers`) |
| assertion failed on `assert(probe(k, d, cap) == j)` (or `turn(…) == j` in the guide) | the `%` arithmetic is not known | `lemma_small_mod` (R1), and for the wrap `lemma_mod_add_multiples_vanish` (R2) |
| possible arithmetic underflow/overflow on `(h + d) % cap` | `h < cap`, `d < cap` and `cap < usize::MAX / 2` are not all known in the loop | restate `well_formed` and `h == k as int % cap as int` in the invariant |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met | a `choose` or a spec index whose condition is not known; information only, printed beside a real error | fix the real error |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus H041` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus H041`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `m.dom().contains(k)` as `m.dom().to_iset().contains(k)`, `m[k]` as
`m.index(k)`, `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`; a `Ghost` field
`self.m@` is just `self.m`. `old(self)` and `final(self)` of a `&mut self` method are
`mut_ref_current(old(self))` and `mut_ref_future(old(self))`. `tmp%%` is a temporary: chained
comparisons such as `0 <= d < cap` expand into `let tmp%% = …` lines.

---

## Part 1 · `get`

Statement: `OaMap` keeps `slots: Vec<Option<(u64, u64)>>` of `cap = slots.len()` slots and a ghost
map `m: Ghost<Map<u64, u64>>`. Key `k` tries the slots `probe(k, d, cap) = (k % cap + d) % cap`
for `d = 0, 1, …`. `has_key(t, j, k)`: slot `j` holds `k`; `present(t, k)`: some slot does.
`no_gaps(t)`: every stored key sits at some distance `dk < cap` on its probe sequence, with every
earlier probe occupied. The frozen `well_formed` says `0 < cap < usize::MAX / 2`, `no_gaps`, no key
in two slots, and `m@` agrees with the slots. `get(k)` returns `Some(m@[k])` when `k` is a key of
`m@`, else `None`. The milestones are `lemma_probe_covers` (every slot is on every key's probe
sequence) and `find_slot` (the probe loop, shared with `insert`).

The guide's objects, used as placeholders below: a coat-check carousel of `n` hooks in a ring.
`turn(h, s, n) = (h + s) % n` is the hook `s` places clockwise from hook `h`. A carousel is
`c: Seq<Option<u32>>` (or a `Vec`): `Some(x)` is the coat with ticket `x`. `hung(c, i, x)`: hook `i`
holds coat `x`.

### Arithmetic modulo a variable

**R1 · `lemma_small_mod(x, n)`** (`use vstd::arithmetic::div_mod::lemma_small_mod;`) changes the
**context**: for `0 <= x < n` it adds `x % n == x`. With a variable `n` the verifier knows only the
bounds `0 <= x % n < n`, not the value. Both arguments are `nat`, so cast with `as nat`; its
`requires` (`x < n`, `0 < n`) is a goal at the call. Placeholders: a hook `h`, a number of turns
`s`, the ring size `n` with `h + s < n`.

| Experiment | Verifier |
|---|---|
| probe `assert(0 <= (h + s) % n < n);` | ✓ known |
| off R1 `lemma_small_mod((h + s) as nat, n as nat);` | ✗ postcondition `turn(h, s, n) == h + s` |

**R2 · `lemma_mod_add_multiples_vanish(b, n)`** changes the **context**: for `0 < n` it adds
`(n + b) % n == b % n`, so one extra full turn changes nothing. The solver does not drop the `n` by
itself. Whether the sum is written `n + b` or `b + n` does not matter. Placeholders: `h`, `s`, `n`.

| Experiment | Verifier |
|---|---|
| off R2 `lemma_mod_add_multiples_vanish(h + s, n);` | ✗ postcondition `turn(h, s + n, n) == turn(h, s, n)` |

### A witness for an exists

**R3 · `assert(turn(h, 2, n) == h + 2);`** proves an `exists` **goal**. The goal
`exists|s| 0 <= s < n && turn(h, s, n) == h + 2` (trigger `turn(h, s, n)`) is proved only when a term
`turn(h, w, n)` at a suitable `w` is already in the context: the verifier does not search for the
witness. The assert puts it there, and R1 proves it. Placeholders: `h`, `n` with `h + 2 < n`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(turn(h, 2, n) == h + 2);` | ✗ postcondition `exists\|s: int\| 0 <= s < n && #[trigger] turn(h, s, n) == h + 2` |

In `lemma_probe_covers` the witness is the distance `d` from the home slot `k % cap` to `j`: no
wrap when `j` is at or after the home slot (W1), one wrap (R2) when it is before.

### Naming the spec term in exec code (review of M085)

**R4 · `assert(j == turn(h as int, s as int, c.len() as int));`** in exec code changes the
**context**. `let j = (h + s) % c.len();` computes the same number as `turn(h, s, n)`, but a
`forall` whose trigger is `c@[turn(h, t, n)]` fires only at a `turn(…)` term, and the exec
expression is not one. The assert puts the term in the context, equal to `j`, so the `forall`
fires at `s` and says what `c@[j]` is. In `find_slot`, both the walked-part invariant and
`no_gaps` are about `probe(…)` terms: assert `j == probe(k, d, cap)` before reading `slots[j]`.
Placeholders: `c: &Vec<Option<u32>>` whose hooks at every turn from `h` are full.

| Experiment | Verifier |
|---|---|
| probe `assert(c@[j as int] is Some);` | ✗ unknown |
| off R4 `assert(j == turn(h as int, s as int, c.len() as int));` | ✗ postcondition `r` |

### A walk round the ring (review of M085)

**R5 · `forall|t: int| 0 <= t < s ==> P(c@[turn(h, t, n)])`** as a loop invariant changes the
**goal list**: it must hold at `s = 0` (trivially), be kept by one pass (the pass checks hook
`turn(h, s, n)`, named by R4), and after the loop, at `s == n`, it covers the whole ring. A `return`
inside the loop needs no invariant on that path: there, the `ensures` is the goal. `find_slot`'s
invariant has the same shape with two facts about each walked probe: occupied, and not holding
`k`. Placeholders: `c`, a start hook `h`, `n == c.len()`.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|t: int\| 0 <= t < s ==> (#[trigger] c@[turn(h as int, t, n as int)]) is Some,` | ✗ postcondition `r ==> forall\|t: int\|` |
| probe `assert(c@[turn(h as int, s as int, n as int)] is Some);` | ✓ known |

The probe sits after the `match`: on the `Some` path the hook just checked is known to be full.

### Worked combination

**W1 · R1 + R3:** every hook `j` at or after `h` is `turn(h, j - h, n)`, with `j - h < n` turns.
R1 shows that turn lands on `j % n == j`; the assert is the witness. This is the first case of
`lemma_probe_covers` with `h = k % cap`. Its other case (`j` before the home slot) needs one wrap,
with R2.

| Experiment | Verifier |
|---|---|
| off W1 `lemma_small_mod(j as nat, n as nat);` | ✗ assertion `assert(turn(h, j - h, n) == j);` |
| off W1 `assert(turn(h, j - h, n) == j);` | ✗ postcondition `exists\|s: int\| 0 <= s < n && #[trigger] turn(h, s, n) == j` |

After the loop of `find_slot`, every probe `0 .. cap - 1` of `k` held another key. That every
*slot* is occupied follows by `lemma_probe_covers`: one `assert forall` over the slot `j` whose body
is the call. `0 <= k % cap < cap` needs no lemma (R1's probe).

## Part 2 · `insert`

Statement: given that some slot is empty, `insert(k, v)` overwrites `k`'s slot when `k` is present
and otherwise fills the first empty slot on `k`'s probe sequence. It keeps `well_formed` and `cap`,
and `final(self).m@ == old(self).m@.insert(k, v)`. `find_slot`'s result is the slot either way, so
one `set` serves both cases. The milestone `lemma_set_present` says which keys are present after
one slot is written.

### The ghost map

**R6 · `r.owners = Ghost(r.owners@.insert(x));`** changes the **context**: a `Ghost<T>` field is
spec-only state carried in an exec struct, and after the assignment `r.owners@` is the new value.
It costs nothing at run time and is the only way the field changes. In `insert` the field is
`self.m`, a `Map<u64, u64>`. Placeholders: `r: &mut Rack` with `owners: Ghost<Set<u32>>`.

| Experiment | Verifier |
|---|---|
| off R6 `r.owners = Ghost(r.owners@.insert(x));` | ✗ postcondition `final(r).owners@ == old(r).owners@.insert(x)` · ✘ `(mut_ref_future(old(r))).owners == (mut_ref_current(old(r))).owners.insert(old(x))` |

### The frame assert

**R7 · `assert(forall|i: int, y: u32| 0 <= i < c0.len() && i != j ==> #[trigger] hung(c@, i, y) == hung(c0, i, y));`**
changes the **context**. After `c.set(j, e)` the verifier knows `c@ == c0.update(j, e)` (with
`let ghost c0 = c@;` saved before), but a `forall` built from `hung` (here `no_twice`) needs `hung`
terms of the new sequence to fire on. The frame assert says that `hung` is unchanged at every
other hook and supplies those terms; then every `hung` fact about `c0` carries over and the
invariant is re-checked by itself. In `insert` every clause of `well_formed` is built from
`has_key`: one frame assert on `has_key` re-checks `no_gaps`, the one-slot-per-key clause and the
values. The filled slot's own `no_gaps` witness is `find_slot`'s reach clause (its fourth
`ensures`: the slot is empty and every earlier probe of `k` is occupied). Placeholders:
`c: &mut Vec<Option<u32>>`, an empty hook `j`, a coat `x` not on the rack.

| Experiment | Verifier |
|---|---|
| probe `assert(hung(c@, j as int, x));` | ✓ known |
| off R7 `assert(forall\|i: int, y: u32\| 0 <= i < c0.len() && i != j ==> #[trigger] hung(c@, i, y) == hung(c0, i, y));` | ✗ postcondition `no_twice(final(c)@)` |

### Presence after a write

**R8 · `let i = choose|i: int| 0 <= i < c.len() && hung(c, i, y);`** takes the witness out of an
`exists` in the **context** (`on_rack(c, y)`). To prove an `exists` about another sequence, assert
the fact at that witness, as in R3: coat `y` still hangs on hook `i` after the empty hook `j` is
filled (`i != j`, since hook `j` was empty). `lemma_set_present` needs this in both directions,
plus the new key's own witness. Placeholders: `c: Seq<Option<u32>>`, the hook `j`, coats `x`, `y`.

| Experiment | Verifier |
|---|---|
| probe `assert(i != j);` | ✓ known |
| off R8 `assert(hung(c.update(j, Some(x)), i, y));` | ✗ postcondition `on_rack(c.update(j, Some(x)), y)` |

### Worked combination

**W2 · R6 + R7 on a struct:** hang coat `x` on the empty hook `j` of `r: &mut Rack`, record it in
the ghost set, and keep `no_twice`. Both writes first, then the frame assert about the new hooks.

| Experiment | Verifier |
|---|---|
| off W2 `r.owners = Ghost(r.owners@.insert(x));` | ✗ postcondition `final(r).owners@ == old(r).owners@.insert(x)` · ✘ `(mut_ref_future(old(r))).owners == (mut_ref_current(old(r))).owners.insert(old(x))` |
| off W2 `assert(forall\|i: int, y: u32\| 0 <= i < c0.len() && i != j ==> #[trigger] hung(r.hooks@, i, y) == hung(c0, i, y));` | ✗ postcondition `no_twice(final(r).hooks@)` · ✘ `no_twice((mut_ref_future(old(r))).hooks.view())` |

`insert` adds what W2 leaves out: the map agreement. Its key-set clause comes from
`lemma_set_present` (R8 both ways), and its values clause from the frame assert.

## Traps

- **An exec index is not a spec term** (R4). `(h + d) % cap` equals `probe(k, d, cap)`, but the
  invariant and `no_gaps` fire only at `probe(…)`. Without the naming assert, `find_slot` fails
  "postcondition not satisfied" on `!res.1 ==> !present(self.slots@, k)` at the empty-slot return.
- **Do not prove the stop at the empty slot by hand.** With the walked-part invariant (R5), the
  naming assert (R4) and `no_gaps` in the invariant, the verifier finds M085's contradiction (a
  stored `k` at distance `dk < d` contradicts the invariant, `dk > d` contradicts `no_gaps` at the
  empty slot) by itself.
- **`k % cap` needs no lemma for its bounds** (R1's probe), only for its value: `lemma_small_mod`
  and `lemma_mod_add_multiples_vanish` in `lemma_probe_covers`.
- **The wrap case of `lemma_probe_covers`** (`j` before the home slot `h = k % cap`): the distance
  wraps once, so `h + d == cap + j`; R2 takes `(cap + j) % cap` to `j % cap`, R1 to `j`.
- **`find_slot` can end with `d == cap`.** It returns `(cap, false)` with "every slot is occupied";
  `insert`'s `requires` (some slot is empty) rules that out by itself, so `j < cap` at the `set`.
- **Save the old slots before writing** (`let ghost t = self.slots@;`). The frame assert and
  `lemma_set_present` are about `t`; after `self.slots.set(j, …)`, `self.slots@` is the new
  sequence.
- **One write, both cases.** Overwriting `k`'s slot and filling an empty one are the same
  `set(j, Some((k, v)))`; `lemma_set_present`'s `requires` (`t[j] is None || has_key(t, j, k)`)
  covers both.
- **A lemma call in `insert` goes in `proof { }`.** `insert` is an exec fn, and
  `lemma_set_present(t, j as int, k, v)` written directly in its body fails before verification:
  "The Verus types 'nat' and 'int' can only be used in ghost code" at `j as int`. The guide never
  shows this, because all its lemma calls sit in proof fns; the `lemma_probe_covers` call in
  `find_slot` is inside an `assert forall … by`, which is already ghost.
- **The ghost map changes only by assignment** (R6). Without `self.m = Ghost(…)`, both
  `final(self).m@ == …` and the agreement clauses of `well_formed` fail.
- **`t[j]->0.0` is a parse error** in spec code ("expected identifier or integer"); write
  `t[j].unwrap().0`, as `has_key` does.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `x % n == x` for `0 <= x < n` | `lemma_small_mod(x as nat, n as nat);` | R1 |
| `(n + b) % n == b % n` | `lemma_mod_add_multiples_vanish(b, n);` | R2 |
| `0 <= x % n < n` (variable `n > 0`) | nothing: known | R1 |
| prove `exists\|d\| … f(d) == j` | `assert(f(w) == j);` at your witness `w` | R3 |
| a forall about `probe(…)` at an exec index `j` | `assert(j == probe(k, d as int, cap as int));` first | R4 |
| a walk round a ring | `invariant forall\|e: int\| 0 <= e < d ==> P(t[probe(k, e, cap)])` | R5 |
| change a ghost field | `self.m = Ghost(self.m@.insert(k, v));` | R6 |
| re-check a `has_key`-built invariant after `set` | `assert(forall\|j2, k2\| … && j2 != j ==> #[trigger] has_key(new, j2, k2) == has_key(old, j2, k2));` | R7 |
| use an `exists` fact | `let i = choose\|i: int\| … ;` then assert the goal's body at `i` | R8 |
| call a lemma from an exec fn | `proof { lemma(t, j as int, k, v); }` | |
| every slot is a probe of `k` | `lemma_probe_covers(k, j, cap)`: split `j >= k % cap`, R1, R2, R3 | W1 |
| hang, record, keep the invariant | `set`, `Ghost(…)` update, frame assert | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
