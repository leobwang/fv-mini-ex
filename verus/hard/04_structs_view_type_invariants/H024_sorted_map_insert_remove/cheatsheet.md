# H024 · Sorted-Vec map: insert and remove: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and **Wn**
is **wn_…**. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with `invariant` and
`decreases`, `Vec` and its view `v@`, `spec fn`, `proof fn`, `Option`; `&mut self` with `old(self)` and
`final(self)`; `impl View` and `self@` (E088, M049); a struct invariant `well_formed` passed in
`requires` and `ensures` (Style W, M050); and all of M055: the `Map::new(s.to_set(), f)` view, `choose`
and how strictness pins the chosen index, the scan that stops at the first key `>= k`, and absence
by sortedness. **New here:** a scan that returns a pair, `Seq::insert`/`Seq::remove` and the order
they keep, witness asserts for `to_set` membership after a shift, `assert forall … implies … by`
over an index, `Map::insert`/`Map::remove` and map `==`, `Vec::insert`/`Vec::remove`, and calling a
view lemma before the mutation it describes.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H024` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | in a view lemma: the witnesses for the key set (R3, R4); in a method: the lemma call, made before the change (W2) |
| assertion failed on an `assert forall … implies B by { … }` (pointing at `B`) | inside the block, `B` was not proved for an arbitrary index | a witness assert inside the block, one per case (R3) |
| assertion failed on `assert(t.to_set() =~= …)` | some element of one set is not shown to be in the other | the witness for that element, e.g. the new key at its index (W1) |
| precondition not satisfied on a lemma call | the lemma's `requires` fails for the sequences it was given; a ✘ under `failed precondition` names the clause | call it on the Vecs as they are before the change (W2) |
| precondition not satisfied, pointing into `std_specs/vec.rs` | an index `v[i]`, `v.insert(i, x)` or `v.remove(i)` whose bound is not known | test the length first (R1); the bound from find's ensures |
| Resource limit (rlimit) exceeded | the solver gave up on that function | split the proof: state the key-set equality with `=~=` first (Traps) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met | a `choose` or a spec index whose condition is not known; information only, printed beside a real error | fix the real error |

In the trees Verus writes `m.contains_key(k)` as `m.dom().to_iset().contains(k)`, set membership
`s.to_set().contains(x)` as `s.to_set().to_iset().contains(x)` (with the note `function is
uninterpreted` under it), `m[k]` as
`m.index(k)`, `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`. `old(self)` and
`final(self)` of a `&mut self` method are `mut_ref_current(old(self))` and
`mut_ref_future(old(self))`, and `tmp%` is an argument already computed at a call (`tmp%%` a temporary inside a `requires`
clause, such as both sides of `p < ks.len()`).

---

## Part 1 · `insert`

Statement: `SortedMap` holds `keys` and `vals`, two `Vec<u64>`; `vals[i]` is the value of
`keys[i]`. The frozen `well_formed` says the lengths are equal and `strict(keys@)`: the keys strictly
increase. The frozen view is `map_of(keys@, vals@)` = `Map::new(keys@.to_set(), |k| vals@[idx_of(keys@,
k)])`, as in M055. `insert(k, v)` must leave the view `old(self)@.insert(k, v)` and keep
`well_formed`. The milestones are `find` (where `k` is or would go) and `lemma_view_insert` (the view
after inserting at that place).

### The milestone find

**R1 · a scan that returns a pair** `-> (res: (usize, bool))`: `res.0` and `res.1` name the parts
in the `ensures`, and the body returns `(i, b)`. The scan itself is M055's: it changes the **goal
list** with an invariant to keep, and after the loop the invariant plus the stop are known: entries
before `i` are below `x`, and `v[i] >= x` if `i < v.len()`. In a rising `v`, every later entry is
above `v[i]` too, so "everything from `i` on is `>= x`" follows without an invariant of its own; the
verifier does that by itself, given `rising`. Placeholders: `v: &Vec<u16>`, the bound `x: u16`.

| Experiment | Verifier |
|---|---|
| off R1 `rising(v@),` | ✗ postcondition `forall\|j: int\| res.0 <= j < v.len() ==> x <= v[j],` · ✘ `old(x) <= old(v).view().index(j)` |
| off R1 `forall\|j: int\| 0 <= j < i ==> v[j] < x,` | ✗ postcondition `forall\|j: int\| 0 <= j < res.0 ==> v[j] < x,` · ✘ `old(v).view().index(j) < old(x)` |
| probe `assert(i < v.len() ==> x <= v[i as int]);` | ✓ known |

### Sequences with an entry put in or taken out

**R2 · `s.insert(p, x)` and `s.remove(p)`** in spec code change the **context**: indexing into
them is known by itself. `s.insert(p, x)[p] == x`, entries below `p` keep their index, and entry
`s[j]` with `j >= p` is at `j + 1`; `s.remove(p)` moves the entries after `p` down by one. Inserting
`x` keeps `s` rising exactly when `x` is above the entries before `p` and below the entries from `p`
on; the verifier proves that by itself from those two bounds. Removing keeps it rising always.
These are the first ensures of both view lemmas (`strict(ks.insert(p, k))`, `strict(ks.remove(p))`):
they need no proof. Placeholders: `s: Seq<u16>`, a position `p`, a new entry `x: u16`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|j: int\| 0 <= j < p ==> s[j] < x,` | ✗ postcondition `rising(s.insert(p, x)),` |
| probe `assert(s.insert(p, x)[p] == x);` | ✓ known |
| probe `assert(p < s.len() ==> s.insert(p, x)[p + 1] == s[p]);` | ✓ known |
| probe `assert(p < s.len() ==> rising(s.remove(p)));` | ✓ known |

### Membership after a shift

**R3 · a witness assert** changes the **context**. `t.to_set().contains(y)` is an "exists an
index of `t` holding `y`" **goal**, and the verifier does not search for the index: it finds it only
when a term `t[i]` equal to `y` is already around. After an insert at `p <= j`, the index of `s[j]` in
`t = s.insert(p, x)` is `j + 1`, a term nobody wrote. `assert(t[j + 1] == s[j]);` writes it (and is
true by R2), and the membership follows. Below `p` the witness is `t[j] == s[j]`; after a remove,
`t[j - 1] == s[j]` for `j > p`. Placeholders: `s: Seq<u16>`, `p <= j < s.len()`, `x: u16`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.insert(p, x).to_set().contains(s[j]));` | ✗ unknown |
| off R3 `assert(s.insert(p, x)[j + 1] == s[j]);` | ✗ postcondition `s.insert(p, x).to_set().contains(s[j]),` |

The probe sits before the step: there the membership is not known yet.

### Every old entry at once

**R4 · `assert forall|j: int| A(j) implies B(j) by { … }`** changes the **context**: inside the
block `j` is arbitrary and `A(j)` is known, and you prove `B(j)` there (with a witness, R3).
Afterwards `forall j. A(j) ==> B(j)` is known. Quantify over the **index** `j`, not over the
element, and mark `s[j]` as the trigger (`#[trigger] s[j]`): a fact about some `d` in `s.to_set()`
then fires at the index that holds `d`. The block may hold any proof code, including
`if j < p { … } else { … }` when the witness depends on the side of `p`. Placeholders: `s: Seq<u16>`,
`t = s.insert(0, x)`.

| Experiment | Verifier |
|---|---|
| probe `assert forall\|j: int\| 0 <= j < s.len() implies t.to_set().contains(#[trigger] s[j]) by { }` | ✗ unknown |
| off R4 `assert forall\|j: int\| 0 <= j < s.len() implies t.to_set().contains(#[trigger] s[j]) by { assert(t[j + 1] == s[j]); }` | ✗ postcondition `forall\|d: u16\| s.to_set().contains(d) ==> s.insert(0, x).to_set().contains(d),` |

With an empty block the forall itself fails ("assertion failed"): the block has to supply the
witness.

### Maps with a key put in or taken out

**R5 · `m.insert(d, c)`, `m.remove(d)` and `==` on maps** change the **context**: insert makes `d`
a key with value `c` and keeps every other key and value; remove drops `d` and keeps the rest. An
`==` between two maps in an `ensures` or `assert` is proved key by key (extensionality) with no
`=~=` written: the same keys both ways, the same value at each key. The same holds for sets:
`assert(a =~= b)` on two sets compares them element by element and, once proved, splits that work
off from a bigger comparison. Placeholders: `m: Map<u16, u32>`, a key `d`, a value `c`.

| Experiment | Verifier |
|---|---|
| off R5 `!m.contains_key(d),` | ✗ postcondition `m.remove(d) == m,` |
| probe `assert(m.insert(d, c)[d] == c);` | ✓ known |
| probe `assert(m.insert(d, c).remove(d) == m);` | ✓ known |
| probe `assert(m.remove(d).contains_key(d));` | ✗ unknown |

The last probe is false: `d` is no longer a key. In the exercise, `remove` of a key that is not
there is the not-found branch, and it needs nothing (the first row's fact, by itself).

### Putting an entry into a Vec

**R6 · `w.insert(i, x)`** on a `Vec` adds the **goal** `i <= w.len()` ("precondition not
satisfied", pointing into `std_specs/vec.rs`), then changes the **context**: `w@` is the old
`w@.insert(i, x)` (R2's spec operation). No length bound is needed: `insert` has no `requires` about
`usize::MAX`. Placeholders: `w: Vec<u16>` holding `5, 7`.

| Experiment | Verifier |
|---|---|
| probe `w.insert(3, 1);` | ✗ precondition `w.insert(3, 1);` · ✗ postcondition `w@ == seq![5u16, 9u16, 7u16],` |
| off R6 `w.insert(1, 9);` | ✗ postcondition `w@ == seq![5u16, 9u16, 7u16],` |
| probe `assert(w[2] == 7);` | ✓ known |

After the failed precondition Verus assumes it and goes on, so the extra entry also breaks the
postcondition.

### Worked combinations

**W1 · R2 + R3 + R4 + R5:** a new door `d` below every door in use, added at the front of the
lockers (index 0), adds `d |-> c` to the map. The maps are compared key by key (R5). The key set:
`d` is at `t[0]` (a witness, R3), and every old door `ds[j]` moved to `t[j + 1]` (R4 with a
witness). The values need nothing: `rising` makes the chosen spot of `ds[j]` in `t` exactly `j + 1`,
so its code is `cs[j]`. Each `requires` line is a step too: without `rising` the values fail, and
without the bound on `d` the new door could equal an old one.

| Experiment | Verifier |
|---|---|
| off W1 `rising(ds),` | ✗ postcondition `lockers(ds.insert(0, d), cs.insert(0, c)) == lockers(ds, cs).insert(d, c),` |
| off W1 `forall\|j: int\| 0 <= j < ds.len() ==> d < ds[j],` | ✗ postcondition `lockers(ds.insert(0, d), cs.insert(0, c)) == lockers(ds, cs).insert(d, c),` |
| off W1 `assert(t[0] == d);` | ✗ postcondition `lockers(ds.insert(0, d), cs.insert(0, c)) == lockers(ds, cs).insert(d, c),` |
| off W1 `assert forall\|j: int\| 0 <= j < ds.len() implies t.to_set().contains(#[trigger] ds[j]) by { assert(t[j + 1] == ds[j]); }` | ✗ postcondition `lockers(ds.insert(0, d), cs.insert(0, c)) == lockers(ds, cs).insert(d, c),` |
| probe `assert(t.to_set() =~= ds.to_set().insert(d));` | ✓ known |

The exercise's `lemma_view_insert` is W1 at a general position `p`: the new key's witness is at
`p`, and the `assert forall` block splits at `p` into keys that stayed (`t[j] == ks[j]`) and keys
that moved up (`t[j + 1] == ks[j]`). Its last line can be the probe's `=~=`.

**W2 · W1 + R6 in an exec method:** call the lemma on the Vecs as they are **before** changing
them, then insert into both. After the inserts `self.doors@` is the lemma's `ds.insert(0, d)`, so
its `ensures` is a fact about the new view. The same call after the inserts is about the new Vecs,
where the new door is no longer below every door.

| Experiment | Verifier |
|---|---|
| off W2 `proof { w1_front(self.doors@, self.codes@, d, c); }` | ✗ postcondition `final(self)@ == old(self)@.insert(d, c),` · ✘ `(mut_ref_future(old(self))).view() =~= (mut_ref_current(old(self))).view().insert(old(d), old(c))` |
| probe `proof { w1_front(self.doors@, self.codes@, d, c); }` | ✗ precondition `proof { w1_front(self.doors@, self.codes@, d, c); }` · ✘ `d < tmp%.index(j)` |

The exercise's `insert` is `find`, then either `self.vals.set(p, v)` (the key is there: the verifier
sees the new view by itself) or W2 at position `p`.

## Part 2 · `remove`

Statement: `remove(k)` must leave the view `old(self)@.remove(k)` and keep `well_formed`; it
returns `Some(old(self)@[k])` when `k` was a key and `None` otherwise. The milestone
`lemma_view_remove` gives the view after removing index `p` from both sequences.

### Taking an entry out of a Vec

**R7 · `w.remove(i)`** on a `Vec` adds the **goal** `i < w.len()`, then changes the **context**:
it returns the old `w[i]`, and `w@` is the old `w@.remove(i)` (R2's spec operation): the entries
after `i` move down by one. Placeholders: `w: &mut Vec<u16>` of length 3.

| Experiment | Verifier |
|---|---|
| off R7 `y = w.remove(1);` | ✗ postcondition `y == old(w)[1],` · ✗ postcondition `final(w)@ == seq![old(w)[0], old(w)[2]],` · ✘ `y == (mut_ref_current(old(w))).view().index(1)` |
| probe `assert(w[1] == old(w)[2]);` | ✓ known |

### Worked combination

**W3 · R3 + R4 + R5:** taking out the front door removes it from the map. Every other door
`ds[j]` (`j >= 1`) moved down to `t[j - 1]` (R4 with a witness). The other direction (every door
of `t` was a door of `ds`) and the values come by themselves: there each index of `t` already names
its old index.

| Experiment | Verifier |
|---|---|
| off W3 `assert forall\|j: int\| 1 <= j < ds.len() implies t.to_set().contains(#[trigger] ds[j]) by { assert(t[j - 1] == ds[j]); }` | ✗ postcondition `lockers(ds.remove(0), cs.remove(0)) == lockers(ds, cs).remove(ds[0]),` |
| probe `assert(t.to_set() =~= ds.to_set().remove(ds[0]));` | ✓ known |

The exercise's `lemma_view_remove` is W3 at a general `p`: the `assert forall` ranges over every
`j != p`, split into `j < p` (stayed) and `j > p` (moved down), and ends with the key sets' `=~=`.
`remove` itself is `find`, then W2's pattern with `lemma_view_remove` and two `Vec::remove` calls,
keeping the value that `vals.remove(p)` returns.

## Traps

- **Call the view lemma before the change** (W2). After `self.keys.insert(p, k)`, `self.keys@` is
  the new sequence, and the lemma's `requires` fail on it ("precondition not satisfied", ✘ on
  `k < tmp%.index(j)`; for remove, on `tmp%% < tmp%%`, which is the `p < ks.len()` part of
  `0 <= p < ks.len()` written with temporaries).
- **The values are free, the key set is not.** Do not try to prove `idx_of` of the shifted key by
  hand: once each key's membership is known, strictness gives the chosen index by itself (W1). What
  fails is "every old key is still a key", which needs one witness per case (R3, R4).
- **Only one direction of the key sets needs help**: old key → new sequence. The other direction
  (an entry of the new sequence was in the old one, or is the new key) the verifier finds, since
  indexing the new sequence already names the old index (W3).
- **The insert lemma also needs the new key's own witness**, `t[p] == k`. Without it the
  `t.to_set() =~= ks.to_set().insert(k)` line fails ("assertion failed").
- **State the key sets' `=~=` in the remove lemma.** Without it the map comparison rebuilds the key
  sets itself. That still verifies, but with less headroom: measured, it needs `--rlimit 2` (fails
  at 1), where the lemma with the `=~=` passes at 0.5; `tools/check-file` gives 10 and
  `./check --solutions` 5. One run under heavy machine load hit "Resource limit (rlimit) exceeded"
  on it. Expect a pass without the line; keep it anyway.
- **Both Vecs change together.** Forgetting `self.vals.insert(p, v)` (or the second `remove`) fails
  `final(self).well_formed()` on the lengths, and the view.
- **`assert forall` over the element needs `choose`.** Quantifying over `x: u64` with
  `ks.to_set().contains(x)` works too, but then the index must be pulled out with
  `let j = choose|j: int| 0 <= j < ks.len() && ks[j] == x;`. Quantifying over the index (R4) skips
  that.
- **Exec `&&` is ordered** (R1): `self.keys[i] < k && i < self.keys.len()` gives "precondition not
  satisfied" on `self.keys[i]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| return position and found flag | `-> (res: (usize, bool))`, body `(i, i < v.len() && v[i] == x)` | R1 |
| "all entries from `p` on are `>= x`" after the scan | nothing: the stop + strictness | R1 |
| `s.insert(p, x)` stays strictly increasing | bounds: below `x` before `p`, above `x` from `p` on | R2 |
| `t.to_set().contains(s[j])` after a shift | `assert(t[j + 1] == s[j]);` (or `t[j]`, `t[j - 1]`) | R3 |
| every old entry is in the new set | `assert forall\|j: int\| 0 <= j < s.len() implies t.to_set().contains(#[trigger] s[j]) by { … }` | R4 |
| a case split on the side of `p` | `if j < p { assert(t[j] == s[j]); } else { assert(t[j + 1] == s[j]); }` inside the block | R4 |
| `m.remove(d) == m` for a missing `d`; `m.insert(d, c)[d] == c` | nothing: known | R5 |
| key sets equal | `assert(t.to_set() =~= s.to_set().insert(x));` (or `.remove(y)`) | R5 |
| put `x` at index `i` of a Vec | `w.insert(i, x);` (needs `i <= w.len()`) | R6 |
| take index `i` out of a Vec, keep it | `let y = w.remove(i);` (needs `i < w.len()`) | R7 |
| map after inserting at the front | witness for the new key + `assert forall` with `t[j + 1]` | W1 |
| exec insert with a view lemma | `proof { lemma(self.a@, self.b@, …); }` then `self.a.insert(p, x); self.b.insert(p, y);` | W2 |
| map after removing the front | `assert forall` over `j >= 1` with `t[j - 1]` | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
