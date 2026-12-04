# M192 · KV block pool: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entries **W1**, **W2** are `w1_list_desc` and `w2_take_last`. Toggle its step, save, and watch the
same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `u32`/`u64`, `Vec` and its
view `v@`, `spec fn`, `if`/`else`. `for` loops that build a `Vec` with `push` and the invariant
"every entry pushed so far is right" (M037). Structs with `&mut self` methods, `old(self)` and
`final(self)` in contracts, `o.pop()` and `o.unwrap()`, `r matches Some(b) ==> …`.
**New here:** `Seq::contains` as an exists (naming the witness entry, opening a known one with
`choose`), `assert forall … implies … by { … }` with a witness per instance, a `Ghost<Set<nat>>`
struct field updated in a `proof { }` block, an explicit struct invariant on `&mut self`, `Set`
sizes after `insert`/`remove`.

**Domain words.** A *KV cache* holds the attention keys and values of every token a sequence has
seen. vLLM's paged KV cache cuts it into fixed-size physical *blocks* (16 token slots each), with
ids `0 .. n - 1`. A *block pool* (vLLM's `BlockPool`, its *free block queue*) owns all of them:
`get_new_blocks` hands free blocks to a sequence that grows past its last block, and
`free_blocks` takes a finished sequence's blocks back. Two bugs it must never have: a *double
allocation* (one block handed to two sequences, which then overwrite each other's keys and values)
and a *leak* (a block neither free nor in use, so the cache shrinks for good). Here `used` is the
ghost set of blocks handed out, `free` the free list, and `well_formed` says the two split
`0 .. n - 1` exactly. The GOAL names its five conjuncts, and this sheet uses those names:
(1) **no duplicates** in `free`, (2) **free ids** (every free id is `< n` and not in `used`),
(3) **used range** (every used id is `< n`), (4) **cover** (every id `< n` is in `used` or listed
in `free`), (5) **count** (`free.len() + used.len() == n`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M192` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under `final(self).well_formed()`) | one conjunct of the struct invariant is not known at the return; the tree marks which one with `✘` | for the cover conjunct (`….free.view().contains(b) ✘`): an assert forall that names a witness per id (R1, R3) |
| assertion failed, on an `assert forall … by { … }` | for some instance, the block did not prove the right-hand side | name the entry (R1); if the fact comes from an older `contains`, `choose` its index first (R2) |
| assertion failed, on an `assert(s[j] == x)` | that entry is not known to be `x` | the invariant or `choose` that pins it |
| postcondition not satisfied on `final(self).g@ == old(self).g@.insert(…)` | the ghost field was not updated | `proof { self.g@ = self.g@.insert(…); }` (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `mut_ref_future(old(self))` is `final(self)`, `mut_ref_current(old(self))` is `old(self)`, and `s.to_iset().contains(x)` is `s.contains(x)` |
| note: function body check: not all errors may have been reported | Verus stopped listing failures in that function | fix the listed one and save again |

A failed `assert` is assumed afterwards. When the assumed fact contradicts what is known, every
later error in that function disappears: in `alloc`, a missing ghost update shows up only as
"assertion failed", never on the `used` postcondition. The contradiction comes from no
duplicates (1): the popped block `b` had only that one entry, so it is listed nowhere now, yet the
failed assert forall claims every id outside `used`, `b` included, is listed. The guide's W2 shows
the postcondition error as well, because `Lot::inv` has no no-duplicates part: there the assumed
fact contradicts nothing. (Measured: delete conjunct (1) from a copy and `alloc` without the ghost
update fails `final(self).well_formed()` too.)

---

## Part 1 · `new`

Statement: return a pool of `n` blocks that satisfies `well_formed`, with every block free:
`used` is empty, so the free list must list each id `0 .. n - 1` exactly once.

### Listed somewhere: proving `contains`

**R1 · a goal `s.contains(x)`** is an exists, `exists|i: int| 0 <= i < s.len() && s[i] == x`, and
the verifier does not search for the index. `assert(s[k] == x);` at the right `k` names the entry,
and then the goal is proved. Working out `k` (a formula in `x`) is the whole job. Placeholders:
seat numbers starting at 100, entry `i` is `i + 100`, so seat `x` is at index `x - 100`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.contains(x));` | ✗ unknown |
| off R1 `assert(s[x - 100] == x);` | ✗ postcondition `s.contains(x),` |

**R3 · `assert forall|x| P(x) implies Q(x) by { … }`** changes the **context**: it proves `Q(x)` for
an arbitrary `x` with `P(x)` known, using the block, and then the `forall` is known. A forall goal
whose every instance is a `contains` needs a witness per instance, so the block names the entry as
a formula in `x` (R1). Write `implies`, not `==>`: with `==>` the block does not know `P(x)`.
Placeholders: entry `i` is `2 * i`, so every even `x < 2 * n` is listed, at index `x / 2` (division
by a literal needs no lemma).

| Experiment | Verifier |
|---|---|
| probe `assert forall\|x: u32\| x < 2 * n && x % 2 == 0 implies s.contains(x) by { }` | ✗ unknown |
| off R3 `assert forall\|x: u32\| x < 2 * n && x % 2 == 0 implies s.contains(x) by { assert(s[(x / 2) as int] == x); }` | ✗ postcondition `forall\|x: u32\| x < 2 * n && x % 2 == 0 ==> s.contains(x),` |

The probe's empty block is the same assert forall with no witness: the `forall` is not proved.

### Worked combination

**W1 · loop + R3:** list the bays `0 .. cap - 1` of a car park in descending order (entry `k` is
`cap - 1 - k`), then prove that every bay is listed. The loop invariant pins every entry pushed so
far (M037). After the loop, one assert forall names the witness for bay `x`: the index where `x`
sits in this order, `cap - 1 - x`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: int\| 0 <= k < i ==> v[k] == cap - 1 - k,` | ✗ assertion `assert(v[cap - 1 - x] == x)` |
| off W1 `assert forall\|x: u32\| x < cap implies v@.contains(x) by { assert(v[cap - 1 - x] == x); }` | ✗ postcondition `forall\|x: u32\| x < cap ==> v@.contains(x),` · ✘ `v.view().contains(x)` |

`new` is W1 with the ids in ascending order: work out where id `b` sits. Conjuncts (1) no
duplicates, (2) free ids, (3) used range and (5) count (`free.len() + 0 == n`) then follow from the loop invariant by themselves.

## Part 2 · `alloc`

Statement: from a well-formed pool, either hand out a block `b` that was free (`b < n`, not in
`used`) and add it to `used`, or return `None`, which is allowed only when every block `< n` is in
`used`. The pool stays well-formed and `n` does not change.

### Ghost state in a struct

**R4 · `proof { self.g@ = self.g@.insert(v); }`** on a `Ghost<Set<nat>>` field changes the
**context**: afterwards `self.g@` is the new set. It costs nothing at run time and leaves the exec
fields alone. Without it the ghost field keeps its old value, whatever the exec code did.
Placeholders: a car park `Lot` with the ghost field `parked`, the set of bays with a car in them.

| Experiment | Verifier |
|---|---|
| off R4 `proof { self.parked@ = self.parked@.insert(x as nat); }` | ✗ postcondition `final(self).parked@ == old(self).parked@.insert(x as nat),` · ✘ `(mut_ref_future(old(self))).parked == (mut_ref_current(old(self))).parked.insert(old(x))` |

**R5 · an explicit struct invariant on `&mut self`**: `requires old(self).inv()` puts it in the
**context** at the start, and `ensures final(self).inv()` adds it to the **goal list** at every
return. Nothing carries it over by itself: without the `requires`, nothing is known about the
fields, and the `ensures` fails even when the body changes nothing it mentions. (The topic uses
such a `spec fn` rather than `#[verifier::type_invariant]`, which rejects `self.free.pop()`.)
Placeholders: `Lot::inv`, "every listed bay is below `cap`, and every bay below `cap` with no car is
listed".

| Experiment | Verifier |
|---|---|
| off R5 `old(self).inv(),` | ✗ postcondition `final(self).inv(),` · ✘ `(mut_ref_future(old(self))).open.view().contains(x)` |

### Listed before: using `contains`

**R2 · a known `s.contains(x)`** (from a `requires`, an invariant, `old(self).well_formed()`) is
opened with `let j = choose|j: int| 0 <= j < s.len() && s[j] == x;`: `j` is an index with that
property, and nothing else is known about it. To show that `x` is still listed in a changed
sequence, name the same entry there (R1). Placeholders: `s: Seq<u32>` that contains `x`, and
`s.push(y)`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.push(y).contains(x));` | ✗ unknown |
| off R2 `assert(s.push(y)[j] == x);` | ✗ postcondition `s.push(y).contains(x),` |

### Sizes of sets

**R6 · `Set` sizes after `insert` and `remove`** are automatic, given membership: with
`!s.contains(x)`, `s.insert(x).len() == s.len() + 1`; with `s.contains(x)`,
`s.remove(x).len() == s.len() - 1`. Without the membership fact neither is known (inserting an
element that is already there changes nothing). This is why the count conjunct of `well_formed`
needs no step: `alloc` inserts a block that was free, so not in `used`, and `release` removes one
that the `requires` puts in `used`. Placeholders: `s: Set<nat>`, `x: nat`.

| Experiment | Verifier |
|---|---|
| off R6 `!s.contains(x),` | ✗ postcondition `s.insert(x).len() == s.len() + 1,` |
| probe `assert(s.insert(x).remove(x).len() == s.len());` | ✓ known |

### Worked combination

**W2 · R2 + R3 + R4 + R5:** a car takes the last listed bay of a `Lot`. Name the old list
(`let ghost before = self.open@;`), pop the bay, record it as parked (R4), and give `inv` back
(R5). The cover part of `inv` is a forall over bays (R3): a bay `y` with no car now had no car
before, so the old `inv` listed it at some index `j` (R2, `choose`). `j` is not the popped position,
since that bay is parked now, so the same entry still lists `y`.

| Experiment | Verifier |
|---|---|
| off W2 `proof { self.parked@ = self.parked@.insert(x as nat); }` | ✗ assertion `assert(self.open@[j] == y);` · ✗ postcondition `final(self).parked@ == old(self).parked@.insert(x as nat),` |
| off W2 `assert(self.open@[j] == y);` | ✗ assertion `assert forall\|y: u32\| y < self.cap && !self.parked@.contains(y as nat) implies self.open@.contains(y) by {` |

`alloc` is W2 plus the empty case (`return None` when `free` is empty: the cover conjunct then
says every id is in `used`, with no step) and `well_formed`'s other conjuncts, which hold with no
step.

## Part 3 · `release`

Statement: from a well-formed pool and a block `b` in `used`, take `b` back: `used` loses `b` and
the pool stays well-formed. Because the `requires` asks for `b` in `used`, a double free cannot be
written at all.

The same entries as `alloc` in the other direction: push `b` onto the free list, remove it from
the ghost set (R4), and give `well_formed` back (R5) with one assert forall over the ids `x < n`
not in `used` now (R3). That assert forall needs a case split in its block, which no worked
combination shows:

- `x == b`: `b` is listed at the position the push just filled. Name that entry (R1).
- `x != b`: `x` was not in the old `used` either, so the old cover conjunct listed it in the old
  list. `choose` its index and name the same entry in the new list (R2).

No duplicates (1) holds after the push with no step: `b` is in `used`, and the free-ids conjunct
(2) says no free id is. The count holds by R6.

## Traps

- **`contains` is an exists** (R1). The verifier proves `free@.contains(b)` only when an entry
  `free[k] == b` is named, and a `forall` of `contains` needs one per instance (R3). The tree's
  `….free.view().contains(b) ✘` under `well_formed()` means exactly this.
- **A known `contains` is opened with `choose`** (R2). There is no other way to get the index out
  of the old cover conjunct.
- **`assert forall … implies …`, not `==>`.** With `==>` the block does not know the left side,
  and Verus only warns.
- **Name the old list before changing it**: `let ghost before = self.free@;`. After `pop`/`push`,
  `old(self).free@` also works in asserts, but `before` is shorter.
- **The ghost set does not follow the free list by itself** (R4). Forget the `proof { }` update and
  the pool is not well-formed; in `alloc` the error shows only as "assertion failed" (see Reading
  the verifier output).
- **`final(self)` in `ensures`** of a `&mut self` method: a bare `self` there is rejected before
  verification ("disambiguate by wrapping it in either `old` or `final`"). In `requires`, `self`
  and `old(self)` both mean the value at the start.
- **`release` splits on `x == b`** inside the assert forall: the released id is listed at the new
  last position (`before.len()`), every other id at its old index.
- **Conjuncts (1) no duplicates, (2) free ids, (3) used range and (5) count need no step** in any
  of the three functions. Only (4) cover does.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `s.contains(x)` | `assert(s[k] == x);` for the right index `k` | R1 |
| prove `forall x. P(x) ==> s.contains(x)` | `assert forall\|x: u32\| P(x) implies s.contains(x) by { assert(s[k(x)] == x); }` | R3 |
| use a known `s.contains(x)` | `let j = choose\|j: int\| 0 <= j < s.len() && s[j] == x;` | R2 |
| `x` still listed after a change | `choose` its old index `j`, then `assert(t[j] == x);` in the new list `t` | R2, W2 |
| update a ghost set field | `proof { self.g@ = self.g@.insert(v); }` / `.remove(v)` | R4 |
| keep a struct invariant across `&mut self` | `requires old(self).inv()` + `ensures final(self).inv()` | R5 |
| set size after insert / remove | known when `!s.contains(x)` / `s.contains(x)` is known | R6 |
| remember a sequence before a change | `let ghost before = self.free@;` | W2 |
| "every id below n is listed" after a loop | the loop invariant pins each entry, then R3 with the entry's index | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
