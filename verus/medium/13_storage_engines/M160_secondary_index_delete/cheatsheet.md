# M160 · Keep a secondary index consistent on delete: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `Vec` and its view `v@`, `&mut` parameters with `old`/`final`, `spec fn`,
`forall`/`exists`. Firing a `forall` by mentioning its trigger (M157 R3) is used again here.
**New here:** `s.contains(x)` as a trigger (it stands for an `exists`), a search loop whose end is
in bounds because of a known `contains`, `Vec::remove` and how it shifts entries, uniqueness from a
strict order, `choose` to name a witness position, and `assert forall … by` over pairs.

**The heap file and its index (frozen in the exercise).** The heap file is
`heap: Vec<Option<(u64, u64)>>`. A record id (rid) is a position in it, and
`heap[rid] == Some((key, payload))` is a live row; `None` means no row (deleted). A **secondary
index** on key lists the live rows by key: `index: Vec<(u64, u32)>` of `(key, rid)` pairs, sorted
strictly by `pair_lt` (by key, then by rid), so a key can appear with several rids but no pair
appears twice. `consistent(heap, idx)` says: for every pair `(k, r)`, `idx.contains((k, r))` (some
position of `idx` holds it) exactly when `r < heap.len()`, `heap[r]` is `Some`, and its key
`(heap[r]->0).0` is `k`. `o is Some` says the `Option` `o` is a `Some(..)`, and `o->0` is the value
inside that `Some`: here the whole `(key, payload)` tuple, so `(o->0).0` is the key. Deleting
row `rid` must clear `heap[rid]` and take exactly the pair `(key, rid)` out of the index.

```
 heap   rid:  0              1        2              3
              Some((7, p0))  None     Some((3, p2))  Some((7, p3))
 index        (3, 2)  (7, 0)  (7, 3)          delete rid 0:  (3, 2)  (7, 3)
```

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M160` checks that.
To try a checkpoint on the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied (at `v.remove(j)`, pointing into `std_specs/vec.rs`) | `j < v.len()` is not known there | the fact that makes the search end in bounds: a known `contains` (R1) and the search invariant (R2) |
| postcondition not satisfied | what is known at the end does not imply that `ensures` clause | the step that supplies the fact (R1, R5), or a missing `requires` (R4) |
| assertion failed (on an `assert forall … by`) | for an arbitrary pair, the `<==>` is not proved. The tree marks ✘ on conjuncts of the `<==>`, but not reliably on one side only: with a backward step missing it marks the forward conjuncts too (W1) | find the open direction: at the end of each `if`, assert that direction's goal (a copy of the other side); the one that fails is open. Add the step inside that `if` (R5, R6) |
| assertion failed (on a plain `assert`) | the asserted fact is not known there | the step that would supply it |
| note: recommendation not met: cannot prove that there exists values that satisfy the condition of the choose expression | the `exists` behind a `choose` is not known, so the chosen `i` is an arbitrary `int` | assert the `contains` first (R1, R5) |
| note: recommendation not met (at `s[i]` in spec code) | not an error by itself: an index not known to be in range, printed beside a real error | it goes away with the real error's fix |
| note: function body check: not all errors may have been reported | Verus stopped listing failures for that function | fix the listed ones and rerun |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, `old(v)` and
`final(v)` of a `&mut` parameter as `mut_ref_current(old(v))` and `mut_ref_future(old(v))`, and
`(heap@[r]->0).0` as `heap.view().index(r).0.0`.

---

## Part 1 · `delete`

Statement: given a strictly sorted index consistent with the heap, and a live row `rid`, set
`heap[rid]` to `None` and change the index so that it is still strictly sorted and consistent with
the new heap:
`final(heap)@ == old(heap)@.update(rid as int, None)`, `strictly_sorted(final(index)@)`,
`consistent(final(heap)@, final(index)@)`.

### Finding the pair

**R1 · `assert(s.contains(a));`** changes the **context**. `consistent`'s `forall` has the trigger
`idx.contains((k, r))`: it is used only where a term `idx.contains(..)` appears. `contains` stands
for an `exists` (some position holds the value), and a goal that writes the `exists` out, or a
search that needs it, mentions no `contains` term. Asserting `s.contains(a)` fires the `forall` at
`a`: its right side is known, so the assert is proved, and afterwards the `exists` (a position that
holds `a`) is known. In the exercise, `index@.contains((key, rid))` fires `consistent` at
`(key, rid)`, whose right side the `requires` gives. Placeholders: `s: Seq<u16>` that holds exactly
the multiples of 5, `a` a multiple of 5.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|i: int\| 0 <= i < s.len() && s[i] == a);` | ✗ unknown |
| off R1 `assert(s.contains(a));` | ✗ postcondition `exists\|i: int\| 0 <= i < s.len() && s[i] == a,` |

The probe sits above the step, so it shows the gap the step closes.

**R2 · a search loop `while j < v.len() && v[j] != a`** changes the **goal list**: the invariant
`forall|t: int| 0 <= t < j ==> v[t] != a` says "`a` is at no position before `j`". When the loop
stops, either `j == v.len()` or `v[j] == a`. A known `v@.contains(a)` rules out the first: its
position is not before `j`, so `j < v.len()`. The `&&` reads `v[j]` only when `j < v.len()`, so the
read is in bounds. `decreases v.len() - j` ends the loop. In the exercise the value is the pair
`(key, rid)`: exec `!=` on a pair of integers compares both fields. Placeholders: `v: &Vec<u16>`,
`a: u16`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|t: int\| 0 <= t < j ==> v[t] != a,` | ✗ postcondition `j < v.len(),` · ✗ postcondition `v[j as int] == a,` · ✘ `j < spec_vec_len(old(v))` |
| probe `assert(j < v.len());` | ✓ known |

### Removing the pair

**R3 · `v.remove(j)`** changes the **context**. It requires `j < v.len()`. Afterwards
`v@ == old v@.remove(j)`: one entry shorter, entries before `j` unchanged, and entry `t` (`t >= j`) is
the old entry `t + 1`. Both per-entry facts are known with no step. `heap.set(rid as usize, None)`
then gives the heap clause the same way (`v.set`, ANNOTATION_EFFECTS). Placeholders:
`v: &mut Vec<u16>`, `j < old(v).len()`.

| Experiment | Verifier |
|---|---|
| off R3 `v.remove(j);` | ✗ postcondition `final(v).len() == old(v).len() - 1,` · ✗ postcondition `forall\|t: int\| j <= t < final(v).len() ==> final(v)[t] == old(v)[t + 1],` · ✘ `spec_vec_len((mut_ref_future(old(v)))) == spec_vec_len((mut_ref_current(old(v)))) - 1` |
| probe `assert(forall\|t: int\| 0 <= t < j ==> final(v)[t] == old(v)[t]);` | ✓ known |
| probe `assert(v[0] == old(v)[0]);` | ✗ unknown |

The last probe fails because `j` may be 0: then entry 0 is the old entry 1.

**R4 · a strict order in the `requires`** changes the **context**: two different positions hold
different values. So after removing position `j`, its value is gone: every remaining entry sat at
another position. There is nothing to write. The order also survives the remove with no step,
which is why `strictly_sorted(final(index)@)` needs nothing in the exercise. Placeholders: `v` with
`inc(v)` (strictly increasing), `j < old(v).len()`.

| Experiment | Verifier |
|---|---|
| off R4 `inc(old(v)@),` | ✗ postcondition `!final(v)@.contains(old(v)[j as int]),` |
| probe `assert(inc(v@));` | ✓ known |

### Proving consistency again

**R5 · `let i = choose|i: int| …;`** changes the **context**: from a known `contains` (an `exists`),
it names a position `i` that holds `x`, and nothing else about `i` is known. After a remove at `j`,
`x` sits at `i` when `i < j`, and at `i - 1` otherwise (`i != j`, since `x` is not the removed
value). Asserting the entry there supplies the witness for the new `contains`. `i` is a ghost value,
so the branch on it is proof code: `proof { … }` in the guide, the body of an `assert forall … by`
in the exercise. `i - 1` is already an `int`; only `j` (a `usize`) is compared as is. Placeholders:
`v`, `j`, and `x` in the old list but not at `j`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(v@[i] == x);` | ✗ postcondition `final(v)@.contains(x),` |
| off R5 `assert(v@[i - 1] == x);` | ✗ postcondition `final(v)@.contains(x),` |

**R6 · `assert forall|c: u8, n: u8| A(c, n) implies B(c, n) by { … }`** changes the **context**: it
proves `B` for an arbitrary pair `(c, n)` with `A` known, then the `forall` is known. Inside the
block the pair is in scope, so a step can name it: asserting `old(v)@.contains((c, n))` fires the
`requires`' `forall` (trigger: `contains` of a pair) at `(c, n)`, and the verifier finds the old
position of the pair by itself. For a `<==>`, write `#[trigger] t.contains((c, n)) <==> …` and prove
each direction in its own `if` (W1). In the exercise the right side is `consistent`'s over the new
heap: `r < heap.len() && heap@[r as int] is Some && (heap@[r as int]->0).0 == k`, where `r: u32`
needs `as int` as a `Seq` index. Placeholders: `v: &mut Vec<(u8, u8)>` holding exactly the pairs
with `c < n`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(old(v)@.contains((c, n)));` | ✗ assertion `v@.contains((c, n)) implies c < n` |

### Worked combination

**W1 · R1 + R2 + R3 + R4 + R5 + R6:** `v` lists exactly the multiples of 5, strictly increasing;
take the id `a` out. Assert `v@.contains(a)` (R1), search for its position (R2), remove it (R3).
Then prove the new membership rule with one `assert forall … <==> … by`, one `if` per direction:
forward by asserting the old `contains` (R6; R4 rules out `a` itself), backward by the same
assert, then `choose` of the old position and an assert at `i` or `i - 1` (R5). The backward
`contains` assert is R1's step again, so the guide tags it `// ◀ R1`: without it the `exists` behind
the `choose` is not known (a "recommendation not met" note at the `choose`), `i` is an arbitrary
`int`, and the shifted assert at `i` fails.

| Experiment | Verifier |
|---|---|
| off W1 `assert(v@.contains(a));` | ✗ precondition `v.remove(j);` · ✗ assertion `assert(old(v)@.contains(x));` |
| off W1 `forall\|t: int\| 0 <= t < j ==> v[t] != a,` | ✗ precondition `v.remove(j);` · ✗ assertion `assert(old(v)@.contains(x));` |
| off W1 `assert(old(v)@.contains(x));` | ✗ assertion `v@.contains(x) <==> (x % 5 == 0 && x != a)` · ✘ `x % 5 == 0` · ✘ `!(x == a)` |
| off R1 `assert(old(v)@.contains(x));` | ✗ assertion `v@.contains(x) <==> (x % 5 == 0 && x != a)` · ✗ assertion `assert(v@[i] == x);` |
| off W1 `assert(v@[i] == x);` | ✗ assertion `v@.contains(x) <==> (x % 5 == 0 && x != a)` · ✘ `(mut_ref_current(v)).view().contains(x)` · ✘ `x % 5 == 0` · ✘ `!(x == a)` |
| off W1 `assert(v@[i - 1] == x);` | ✗ assertion `v@.contains(x) <==> (x % 5 == 0 && x != a)` · ✘ `(mut_ref_current(v)).view().contains(x)` · ✘ `x % 5 == 0` · ✘ `!(x == a)` |

The last two rows: only a backward step is missing, yet the tree also marks the forward side's
conjuncts (`x % 5 == 0`, `!(x == a)`) ✘. The forward `if` is fine; asserting each direction's goal
at the end of its `if` shows which one is open.

The exercise is W1 with a pair `(key, rid)` in place of `a`, the key read from the heap, and a
second `&mut` Vec (the heap) whose slot is cleared.

## Traps

- **`contains` is a trigger, not a fact.** `consistent` says nothing about `(key, rid)` until a line
  mentions `index@.contains((key, rid))` (R1). Without it the search may run off the end, and
  `index.remove(j)` is "precondition not satisfied".
- **Each direction of the `<==>` needs its own `contains` term.** Inside the `assert forall`, the
  old `consistent` fires only on `old(index)@.contains((k, r))`: assert it in both `if`s (R6, R1).
- **After the remove, entries from `j` on moved down by one** (R3). The witness for a pair that was
  at old position `i > j` is `index@[i - 1]`, not `index@[i]` (R5).
- **Uniqueness comes from the strict order** (R4). With duplicates allowed, a second copy of
  `(key, rid)` would stay behind and break `consistent`. Nothing to write, but keep the
  `requires` in mind when a direction fails.
- **`old(index)@` and `old(heap)@`** are the values at entry, also in the body; `index@` and `heap@`
  are the current values.
- **Casts:** exec indexing takes `usize` (`heap[rid as usize]`, `heap.set(rid as usize, None)`); a
  `Seq` index in spec code takes `int` (`heap@[r as int]`), while `i - 1` with `i: int` already is one.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| fire a `contains`-triggered `forall` at one value | `assert(index@.contains((key, rid)));` | R1 |
| the row's key (exec indexes are `usize`) | `let key = heap[rid as usize].unwrap().0;` | R1 |
| find a value's position | `while j < v.len() && v[j] != a invariant forall\|t: int\| 0 <= t < j ==> v@[t] != a, decreases v.len() - j` | R2 |
| take entry `j` out; clear a slot | `v.remove(j);` (needs `j < v.len()`); `heap.set(rid as usize, None);` | R3 |
| the value at `j` is gone; order survives | nothing: the strict order in the `requires` | R4 |
| name the position of a known `contains` | `let i = choose\|i: int\| 0 <= i < s.len() && s[i] == x;` | R5 |
| witness after a remove at `j` | `if i < j { assert(t[i] == x); } else { assert(t[i - 1] == x); }` (`i - 1` is already `int`) | R5 |
| prove a membership rule for every pair | `assert forall\|k: u64, r: u32\| #[trigger] t.contains((k, r)) <==> R(k, r) by { if … { … } if … { … } }`, with `heap@[r as int]` in `R` | R6, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
