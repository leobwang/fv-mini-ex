# H017 · Insertion sort: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants,
`u64`, `Vec` and its view `v@`, `spec fn`, `proof fn`, `&mut` parameters with `old(v)` (the value at
the start) and `final(v)` (the value at the end) in contracts.
**New here:** multisets of sequences (`to_multiset`) and vstd's broadcast group for them,
`Vec::set`, lemma calls inside exec code, a loop guard that indexes and the `decreases` that ends
its `while` loop, invariants with two bound variables, `old(v)` in a loop invariant, what a caller
knows after a `&mut` call.

Words used below: the **multiset** of a sequence, `s.to_multiset()`, is its elements with how often
each occurs, ignoring order. Two sequences with the same multiset are permutations of each other.
`m.count(x)` is how often `x` occurs in `m`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H017` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the invariant, lemma call or broadcast group that supplies the missing fact |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | a lemma call in the body (R3), or a stronger invariant |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values, or start the loop at 0 (Traps) |
| precondition not satisfied (on `v[j - 1]`, `v[j]`, or a call) | an index may be out of bounds, or the callee's `requires` is not known there | a bounds invariant such as `j <= i < n` (R4), or the fact the callee needs |
| possible arithmetic underflow/overflow (on `j - 1`, `j + 1`) | an exec `+ -` on `usize` may leave its range | guard it (`j > 0 && …`) or bound it in the invariant (R4) |
| loop must have a decreases clause | a `while` loop without `decreases` | `decreases j` (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| Could not automatically infer triggers for this quantifier | Verus picks a **trigger** for each `forall`: a term with the bound variable whose appearance tells the verifier where to use the `forall`. It refuses when the index term with the bound variable sits next to the same index function applied to a term without it (`final(v)[k] <= final(v)[final(v).len() - 1]`); `final(v)[k] <= 5` is fine | rewrite the other side (`final(v)@.last()`) or mark a term `#[trigger]` |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`. For a
`&mut v` parameter, `final(v)` appears as `mut_ref_future(old(v))` and `old(v)` as
`mut_ref_current(old(v))`.

---

## Part 1 · `lemma_swap_multiset` (milestone)

Statement: exchanging `s[i]` and `s[j]`, written as two updates
`s.update(i, s[j]).update(j, s[i])`, gives a sequence with the same multiset as `s`.

### Multiset facts

**R1 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;`** changes the **context**: vstd's
facts about `to_multiset` become known in the scope (the function body). They say what `push`,
`remove`, `insert` and `update` do to the multiset, for example (to_multiset_update)
`s.update(i, x).to_multiset() == s.to_multiset().insert(x).remove(s[i])`, and relate it to `len`
and `contains`. Without the line the verifier knows nothing about `to_multiset`. Placeholders:
`s: Seq<u64>`, a position `i`, a new value `x` with `s[i] != x`.

| Experiment | Verifier |
|---|---|
| off R1 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `s.update(i, x).to_multiset().count(x) == s.to_multiset().count(x) + 1` |
| probe `assert(s.update(i, x).to_multiset() == s.to_multiset().insert(x).remove(s[i]));` | ✓ known |
| probe `assert(s.update(i, x).to_multiset().count(s[i]) + 1 == s.to_multiset().count(s[i]));` | ✓ known |

The milestone is two updates, so the same group gives it in one line.

## Part 2 · `insert_step` (milestone)

Statement: if `v[0..i]` is sorted, insert `v[i]` into it: afterwards `v[0..=i]` is sorted, the
multiset and the length are unchanged, and the entries after `i` are untouched.

### Writing into a Vec

**R2 · `v.set(i, x);`** changes the **context**: afterwards `v@` is the previous `v@` with position
`i` replaced, `v@ == (previous v@).update(i as int, x)`, and `v.len()` is unchanged. Exchanging two
entries takes both old values in temporaries first, then two sets (`slice::swap` is not supported).
After the two sets `v@` is exactly the two-update sequence of the milestone lemma. Placeholders:
`v: &mut Vec<u64>` with at least 2 entries, `last = v.len() - 1`.

| Experiment | Verifier |
|---|---|
| off R2 `v.set(0, y);` | ✗ postcondition `final(v)[0] == old(v)[old(v).len() - 1]` · ✘ `(mut_ref_future(old(v))).view().index(0) == (mut_ref_current(old(v))).view().index(spec_vec_len((mut_ref_current(old(v)))) - 1)` |
| probe `assert(v@ == old(v)@.update(0, y));` | ✓ known |
| probe `assert(v@ == old(v)@.update(0, y).update(last as int, x));` | ✓ known |

### Lemmas in exec code

**R3 · `proof { lemma(v@, …); }`** changes the **context**: exec code cannot call a `proof fn`
directly, so the call goes in a proof block. The lemma's `requires`, about `v@` as it is **now**,
become a goal, and its `ensures` become known. Call it **before** the sets: afterwards `v@` is a
different sequence, and the `requires` may be false. Placeholders: `v`, a position `i` with
`v[i] != x`, the lemma `r1_update_count` from R1.

| Experiment | Verifier |
|---|---|
| off R3 `proof { r1_update_count(v@, i as int, x); }` | ✗ postcondition `final(v)@.to_multiset().count(x) == old(v)@.to_multiset().count(x) + 1` |
| probe `proof { r1_update_count(v@, i as int, x); }` | ✗ precondition `s[i] != x,` · ✘ `!(tmp%.index(i) == x)` |

The probe is the same call placed after the set: there `v[i] == x`, so its `requires` fails.

### A loop guard that indexes

**R4 · `while j > 0 && v[j - 1] == v[j]`** changes the **goal list** like any loop, and the guard is
code with goals of its own: `j - 1` must not underflow, and `v[j - 1]`, `v[j]` must be in bounds.
`&&` short-circuits, so the right side runs only when `j > 0`. `j < v.len()` must come from the
invariant (the function's `requires` are not known inside the loop). `decreases j` proves the loop
ends. Placeholders: `v: &Vec<u64>`, a start position `i < v.len()`.

| Experiment | Verifier |
|---|---|
| probe `let bad = v[j - 1];` | ✗ overflow `let bad = v[j - 1];` · ✘ `0 <= j - 1` |
| off R4 `j <= i < v.len(),` | ✗ precondition `while j > 0 && v[j - 1] == v[j]` |
| off R4 `decreases j,` | ✗ termination `while j > 0 && v[j - 1] == v[j]` |

The probe reads `v[j - 1]` before the loop, where `j == i` may be 0: without the guard's `j > 0`
the subtraction itself fails. Without the invariant, both `v[j - 1]` and `v[j]` in the guard fail.
Without `decreases` Verus stops with "loop must have a decreases clause".

### Two bound variables

**R5 · `forall|a: int, b: int| 0 <= a <= b < i ==> v[a] <= v[b]`** in an invariant changes the
**goal list**: it must hold for every pair, and the verifier instantiates it at the pairs it needs.
Here, from `v[a] <= v[i - 1]` (the invariant at `a, i - 1`) and `v[i - 1] <= v[i]` (the check), it
gets `v[a] <= v[i]` for the new pairs: transitivity, without help. Conditions such as `a != j` in
front of `==>` leave pairs out. Placeholders: `v: &Vec<u64>`, the guide's `asc(s)` (every pair
`a <= b` in order).

| Experiment | Verifier |
|---|---|
| off R5 `forall\|a: int, b: int\| 0 <= a <= b < i ==> v[a] <= v[b],` | ✗ postcondition `ok == asc(v@),` · ✘ `asc(old(v).view())` |
| probe `assert(forall\|a: int\| 0 <= a < i ==> v[a] <= v[i as int]);` | ✓ known |

### The part that is not touched

**R6 · `old(v)` in a loop invariant** means `v` at the **start of the function**, so
`forall|k: int| i <= k < n ==> v[k] == old(v)[k]` changes the **goal list**: it carries "this part is
untouched" through every pass to the postcondition. Without it the loop forgets `old(v)`'s entries.
Placeholders: `v`, a bound `m <= v.len()`; the loop zeroes `v[0..m)`.

| Experiment | Verifier |
|---|---|
| off R6 `forall\|k: int\| i <= k < n ==> v[k] == old(v)[k],` | ✗ postcondition `forall\|k: int\| m <= k < final(v).len() ==> final(v)[k] == old(v)[k],` · ✘ `(mut_ref_future(old(v))).view().index(k) == (mut_ref_current(old(v))).view().index(k)` |

### Worked combinations

**W1 · R2 + R4:** one bubble pass: walk `j` from 0 to the end and exchange `v[j]` and `v[j + 1]`
when they are out of order, so the largest element ends last. Invariants: the length and the bound
`j < n` (R4), and "`v[j]` is the largest of `v[0..=j]`". Body: two temporaries, two sets (R2).

| Experiment | Verifier |
|---|---|
| off W1 `j < n,` | ✗ overflow `while j + 1 < n` · ✗ postcondition `forall\|k: int\| 0 <= k < final(v).len() ==> final(v)[k] <= final(v)@.last(),` · ✘ `j + 1 < 18446744073709551616` |
| off W1 `forall\|k: int\| 0 <= k <= j ==> v[k] <= v[j as int],` | ✗ postcondition `forall\|k: int\| 0 <= k < final(v).len() ==> final(v)[k] <= final(v)@.last(),` · ✘ `(mut_ref_future(old(v))).view().index(k) <= (mut_ref_future(old(v))).view().last()` |
| off W1 `v.set(j + 1, x);` | ✗ invariant maintained `forall\|k: int\| 0 <= k <= j ==> v[k] <= v[j as int],` |

**W2 · R1 + R3 + R6:** replace every 0 by 1 and count the replacements in `c`. The invariant relates
`v@`'s multiset to `old(v)@`'s (R6): the count of 1 grew by `c`. Before each set, R1's lemma on the
current `v@` (R3) says the set adds one 1.

| Experiment | Verifier |
|---|---|
| off W2 `v@.to_multiset().count(1) == old(v)@.to_multiset().count(1) + c,` | ✗ postcondition `final(v)@.to_multiset().count(1) == old(v)@.to_multiset().count(1) + c,` · ✘ `(mut_ref_future(old(v))).view().to_multiset().count(1) == (mut_ref_current(old(v))).view().to_multiset().count(1) + c` |
| off W2 `proof { r1_update_count(v@, i as int, 1); }` | ✗ invariant maintained `v@.to_multiset().count(1) == old(v)@.to_multiset().count(1) + c,` |

The milestone combines the two: W1's adjacent exchange, moving left instead of right, with a
compound guard (R4); W2's multiset invariant, kept by the swap lemma called before the sets (R3);
an untouched tail (R6); and an ordering invariant with two bound variables (R5) that leaves out the
pairs touching the moving position `j`.

## Part 3 · `insertion_sort`

Statement: afterwards `v` is sorted (`sorted`, every pair `i <= j` in order) and has the same
multiset as before.

### What a caller knows

**R7 · calling a fn that takes `&mut v`** changes the **context**: afterwards the caller knows
**only** the callee's `ensures`, with `old(v)` read as `v` before the call and `final(v)` as `v`
after. Whatever the caller's invariants need, even "the length did not change", must be in those
`ensures`. Placeholders: the helper `r7_zero_at(v, i)` that sets `v[i]` to 0, and its caller
`r7_clear`, a loop that zeroes all of `v`.

| Experiment | Verifier |
|---|---|
| off R7 `final(v).len() == old(v).len(),` | ✗ invariant maintained `v.len() == n,` · ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> v[k] == 0,` |
| off R7 `forall\|k: int\| 0 <= k < final(v).len() && k != i ==> final(v)[k] == old(v)[k],` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> v[k] == 0,` |

No new entries beyond R7: the outer loop's invariants are the length, `sorted_prefix(v@, i as int)`
(R5's shape, as a spec fn) and the multiset equal to `old(v)@`'s (R6). Each pass calls insert_step,
whose `ensures` give exactly those three for `i + 1`. After the loop `sorted_prefix(v@, n)` is
`sorted(v@)`.

## Traps

- **Start the outer loop at 0, not 1.** With `for i in 1..n` and an invariant `1 <= i`, Verus
  reports "invariant not satisfied before loop": the range may be empty (`n == 0`). Starting at 0
  costs nothing, since the empty prefix `v[0..0]` is sorted.
- **`to_multiset` is opaque without the broadcast group** (R1). Put the `broadcast use` line in the
  lemma that needs it.
- **Call the swap lemma before the sets** (R3). It is about `v@` at the moment of the call.
- **`j - 1` and `v[j]` in the guard need `j > 0` and `j < v.len()`.** `&&` short-circuits; the bound
  comes from the invariant, since the `requires` are forgotten inside the loop (R4).
- **insert_step's caller sees only its `ensures`** (R7): keep the length, the multiset and the
  sorted prefix in them, or the outer loop's invariants fail.
- **The ordering invariant must leave out position `j`.** While the moving element sits at `j`,
  `v[0..=i]` is not sorted; it is sorted once you skip `j`, and `v[j]` is smaller than everything
  to its right (R5).
- **A `forall` can lack a trigger** when the only index term with the bound variable sits next to
  one without it (`final(v)[k] <= final(v)[final(v).len() - 1]`): Verus refuses it. Write
  `final(v)@.last()` for the other side, or mark a term `#[trigger]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| facts about `s.to_multiset()` | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | R1 |
| overwrite one entry | `v.set(i, x);` (then `v@ == previous.update(i as int, x)`) | R2 |
| exchange two entries | `let x = v[i]; let y = v[j]; v.set(i, y); v.set(j, x);` | R2 |
| a lemma's fact about the current Vec | `proof { lemma(v@, …); }` before the sets | R3 |
| a guard that reads `v[j - 1]` | `while j > 0 && v[j - 1] … invariant j <= i < v.len() decreases j` | R4 |
| "every pair in order" | `forall\|a: int, b: int\| 0 <= a <= b < i ==> v[a] <= v[b]` | R5 |
| "this part is untouched" in a loop | `invariant forall\|k: int\| i <= k < n ==> v[k] == old(v)[k]` | R6 |
| keep facts across a `&mut` call | put them in the callee's `ensures` (`final(v).len() == old(v).len()`, …) | R7 |
| an adjacent-exchange pass | W1's loop: temporaries, two sets, an invariant about `v[j]` | W1 |
| a multiset fact kept through a loop | `invariant v@.to_multiset()… old(v)@.to_multiset()…`, lemma before each set | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
