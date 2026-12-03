# M048 · Insert into sorted Vec: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`, `&mut` parameters with `old(v)` and `final(v)`.
**New here:** `s.to_multiset()` and the broadcast group that describes it, `Vec::insert` and its
`Seq::insert` view, index shifting, `assert forall` over pairs, a `while` guard with `&&` and
`decreases`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M048` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant, a `broadcast use` (R1) or an `assert` that supplies the missing fact |
| precondition not satisfied, pointing at `v.insert(i, x)` | the verifier does not know `i <= v.len()` there | keep `i <= v.len()` in the loop invariant (R5) or in `requires` (R2) |
| loop must have a decreases clause (or decreases not satisfied) | Verus cannot see that the `while` loop ends | `decreases v.len() - i` (R5) |
| assertion failed, pointing at an `assert forall` | for some pair the block did not prove the claim | a step inside the block for an arbitrary pair (R4) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | a stronger invariant, or a step in the body |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`. For a
`&mut` parameter, `mut_ref_current(old(v))` is `v` at the start of the function (`old(v)`) and
`mut_ref_future(old(v))` is `v` at the end (`final(v)`). `clip(nat, …)` is the verifier's cast of
an `int` back to `nat`.

---

## Part 1 · `insert_sorted`

Statement: `v` is sorted (`sorted(v@)`: every pair of positions `i < j` has `v[i] <= v[j]`).
Insert `x` so that `v` stays sorted, and so that its contents are the old contents plus one `x`:
`s.to_multiset()` is the multiset of `s`'s elements (each value with how often it occurs), and
`m.insert(x)` adds one occurrence of `x` to the multiset `m`.

### Multisets

**R1 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;`** changes the **context**: vstd's
facts about `s.to_multiset()` become known in this scope. Among them is `to_multiset_insert`:
`s.insert(i, a).to_multiset() == s.to_multiset().insert(a)`, one more `a` and the rest unchanged.
Without the line the verifier knows nothing about `to_multiset`. Placeholders: `s: Seq<u64>`, a
position `0 <= i <= s.len()`, values `a != b`.

| Experiment | Verifier |
|---|---|
| off R1 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `s.insert(i, a).to_multiset().count(b) == s.to_multiset().count(b),` |
| probe `assert(s.insert(i, a).to_multiset() == s.to_multiset().insert(a));` | ✓ known |
| probe `assert(s.insert(i, a).to_multiset().count(a) == s.to_multiset().count(a) + 1);` | ✓ known |

### Inserting into a Vec

**R2 · `v.insert(i, x);`** adds a **goal**, its precondition `i <= v.len()` (inserting right after
the last entry is allowed), and then changes the **context**: afterwards `v@` is the old `v@` with
`x` put at position `i`, `v@ == (v@ before).insert(i as int, x)`, so `v.len()` grew by one.
`let ghost before = v@;` names the contents before the call, so later asserts can talk about them.
Placeholders: `v: &mut Vec<u64>`, a position `i: usize`, the value `7`.

| Experiment | Verifier |
|---|---|
| off R2 `i <= old(v).len(),` | ✗ precondition `v.insert(i, 7);` · ✗ postcondition `final(v).len() == old(v).len() + 1,` · ✗ postcondition `final(v)[i as int] == 7,` |
| off R2 `v.insert(i, 7);` | ✗ postcondition `final(v).len() == old(v).len() + 1,` · ✗ postcondition `final(v)[i as int] == 7,` · ✘ `spec_vec_len((mut_ref_future(old(v)))) == spec_vec_len((mut_ref_current(old(v)))) + 1` |
| probe `assert(v@ == before.insert(i as int, 7));` | ✓ known |
| probe `assert(forall\|k: int\| 0 <= k < i ==> v[k] == before[k]);` | ✓ known |

Without the `requires`, the call's precondition fails, and the postconditions fail with it: a
failed precondition says nothing about what the call did.

### Index shifting

**R3 · `s.insert(i, x)[k]`** (index shifting) is already in the **context**: the verifier knows it
in three cases. Positions `k < i` hold `s[k]`, position `i` holds `x`, and positions `k > i` hold
`s[k - 1]`: everything from `i` on moves up by one. The verifier uses these facts for every position
a goal mentions. A goal that asks for **some** position (`contains`, an `exists`) needs the position
written down: assert the entry at it. Placeholders: `s: Seq<u64>`, `0 <= i <= j < s.len()`,
`x: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.insert(i, x)[j] == s[j]);` | ✗ unknown |
| off R3 `assert(s.insert(i, x)[j + 1] == s[j]);` | ✗ postcondition `s.insert(i, x).contains(s[j]),` |

The probe fails because `s[j]` has moved to position `j + 1`.

### Pairs

**R4 · `assert forall|a: int, b: int| P(a, b) implies Q(a, b) by { … }`** changes the **context**:
inside the block `a` and `b` are arbitrary with `P(a, b)` known, and the block proves `Q(a, b)`;
afterwards "for all `a, b`: `P(a, b) ==> Q(a, b)`" is known. That is how to prove a pairwise property
(sortedness, for example) when each pair needs its own step. In the guide the step is a call of
`lemma_tri_mono`, which needs induction, so the verifier does not know its fact unless it is
called. In the exercise R4 is only the fallback in case sortedness after the insert is not proved
automatically (the step would be an assert that names `s.insert(i as int, x)`); the reference
proof does not need it. Placeholders: a sorted `s: Seq<u64>`, `tri(n) = 0 + 1 + … + n`.

| Experiment | Verifier |
|---|---|
| probe `assert forall\|a: int, b: int\| 0 <= a < b < s.len() implies tri(s[a] as nat) <= tri(s[b] as nat) by { }` | ✗ unknown |
| off R4 `lemma_tri_mono(s[a] as nat, s[b] as nat);` | ✗ assertion `assert forall\|a: int, b: int\| 0 <= a < b < s.len() implies tri(s[a] as nat) <= tri(s[b] as nat) by {` |

### The scan

**R5 · `while i < v.len() && v[i] == 0` with `decreases v.len() - i`** changes the **goal list**.
`&&` evaluates its right side only when the left side is true, so the guard's own `i < v.len()`
makes `v[i]` safe, whatever the invariant says. In the body the guard is known; after the loop its
negation is: `i == v.len()` or `v[i] != 0`. The invariant `i <= v.len()` is what is known about `i`
after the loop: here the postcondition needs it, in the exercise `v.insert`'s precondition (R2).
`decreases` adds the goal "every pass makes `v.len() - i` smaller and it stays `>= 0`", so the loop
ends. Placeholders: `v: &Vec<u64>`, the position `i: usize`.

| Experiment | Verifier |
|---|---|
| off R5 `i <= v.len(),` | ✗ postcondition `i <= v.len(),` · ✘ `i <= spec_vec_len(old(v))` |
| off R5 `forall\|k: int\| 0 <= k < i ==> v[k] == 0,` | ✗ postcondition `forall\|k: int\| 0 <= k < i ==> v[k] == 0,` · ✘ `old(v).view().index(k) == 0` |
| off R5 `decreases v.len() - i,` | ✗ termination `while i < v.len() && v[i] == 0` |
| probe `assert(v[i as int] == 0);` | ✓ known |
| probe `assert(i == v.len() \|\| v[i as int] != 0);` | ✓ known |

### Worked combination

**W1 · R5 + R2 + R3 + R1:** put `y` right after the leading block of zeros of `w` and return where
it went. The scan (R5) finds the first non-zero position `p`; insert at `p` (R2); the entries from
`p` on are the old ones shifted up by one (R3, found by the verifier); the multiset gains one `y`
(R1).

| Experiment | Verifier |
|---|---|
| off W1 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `final(w)@.to_multiset().count(y) == old(w)@.to_multiset().count(y) + 1,` |
| off W1 `i <= w.len(),` | ✗ precondition `w.insert(i, y);` · ✗ postcondition `p <= old(w).len(),` |
| off W1 `forall\|k: int\| 0 <= k < i ==> w[k] == 0,` | ✗ postcondition `forall\|k: int\| 0 <= k < p ==> final(w)[k] == 0,` |

The exercise has the same shape with a different scan condition (`v[i] <= x`) and a different
property to keep (sortedness instead of "zeros first").

## Traps

- **Find the position first (one loop), then insert once.** Inserting inside the loop changes `v`
  under the scan and makes every invariant harder.
- **`i <= v.len()` must be in the invariant** (R5). Not for the guard (its own `i < v.len()` makes
  `v[i]` safe) but for after the loop: it is `v.insert`'s precondition (R2). `i <= v.len()`, not
  `i < v.len()`: inserting at the end is allowed, and it is where `x` goes when every entry is
  `<= x`.
- **Guard order matters.** `i < v.len() && v[i] <= x` reads `v[i]` only when `i < v.len()`; the other
  order reads `v[i]` before checking the bound: "precondition not satisfied" on `v[i]`.
- **A `while` loop needs `decreases`** (R5): here `v.len() - i`.
- **Without the broadcast group, `to_multiset` is opaque** (R1): the multiset postcondition fails
  even though nothing is wrong ("datatype is opaque here" in the tree).
- **After `v.insert`, `old(v)` still means `v` at the start of the function.** To name the contents
  just before the insert, snapshot them: `let ghost s = v@;` (R2).
- **Positions after the insertion point move up by one** (R3): the old `s[k]` is at `k + 1`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| facts about `s.to_multiset()` | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | R1 |
| insert `x` at position `i` | `v.insert(i, x);` with `i <= v.len()` known | R2 |
| name `v`'s contents before a change | `let ghost s = v@;` | R2 |
| the entry at `k` after inserting at `i` | `s.insert(i, x)[k]`: `s[k]` if `k < i`, `x` if `k == i`, `s[k - 1]` if `k > i` | R3 |
| prove a property of every pair | `assert forall\|a: int, b: int\| P(a, b) implies Q(a, b) by { … }` | R4 |
| scan while a condition holds | `while i < v.len() && C(v[i]) invariant i <= v.len(), … decreases v.len() - i { i += 1; }` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
