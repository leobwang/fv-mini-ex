# M045 · Merge two sorted Vecs: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R1's is
inside `mod r1_file_level`). Toggle its step, save, and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants,
`u32`/`u64`, `Vec` and its view `v@`, `Seq` and `subrange`, `spec fn`, `proof fn`, `assert(s =~= t)`.
**New here:** multisets of sequences (`s.to_multiset()`, `m1.add(m2)`, `m.insert(x)`) and the
`broadcast use` that teaches Verus about them, rewriting a prefix that grew, a `while` loop with two
cursors and its `decreases`, and the "everything so far is <= what comes next" invariant.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M045` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant or `assert` that supplies the missing fact (after a loop: the whole-prefix `=~=`, W1) |
| invariant not satisfied before loop | the invariant is false at the start | a fact needed at the start; for multisets, the `broadcast use` (R1) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | a step in the body (R2), a restated `requires` (R4), or a stronger invariant (R5) |
| loop must have a decreases clause | an exec `while` loop has no termination measure | `decreases e` after the invariants (R3) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function. Multiset equality shows up as `=~=` in a tree.

---

## Part 1 · `merge`

Statement: given two Vecs `a` and `b`, each sorted (every element `<=` every later one), return a
new Vec `r` that is sorted and holds exactly the elements of `a` and `b` together. "Exactly" is said
with **multisets**: a multiset is a set that counts repetitions, `s.to_multiset()` is the multiset
of a sequence `s` (how many times each value occurs in it), and `m1.add(m2)` adds the counts, so
`r@.to_multiset() == a@.to_multiset().add(b@.to_multiset())` says every value occurs in `r` as
often as in `a` and `b` together. `m.insert(x)` is `m` with one more `x`.

### Multisets of sequences

**R1 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;`** changes the **context**.
Written at file level (outside every fn), it holds in every function of the file, loop bodies
included: for every `s` and `x`, `s.push(x).to_multiset() == s.to_multiset().insert(x)` (one more
`x`), and `s.to_multiset().len() == s.len()` (so an empty sequence has the empty multiset). Verus
knows neither fact without it. In the guide a module stands in for the file. Placeholders: `x n: u32`,
`w: Vec<u32>` that gets `x` pushed `n` times.

| Experiment | Verifier |
|---|---|
| off R1 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ invariant on entry `w@.to_multiset().count(x) == i` · ✗ invariant maintained `w@.to_multiset().count(x) == i` |
| probe `assert(w@.to_multiset().len() == 0);` | ✓ known |

Both halves fail without it: at the start the verifier does not know the empty Vec has the empty
multiset, and in the body it does not know what `push` did to the multiset.

**R2 · `assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));`** changes the **context**.
R1 speaks about `push`, but a loop invariant speaks about prefixes `subrange(0, k)`, and
`to_multiset` does not see through `subrange`. Equal sequences have equal multisets, so first show
the longer prefix **is** the shorter one with `s[k]` pushed (element by element, `=~=`); then R1's
push fact applies to it.
Placeholders: `s: Seq<u8>`, `k: int` with `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.subrange(0, k + 1).to_multiset().len() == k + 1);` | ✓ known |
| off R2 `assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));` | ✗ postcondition `s.subrange(0, k + 1).to_multiset() == s.subrange(0, k).to_multiset().insert(s[k])` |

The probe shows that R1 alone already gives the size of the longer prefix's multiset; what it
cannot give is which element was added.

### The loop

**R3 · `while i < n || j < m` with `decreases n + m - i - j`** changes the **goal list**: an exec
`while` loop must terminate, so the verifier proves that `e` stays `>= 0` and shrinks on every pass.
With two cursors that each pass advances one of, the guard runs until **both** are done and the
measure is the work left. After the loop the negated guard (`i >= n && j >= m`) and the bounds in
the invariant give `i == n` and `j == m`. Placeholders: `n m: u32`, cursors `i j: u32`, counter
`c: u64`.

| Experiment | Verifier |
|---|---|
| off R3 `decreases n + m - i - j,` | ✗ termination `while i < n \|\| j < m` |
| probe `assert(i == n && j == m);` | ✓ known |

**R4 · loop isolation** changes the **context** inside a loop: the body and the invariant do
**not** see the function's `requires`, only the invariant and the loop's own facts. A quantified
precondition such as `ascending(v@)` that one pass of the body needs is restated in the invariant,
where it holds trivially at the start. Placeholders: `v: &Vec<u32>` with `v.len() > 0` and
`ascending(v@)`, the running maximum `m: u32`.

| Experiment | Verifier |
|---|---|
| off R4 `ascending(v@),` | ✗ invariant maintained `m == v[i - 1]` |
| probe `assert(v[i - 1] <= v[i as int]);` | ✓ known |

Without the restated order, the body cannot tell that the new element is the new maximum.

### Keeping the output sorted

**R5 · `forall|k: int| 0 <= k < w.len() ==> (i < v.len() ==> w[k] <= v[i as int])`** changes the
**goal list**: one more invariant to keep, "everything already in `w` is `<=` the next candidate
`v[i]`". In exchange, pushing the candidate keeps `ascending(w@)`. It is kept because the input is
ascending, so the next candidate is `>=` this one. The guard `i < v.len() ==>` is there because
`v[i]` means nothing once the input is used up (the invariant must also hold at the end, at
`i == v.len()`). Placeholders: `v: &Vec<u32>` ascending, `w: Vec<u32>` that keeps the even
elements of `v`.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|k: int\| 0 <= k < w.len() ==> (i < v.len() ==> w[k] <= v[i as int]),` | ✗ invariant maintained `ascending(w@)` |
| probe `assert(forall\|k: int\| 0 <= k < w.len() ==> w[k] <= v[i as int]);` | ✓ known |

The probe sits in the body, where `i < v.len()` holds, so the guard drops away there.

### Worked combinations

**W1 · R1 + R2:** split `v` into its even elements `ev` and its odd elements `od`, and prove that
together they hold exactly `v`'s elements. Invariant: the two outputs' multisets add up to the
multiset of the scanned prefix. Body: R2's `=~=` on the prefix that grows. After the loop the
scanned prefix is `v@.subrange(0, v.len())`, and one more `=~=` makes that `v@`.

| Experiment | Verifier |
|---|---|
| off W1 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ invariant on entry `ev@.to_multiset().add(od@.to_multiset()) == v@.subrange(0, i as int).to_multiset()` · ✗ invariant maintained `ev@.to_multiset().add(od@.to_multiset()) == v@.subrange(0, i as int).to_multiset()` |
| off W1 `ev@.to_multiset().add(od@.to_multiset()) == v@.subrange(0, i as int).to_multiset(),` | ✗ postcondition `res.0@.to_multiset().add(res.1@.to_multiset()) == v@.to_multiset()` |
| off W1 `assert(v@.subrange(0, i + 1) =~= v@.subrange(0, i as int).push(v[i as int]));` | ✗ invariant maintained `ev@.to_multiset().add(od@.to_multiset()) == v@.subrange(0, i as int).to_multiset()` |
| probe `assert(ev@.to_multiset().add(od@.to_multiset()) == v@.to_multiset());` | ✗ unknown |
| off W1 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `res.0@.to_multiset().add(res.1@.to_multiset()) == v@.to_multiset()` |

The probe sits just after the loop, before the whole-prefix `=~=`: the verifier knows the invariant
for `subrange(0, v.len())` but not yet that this prefix is `v@`.

**W2 · R4 + R5:** clamp an ascending `v` at `t` (`w[k]` is the smaller of `v[k]` and `t`); `w`
stays ascending. Invariant: `v`'s order restated (R4), and everything in `w` is `<= t` and `<=` the
next candidate (R5).

| Experiment | Verifier |
|---|---|
| off W2 `ascending(v@),` | ✗ invariant maintained `forall\|k: int\| 0 <= k < w.len() ==> w[k] <= t && (i < v.len() ==> w[k] <= v[i as int])` |
| off W2 `forall\|k: int\| 0 <= k < w.len() ==> w[k] <= t && (i < v.len() ==> w[k] <= v[i as int]),` | ✗ invariant maintained `ascending(w@)` |

The exercise combines the two with R3: two cursors, a multiset invariant over **two** consumed
prefixes like W1's over one, and an R5 bound against **both** remaining heads, each with its own
guard.

## Traps

- **`requires` are forgotten inside loops** (R4). Restate `sorted(a@)` and `sorted(b@)` in the
  invariant, or the heads invariant is "not satisfied at end of loop body": the verifier cannot
  see that the head after the one you pushed is at least as large.
- **Put the `broadcast use` at file level** (R1), outside every fn, as the solution does. Written
  inside a fn body it is not seen inside that fn's loop bodies, and the multiset invariant fails
  again "at end of loop body".
- **`to_multiset` does not see through `subrange`** (R2). Rewrite the prefix that grows as the
  shorter prefix with the head pushed, **before** advancing the cursor (afterwards `i` has changed).
- **Guard each head.** `a[i as int]` means nothing once `i == a.len()`; write
  `i < a.len() ==> r[k] <= a[i as int]` and the same for `b`, or the invariant is false at the end.
- **The two heads alone do not keep `r` sorted.** Without "every element of `r` is `<=` both
  remaining heads" (R5), `sorted(r@)` is "not satisfied at end of loop body".
- **Exec `while` loops need `decreases`** (R3); for two cursors the measure is the work left,
  `a.len() + b.len() - i - j`. A `for` loop needs none, but it cannot advance two cursors.
- **After the loop the prefixes are whole, but not yet the Vecs.** `a@.subrange(0, a.len() as int)`
  is `a@` only after an `=~=` assert (W1); without it the multiset postcondition fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| multiset facts for `push` and `len`, everywhere | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` at file level | R1 |
| the multiset of a prefix that grew | `assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));` | R2 |
| a loop over two Vecs | `while i < a.len() \|\| j < b.len() invariant … decreases a.len() + b.len() - i - j` | R3 |
| a `requires` fact inside the loop | restate it in the invariant | R4 |
| pushing keeps the output sorted | `invariant forall\|k: int\| 0 <= k < w.len() ==> (i < v.len() ==> w[k] <= v[i as int])` | R5 |
| the output holds exactly the consumed elements | `invariant w@.to_multiset() == s@.subrange(0, i as int).to_multiset()` (or a sum with `add`) | W1 |
| the whole prefix is the Vec | `assert(s@.subrange(0, s.len() as int) =~= s@);` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
