# M196 · One BPE merge pass: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entries **W1**, **W2** are `w1_fill` and `w2_twice_len`. Toggle its step, save, and watch the
same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `while` loops with
invariants and `decreases`, `u32`, `Vec` with `v@` and `push`, `spec fn`, `if`/`else`, and
`s.subrange(lo, hi)` (entries `lo .. hi - 1` of a `Seq`, as `int` bounds). **New here:** a `while`
loop whose index moves by 1 or 2, unfolding a front-peeling spec fn on a suffix
(`subrange` of a `subrange`), the remaining-work loop invariant, `map_values` + `flatten` and how
`flatten` unfolds, `q.drop_first()` (the `Seq` `q` without its first entry, the same as
`q.subrange(1, q.len() as int)`), a `proof fn` that inducts by calling itself.

**Domain words.** A *tokenizer* turns text (bytes) into a list of integer *ids* and back. In
*byte-pair encoding* (BPE) the *vocab* maps each id `t` to its bytes `vocab[t]`; ids `0..255` are
the single bytes, and each *merge rule* `(a, b) -> m` adds an id `m` whose bytes are
`vocab[a] + vocab[b]`. *Decoding* concatenates the bytes of every id in order. A rule's *rank* is
its position in the learned merge list. Encoding (GPT-2's `encoder.py`, Sennrich's `subword-nmt`)
repeatedly picks the lowest-rank rule whose pair occurs and runs one left-to-right *pass* of it,
which replaces every adjacent `a, b` by `m` without overlaps (after `a, b` is replaced, the scan
resumes after the `b`, so `a, a, a` under `(a, a)` gives `m, a`). The exercise proves one pass
correct as code and shows that it never changes the decoded bytes: the invariant every BPE encoder
relies on.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M196` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the `=~=` assert (R2, R3, R4) or the call (R5) that supplies the missing fact |
| invariant not satisfied before loop | the invariant is false at `i = 0` as far as the verifier knows | the `=~=` assert that makes the whole `Seq` a suffix from 0 (R3) |
| invariant not satisfied at end of loop body | one pass of the body does not give the invariant back | unfold the spec fn on the suffix (R2) by exactly the step the pass takes |
| precondition not satisfied, pointing at `v[i + 1]` (and into `std_specs/vec.rs`) | the index is not known to be `< v.len()` | test the bound first with `&&`, and keep `n == v.len()` in the invariant (R1) |
| a tree line ending in `datatype is opaque here` | a failed `==` between two `Seq`s; the tree cannot split it further | find the missing `=~=` step; the note is not a separate error |
| note: while loop: not all errors may have been reported | Verus stopped listing failures in that loop | fix the listed one and save again |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `w@` as `w.view()`, and `old(s)` for a
parameter `s` as passed in.

---

## Part 1 · `merge_pass`

Statement: return a new `Vec<u32>` `r` with `r@ == apply_merge(ids@, a, b, m)`: one
left-to-right pass that replaces every non-overlapping adjacent `a, b` by `m`.
`apply_merge` peels entries off the **front**: two (`a, b` becomes `m`) or one (kept).

### A loop that steps by 1 or 2

**R1 · `while i < n` with `invariant i <= n, n == v.len()`** changes the **goal list**. A `for`
loop knows `i < n` in its body and `i == n` after it by itself. A `while` loop whose index moves by
1 or by 2 knows only the guard and its invariant: `i <= n` with the negated guard gives `i == n`
after the loop, and `n == v.len()` restates the length, since loop isolation hides facts from
before the loop. A look-ahead read `v[i + 1]` goes after its bounds test: `&&` checks its right side
only when the left side holds. Placeholders: a shelf row `v: &Vec<u32>`, `n = v.len()`; the loop
skips the next slot when it is empty.

| Experiment | Verifier |
|---|---|
| off R1 `i <= n,` | ✗ postcondition `k == v.len()` |
| off R1 `n == v.len(),` | ✗ precondition `if i + 1 < n && v[i + 1] == 0 {` |
| probe `if v[i + 1] == 0 && i + 1 < n { }` | ✗ precondition `if v[i + 1] == 0 && i + 1 < n { }` |

### Unfolding the spec fn on a suffix

**R2 · `assert(s.subrange(i, n).subrange(1, n - i) =~= s.subrange(i + 1, n));`** changes the
**context**. A spec fn that peels off the front (`fill` in the guide, `apply_merge` in the
exercise) unfolds at the suffix `s.subrange(i, n)` into its first entry and the same fn on
`s.subrange(i, n).subrange(1, n - i)`, the suffix of the suffix. The verifier does not see by
itself that this is `s.subrange(i + 1, n)`; `=~=` compares the two entry by entry. To drop `k`
entries at once, write `.subrange(k, n - i)` and `s.subrange(i + k, n)`. Placeholders:
`s: Seq<u32>`, `0 <= i < s.len()`, `n = s.len()`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(s.subrange(i, s.len() as int).subrange(1, s.len() - i) =~= s.subrange(i + 1, s.len() as int));` | ✗ postcondition `fill(s.subrange(i, s.len() as int))` |

**R3 · `assert(s.subrange(0, s.len()) =~= s);`** changes the **context**: the whole `Seq`,
written as the suffix from 0, is the `Seq`. A loop that tracks "the part not scanned yet" as
`s.subrange(i, n)` needs this at `i = 0`. Placeholders: `s: Seq<u32>`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(s.subrange(0, s.len() as int) =~= s);` | ✗ postcondition `fill(s.subrange(0, s.len() as int)) == fill(s)` |

### Worked combination

**W1 · R1 + R2 + R3:** compute `fill` (restock: every empty slot `0` gets item `9`) in one loop
with the **remaining-work invariant**: what `w` holds, followed by `fill` of the part not scanned
yet, is `fill` of the whole row,
`w@ + fill(v@.subrange(i as int, n as int)) == fill(v@)`. R3 makes it true at `i = 0`. In the body
R2 unfolds `fill` on the suffix by the one entry this pass handles; `push` then moves that entry
from the right side of `+` to `w@` (the regrouping of `+` is automatic). At `i == n` the suffix is
empty and the invariant is the postcondition.

| Experiment | Verifier |
|---|---|
| off W1 `assert(v@.subrange(0, n as int) =~= v@);` | ✗ invariant on entry `w@ + fill(v@.subrange(i as int, n as int)) == fill(v@)` |
| off W1 `w@ + fill(v@.subrange(i as int, n as int)) == fill(v@),` | ✗ postcondition `w@ == fill(v@)` |
| off W1 `assert(v@.subrange(i as int, n as int).subrange(1, n - i) =~= v@.subrange(i + 1, n as int));` | ✗ invariant maintained `w@ + fill(v@.subrange(i as int, n as int)) == fill(v@)` |

`merge_pass` is W1 with R1's stride: in the pair branch the pass pushes `m` and consumes **two**
entries, so that branch's R2 assert drops two; the other branch is W1's. Its remaining-work
invariant has W1's shape, over `apply_merge` and the result `r`.

## Part 2 · `merge_preserves_decode`

Statement: if `vocab[m] == vocab[a] + vocab[b]`, then
`decode(vocab, apply_merge(ids, a, b, m)) == decode(vocab, ids)`, where
`decode(vocab, ids)` maps every id to its bytes (`map_values`) and concatenates them (`flatten`).
The `decreases ids.len()` in the frozen signature is there for the induction. The other four
`requires` (`a`, `b`, `m` and every id below `vocab.len()`) record the domain of a real tokenizer;
the proof never uses them, because `vocab[t]` in spec code has a value even out of range.

### How `flatten` unfolds

**R4 · `assert((seq![x] + t).map_values(f).drop_first() =~= t.map_values(f));`** changes the
**context**. `q.flatten()` is defined from the **front**: `q[0] + q.drop_first().flatten()`. So
`twice(seq![x] + t)` (with `twice(s) = s.map_values(f).flatten()`, `f(y) = [y, y]`) unfolds to
`[x, x]` followed by the flatten of the mapped `Seq` without its first entry, and `=~=` shows that
this mapped `Seq` is `t`'s. Write the closure the same way as in the spec fn
(`|y: u32| seq![y, y]`). Regrouping `p + (q + r)` as `(p + q) + r` needs no step.
Placeholders: an item code `x: u32`, a row `t: Seq<u32>`.

| Experiment | Verifier |
|---|---|
| off R4 `assert((seq![x] + t).map_values(\|y: u32\| seq![y, y]).drop_first() =~= t.map_values(\|y: u32\| seq![y, y]));` | ✗ postcondition `twice(seq![x] + t) == seq![x, x] + twice(t)` |
| probe `assert(twice(seq![x] + t) == seq![x] + (seq![x] + twice(t)));` | ✓ known |

For `decode` this is the helper the SKELETON names, `decode_cons`:
`decode(vocab, seq![x] + s) == vocab[x as int] + decode(vocab, s)`, with the closure
`|t: u32| vocab[t as int]`.

### Induction that follows the spec fn

**R5 · a recursive call `l(smaller);` in a `proof fn l` with `decreases`** changes the
**context**: afterwards `l`'s `ensures` at the smaller argument is known (the induction
hypothesis), and `decreases` makes the verifier check that the argument shrinks. Follow the spec
fn's cases: call the lemma in each case where the spec fn calls itself, on the same suffix.
Placeholders: a row `s: Seq<u32>`; `fill(s)` has the length of `s`.

| Experiment | Verifier |
|---|---|
| off R5 `r5_fill_len(s.subrange(1, s.len() as int));` | ✗ postcondition `fill(s).len() == s.len()` |

### Worked combination

**W2 · R4 + R5:** `twice(s)` has twice the length of `s`. R4's lemma speaks about
`seq![x] + t`, so first write `s` in that shape with `=~=` (`s =~= seq![s[0]] + rest`), then call
R4's lemma for the front entry and the lemma itself on `rest`.

| Experiment | Verifier |
|---|---|
| off W2 `w2_twice_len(rest);` | ✗ postcondition `twice(s).len() == 2 * s.len()` |
| off W2 `assert(s =~= seq![s[0]] + rest);` | ✗ postcondition `twice(s).len() == 2 * s.len()` |
| off W2 `r4_twice_cons(s[0], rest);` | ✗ postcondition `twice(s).len() == 2 * s.len()` |

`merge_preserves_decode` is W2 on both sides of its `ensures`, in `apply_merge`'s cases. In the
single case the output is `seq![ids[0]] + apply_merge(rest, …)` and the input is
`seq![ids[0]] + rest`: one `decode_cons` for each, plus the call on `rest`. In the pair case the
output starts with `m` (one `decode_cons`) and the input starts with `a` then `b`: write `ids`
with `=~=` so that `decode_cons` can peel it twice. `vocab[m] == vocab[a] + vocab[b]` from the
`requires` and the regrouping of `+` then close it.

## Traps

- **`n == ids.len()` is forgotten inside the loop** (R1, loop isolation), even though `n` never
  changes: without it `ids[i]` is "precondition not satisfied".
- **Bounds test first** (R1): `i + 1 < n && ids[i] == a && ids[i + 1] == b`. In the other order
  `ids[i + 1]` is read before its bound is known.
- **A `while` loop needs `i <= n` to end at `i == n`.** The index jumps by 2, so the step is safe
  only because the pair branch runs under `i + 1 < n`.
- **The suffix of a suffix is not the suffix** until `=~=` says so (R2). Drop as many entries as
  the branch consumes: 2 in the pair branch, 1 otherwise.
- **`apply_merge` scans from the front.** The invariant tracks the part not scanned yet,
  `ids@.subrange(i, n)`, not the part already done: the pass over a prefix is not a prefix of the
  pass (a prefix can end between `a` and `b`).
- **`flatten` and `map_values` do not unfold through `+` by themselves** (R4). Prove the
  `decode_cons` helper once, then use it on both sides.
- **Write `ids` in the helper's shape** (W2): `decode_cons` is about `seq![x] + s`, so assert
  that `ids` is its front entry `+` the rest before calling it. For two front entries, nest:
  each call peels one entry, and a flat `seq![a, b] + rest` leaves "postcondition not
  satisfied".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop whose index moves by 1 or 2 | `while i < n invariant i <= n, n == v.len(), … decreases n - i { … }` | R1 |
| read one entry ahead safely | `if i + 1 < n && v[i + 1] == … { … }` | R1 |
| unfold a front-peeling spec fn on the suffix from `i`, by `k` | `assert(s.subrange(i, n).subrange(k, n - i) =~= s.subrange(i + k, n));` | R2 |
| the whole `Seq` as the suffix from 0 | `assert(s.subrange(0, n) =~= s);` before the loop | R3 |
| "done so far + the rest's result == the whole result" | `invariant w@ + f(s.subrange(i as int, n as int)) == f(s),` | W1 |
| unfold `s.map_values(g).flatten()` at the front | `assert((seq![x] + t).map_values(g).drop_first() =~= t.map_values(g));` | R4 |
| induction on a `Seq` | `proof fn l(s) … decreases s.len() { if s.len() >= 1 { l(s.subrange(1, s.len() as int)); } }` | R5 |
| put a `Seq` in the shape a lemma needs | `assert(s =~= seq![s[0]] + rest);` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
