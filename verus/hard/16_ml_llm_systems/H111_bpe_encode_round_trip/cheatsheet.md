# H111 · BPE encode round trip: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entry **W1** is `w1_nonzero` with `w1_all`. Toggle its step, save, and watch the same errors
appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `for` and `while` loops
with invariants and `decreases`, `u8`/`u32`, `Vec` with `v@` and `push`, `spec fn`, `Seq`,
`subrange`, `=~=`, loop isolation (M037's R3). From the one-merge-pass exercise (M196): a spec fn
that peels a `Seq` from the front, `map_values` + `flatten` and the `decode_cons` helper, and a
`proof fn` that inducts by calling itself. **New here:** `deep_view()` of a `Vec<Vec<u8>>` and how
a push changes it, `clone` + `extend_from_slice`, a loop invariant about a **prefix** of the
input, a spec fn that recurses on a **count** (the number of rules) and the loop and induction
that follow it, peeling a `map_values` inside a function argument, and naming an unfolded shape so
a `forall` over its entries goes through.

**Domain words.** A *tokenizer* turns text (bytes) into a list of integer *ids* and back. In
byte-level *BPE* (byte-pair encoding) the *vocab* maps each id `t` to its bytes `vocab[t]`: ids
`0..255` are the single bytes, and the *merge list* is ranked, rule `r = (a_r, b_r)` adding the
id `256 + r` with bytes `vocab[a_r] + vocab[b_r]` (both parts must exist already, so
`a_r, b_r < 256 + r`). *Decoding* concatenates the bytes of every id. *Encoding* starts from the
byte ids of the text and applies the rules in rank order, each as one left-to-right *pass* that
replaces every adjacent `a_r, b_r` by `256 + r` without overlaps. The *round trip* is the
property every tokenizer needs: decoding an encoding gives the text back, and every id it emits
is in the vocab. This exercise applies each rule once, in rank order. GPT-2's encoder
(and subword-nmt's) instead repeats "merge every occurrence of the lowest-ranked adjacent pair
present", but here the two give the same ids when no pair is listed twice: a pass of rule `r`
leaves no adjacent `a_r, b_r` (the new id `256 + r` differs from both parts), and every pair formed
later contains an id `>= 256 + r`, which only rules of higher rank use, so the loop meets the ranks
in increasing order.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H111` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the `=~=` (R3, R5), the shape assert (R6) or the lemma call (W1) that supplies the missing fact |
| assertion failed, on an outer `v.deep_view() =~= before.push(…)` | the pushed entry's own `deep_view()` is not known to be its contents | the inner `=~=` on the pushed Vec first (R1) |
| invariant not satisfied at end of loop body | one pass does not give the invariant back | the outer `=~=` after a push (R1) |
| invariant not satisfied before loop | the invariant is false at the start as far as the verifier knows | an invariant of the loop before it that carries the missing fact (`vocab.len() == c`) |
| precondition not satisfied, at `v[a as usize]` (pointing into `std_specs/vec.rs`) | the index is not known to be in range | restate the `requires` that bounds it in the invariant (loop isolation) |
| precondition not satisfied, at a lemma call | the lemma's `requires` is not known there | the call (or fact) that establishes it, before this call (W1) |
| possible arithmetic underflow/overflow, on `256 + r` with two ✘ lines | `usize` arithmetic is checked at 32 and at 64 bits, and nothing bounds `r` | restate the length bound in the invariant (R4) |
| a tree line ending in `datatype is opaque here` | a failed `==` between two `Seq`s that the tree cannot split | find the missing `=~=` step; the note is not a separate error |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, `old(x)`
for a parameter `x` as passed in, `clip(nat, e)` for `e as nat`, and `tmp%` for a lemma argument it
named itself.

---

## Part 1 · `build_vocab`

Statement: from a well-formed merge list (`wf_merges`: at most 4096 rules, each rule's parts
already exist), return a `Vec<Vec<u8>>` whose `deep_view()` is exactly the vocab table:
`wf_vocab(merges@, vocab.deep_view())`. `deep_view()` turns the `Vec<Vec<u8>>` into the
`Seq<Seq<u8>>` the spec talks about.

### Pushing onto a `Vec<Vec<u8>>`

**R1 · `assert(t.deep_view() =~= …); v.push(t); assert(v.deep_view() =~= before.push(…));`**
changes the **context**. `v.deep_view()` is a `Seq` whose entry `k` is the inner Vec's own
`deep_view()`, a `Seq` built entry by entry: equal to the inner Vec's contents only after `=~=`.
So a push needs two `=~=` asserts: the **inner** one on the new Vec before the push (its
`deep_view()` is the bytes you mean), and the **outer** one after it (the new `deep_view()` is the
old one, kept in a `let ghost before = v.deep_view();`, with those bytes pushed). Placeholders: a
list of printed shelf labels `labels: Vec<Vec<u8>>`, every label two bytes long; the pushed label
is `[x, x]`.

| Experiment | Verifier |
|---|---|
| off R1 `assert(t.deep_view() =~= seq![x, x]);` | ✗ assertion `assert(out.deep_view() =~= before.push(seq![x, x]));` |
| off R1 `assert(out.deep_view() =~= before.push(seq![x, x]));` | ✗ postcondition `forall\|k: int\| 0 <= k < out.len() ==> out.deep_view()[k].len() == 2` · ✘ `out.deep_view().index(k).len() == 2` |

The exercise pushes in both of its loops, so it needs both asserts in each: `seq![c as u8]` in
the byte loop, `before[a as int] + before[b as int]` in the rules loop.

**R2 · `let mut t = v[i].clone(); t.extend_from_slice(v[j].as_slice());`** changes the
**context**: `clone` gives `t@ == v[i]@`, and `extend_from_slice` appends a copy of the slice, so
afterwards `t@ == v[i]@ + v[j]@`. Neither line borrows `v` mutably, so both read the same Vec, and
`t` is a new Vec you can push onto `v` afterwards. Reading an entry of the deep view needs no step:
`v.deep_view()[i] == v[i]@` is known when written as an `==` in an `assert`. Placeholders:
`labels: &Vec<Vec<u8>>`, indices `i, j` in range.

| Experiment | Verifier |
|---|---|
| off R2 `t.extend_from_slice(labels[j].as_slice());` | ✗ postcondition `t@ == labels[i as int]@ + labels[j as int]@` |
| probe `assert(labels.deep_view()[i as int] == labels[i as int]@);` | ✓ known |

### An invariant about a prefix of the input

**R3 · `invariant p(s.subrange(0, r as int))` and, after the loop,
`assert(s.subrange(0, n) =~= s);`** change the **goal list**. A loop that has handled the first
`r` entries of `s` keeps "the predicate holds of the prefix so far". Going from the prefix of
length `r` to `r + 1` needs no step: entries of a `subrange` are known. But after the loop the
invariant speaks about `s.subrange(0, n)`, and only `=~=` makes that `s` itself. Placeholders: a
recode plan `plan: &Vec<u32>` (at most 1000 steps) and `ok_plan(p)`: every step `r` recodes a code
below `1000 + r`.

| Experiment | Verifier |
|---|---|
| probe `assert(ok_plan(plan@));` | ✗ unknown |
| off R3 `assert(plan@.subrange(0, plan.len() as int) =~= plan@);` | ✗ postcondition `ok == ok_plan(plan@)` · ✘ `ok_plan(old(plan).view())` |

In the exercise the predicate takes two arguments: the rules seen so far and the table built so
far. The table's invariant is `wf_vocab` of those two, and it also gives the `vocab.len()` you
need to index `vocab[a]`. Before that loop, the byte loop's two invariants (length, and the
entries so far) make it true for the empty prefix of rules.

## Part 2 · `encode`

Statement: return the ids `encode_spec(merges@, s@)`: start from the byte ids of `s` and apply
the rules in rank order, one pass each. The given `merge_pass` does one pass. The milestone
`to_byte_ids` builds the starting ids with M037's R7 loop ("every entry pushed so far is right",
plus the length); its `ensures` is an `==` between two `Seq`s, which Verus proves entry by entry
by itself.

### A loop over a count

**R4 · `for r in 0..n invariant w@ == f(.., r as nat)` for a spec fn `f` that recurses on a
count** changes the **goal list**. `recoded(plan, s, k)` in the guide (`encode_k` in the exercise)
is defined from its value at `k - 1`. At the end of a pass the verifier unfolds it at `r + 1` one
level by itself, which is exactly the step the body took, so the invariant needs no extra assert.
The new code `(1000 + r) as u32` is computed in `usize`; the loop does not see the function's
`requires`, so restate the bound on `plan.len()`, or `1000 + r` may overflow. Placeholders: a
plan `plan: &Vec<u32>` (at most 1000 steps), a shelf row `v: &Vec<u32>`, and the given
`swap_pass`, which does one step.

| Experiment | Verifier |
|---|---|
| off R4 `plan.len() <= 1000,` | ✗ overflow `w = swap_pass(&w, plan[r], (1000 + r) as u32);` · ✘ `1000 + r < 4294967296` · ✘ `1000 + r < 18446744073709551616` |
| off R4 `w@ == recoded(plan@, v@, r as nat),` | ✗ postcondition `w@ == recoded(plan@, v@, plan.len() as nat)` |

`encode` is R4 with `merge_pass` in place of `swap_pass`, `to_byte_ids(s)` as the start, the
bound `merges.len() <= 4096` and the new id `(256 + r) as u32`. Its `ensures` uses
`encode_spec`, which is `encode_k` at `merges.len()`: the invariant at the end of the loop.

## Part 3 · `round_trip`

Statement: under `wf_vocab(merges, vocab)`, every id of `encode_spec(merges, s)` is below
`vocab.len()`, and `decode(vocab, encode_spec(merges, s)) == s`. The milestones split it: the
byte ids decode to `s` (`lemma_bytes_decode`), a pass keeps the ids in range
(`lemma_merge_keeps_range`), and both facts hold after every number of rules `k`
(`lemma_round_trip_k`). The given `merge_preserves_decode` does the decode step of each rule.

### Peeling a `map_values`

**R5 · `assert(s.map_values(f) =~= seq![f(s[0])] + rest.map_values(f));`** changes the
**context**. A helper like `twice_cons` in the guide (`decode_cons` in the exercise) speaks about
`seq![x] + t`. A mapped `Seq` gets that shape only by `=~=`, with `rest = s.subrange(1, s.len())`.
The automatic entry-by-entry `==` of an `ensures` does not help here: the equality sits inside a
function argument (`twice(…)`, `decode(vocab, …)`). After the `=~=`, call the helper on the
shape. Placeholders: label bytes `s: Seq<u8>` (nonempty), `wide(s)` the long (`u64`) item codes `100 + x`,
`twice(c)` every code listed two times.

| Experiment | Verifier |
|---|---|
| off R5 `assert(wide(s) =~= seq![(100 + s[0]) as u64] + wide(rest));` | ✗ postcondition `twice(wide(s)) == seq![(100 + s[0]) as u64, (100 + s[0]) as u64] + twice(wide(s.subrange(1, s.len() as int)))` |
| off R5 `twice_cons((100 + s[0]) as u64, wide(rest));` | ✗ postcondition `twice(wide(s)) == seq![(100 + s[0]) as u64, (100 + s[0]) as u64] + twice(wide(s.subrange(1, s.len() as int)))` |

`lemma_bytes_decode` is R5 plus the recursive call on `rest`: `byte_ids(s)` is the id of `s[0]`
followed by `byte_ids(rest)`, `decode_cons` peels it, and `vocab[s[0]] == [s[0]]` comes from the
`requires`. The empty `s` needs nothing.

### A `forall` over the entries of an unfolded spec fn

**R6 · `assert(f(s) == seq![e] + f(rest));`** (the unfolded shape of the case, named) changes the
**context**. The goal "every entry of `f(s)` is …" needs entry `i` of `f(s)` to be entry `i - 1`
of `f(rest)`, where the recursive call's `forall` (the induction hypothesis) applies. Without the
named shape the verifier does not make that connection (measured: the `ensures` fails with the
call alone). Write the shape exactly as the spec fn's branch builds it. Placeholders: a shelf row
`s: Seq<u32>` with no `0` code, a swap `x -> y` with `y != 0`.

| Experiment | Verifier |
|---|---|
| off R6 `r6_keeps_nonzero(rest, x, y);` | ✗ postcondition `forall\|i: int\| 0 <= i < swap_code(s, x, y).len() ==> swap_code(s, x, y)[i] != 0` |
| off R6 `assert(swap_code(s, x, y) == seq![if s[0] == x { y } else { s[0] }] + swap_code(rest, x, y));` | ✗ postcondition `forall\|i: int\| 0 <= i < swap_code(s, x, y).len() ==> swap_code(s, x, y)[i] != 0` |

`lemma_merge_keeps_range` is R6 over `apply_merge`'s three cases: two entries peeled (the new id
`m` in front) or one (`ids[0]` in front), each with the call on its `rest` and its own shape assert.

### Worked combination

**W1 · R4's count + R6's lemma:** induction on the number of steps `k`. State the property after
**every** `k <= plan.len()` with `decreases k`: then the recursive call at `k - 1` is the
induction hypothesis, and one call of R6's lemma on `recoded(plan, s, k - 1)` does the step to
`k`. A second lemma calls the general one at `k = plan.len()`. The order matters: R6's lemma
`requires` what the call at `k - 1` gives.

| Experiment | Verifier |
|---|---|
| off W1 `w1_nonzero(plan, s, (k - 1) as nat);` | ✗ precondition `r6_keeps_nonzero(recoded(plan, s, (k - 1) as nat), plan[k - 1], (1000 + k - 1) as u32);` |
| off W1 `r6_keeps_nonzero(recoded(plan, s, (k - 1) as nat), plan[k - 1], (1000 + k - 1) as u32);` | ✗ postcondition `forall\|i: int\| 0 <= i < recoded(plan, s, k).len() ==> recoded(plan, s, k)[i] != 0` |
| off W1 `w1_nonzero(plan, s, plan.len());` | ✗ postcondition `forall\|i: int\| 0 <= i < recoded(plan, s, plan.len()).len() ==> recoded(plan, s, plan.len())[i] != 0` |

`lemma_round_trip_k` is W1 carrying **two** facts at once, because each needs the other: the
decode step (`merge_preserves_decode`) requires every id of the previous encoding to be in the
vocab, which is the range fact at `k - 1`. The base case `k == 0` is `lemma_bytes_decode`. Then
`round_trip` calls it at `k = merges.len()`, where `256 + k` is `vocab.len()`.

## Traps

- **Two `=~=` per push onto a `Vec<Vec<u8>>`** (R1). The outer one alone fails with "assertion
  failed": the pushed Vec's `deep_view()` is not its contents until the inner `=~=`.
- **Take `before = vocab.deep_view()` before the push**, and state the inner `=~=` in terms of
  `before[a]`, `before[b]` (the entries the clone and the extend read), not of `vocab` after it.
- **The table's invariant is about a prefix of `merges`** (R3), and the byte loop must leave a
  table that satisfies it for the empty prefix: its length invariant `vocab.len() == c` is needed
  for that, not only for its own loop.
- **`requires` are forgotten inside loops.** Restate `wf_merges(merges@)` in the rules loop (it
  puts `a`, `b` below `vocab.len()`) and `merges.len() <= 4096` in `encode`'s loop (for
  `256 + r`).
- **The prefix of length `n` is not the Seq** until `=~=` says so (R3), after the rules loop.
- **`byte_ids(s)` is not `seq![…] + byte_ids(rest)` by itself** (R5): it sits inside `decode(…)`,
  so the automatic `==` of an `ensures` does not reach it.
- **A `forall` over the entries of `apply_merge(ids, …)`** needs the case's shape named (R6), as
  well as the call on `rest`.
- **Prove the round trip for every `k`, not only for `merges.len()`** (W1). The decode step needs
  the range fact of the step before, so one lemma carries both.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the `Seq<Seq<u8>>` of a `Vec<Vec<u8>>` | `v.deep_view()` (entry `k` is `v[k]@` once written as `==` in an `assert`) | R2 |
| push a new `Vec<u8>` and know the new deep view | `let ghost before = v.deep_view(); assert(t.deep_view() =~= X); v.push(t); assert(v.deep_view() =~= before.push(X));` | R1 |
| a copy of entry `i` followed by entry `j` | `let mut t = v[i].clone(); t.extend_from_slice(v[j].as_slice());` | R2 |
| a loop that keeps a predicate of the input's prefix | `invariant p(s@.subrange(0, r as int), …)`, then `assert(s@.subrange(0, n as int) =~= s@);` | R3 |
| compute a spec fn that recurses on a count | `for r in 0..n invariant bound restated, w@ == f(.., r as nat) { w = step(&w, …); }` | R4 |
| peel a mapped `Seq` inside a function argument | `assert(s.map_values(f) =~= seq![f(s[0])] + rest.map_values(f));` then the `_cons` helper | R5 |
| a `forall` over the entries of a front-peeling spec fn | the call on `rest`, then `assert(f(s) == seq![e] + f(rest));` | R6 |
| induction on a count, then the instance | `proof fn l(.., k: nat) requires k <= n … decreases k { if k > 0 { l(.., (k - 1) as nat); step_lemma(…); } }`, then `l(.., n)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
