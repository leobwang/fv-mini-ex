# H132 · Stream compaction scatter is race-free: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn`, `while` loops with invariants and `decreases`,
`&mut` parameters with `old`/`final`, a `mod` with private fields. M037 (*Prefix sums*): a
recursive spec fn that peels off the last element, and
`assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));` to unfold it on a prefix. M230
(*vectorAdd launch writes each output once*): the `gmem` buffer whose closed `data()`/`writes()`
change only through `store`, and the "exactly once" counter split into a done part (count 1) and
an untouched part (count 0). H127 (*2D ragged tiling covers the matrix once*):
`#[verifier::loop_isolation(false)]`, and lemma calls in `proof { }` blocks inside a frozen
kernel. **New here:** `Seq::filter` and `reveal(Seq::filter)`; induction lemmas, on
`s.drop_last()` and on the distance between two prefix ends; a write counter split at a spec value
(`cnt` of the prefix) instead of the loop index; `#[verifier::spinoff_prover]`.

**Symbols.** `x` is the input, `n = x.len()`, and `x[0..i)` is the prefix `x@.subrange(0, i)` (the
first `i` elements). `keep(v) = v > 0` is the flag. `cnt(s)` is the number of kept elements of
`s`; `kept(s) = s.filter(keep)` is the sequence of kept elements of `s` in their order, so
`kept(x@)` is the compacted output. `pos` is the output of an **exclusive scan** of the flags:
`pos[i] = cnt(x[0..i))`, the number of kept elements before `i` (exclusive: `x[i]` itself is not
counted). The **scatter** is the kernel in which thread `i` stores `out[pos[i]] = x[i]` when
`keep(x[i])`. A **write-write race** is two threads storing to one slot in the same launch; with
`out.writes()[k] == 1` for every slot, there is none.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H132` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (on a lemma's `ensures`) | the body does not give that clause: an unfolding, a recursive call or a lemma call is missing | the step of R1–R4 the skeleton names |
| `datatype is opaque here` under `note: diagnostics via expansion` | the clause needs the body of an opaque spec fn, here `Seq::filter` | `reveal(Seq::filter);` earlier in the same block (R1) |
| precondition not satisfied (at `out.store`, on `i < old(self).data().len()`) | the slot `pos[i]` is not known to lie inside `out` | the in-range fact of Part 4 for the whole input, and the prefix `x[0..n)` seen as `x@` |
| invariant not satisfied at end of loop body | one pass of the body does not keep the invariant: a missing fact about the next prefix | the lemma calls in the loop's proof block (W3) |
| invariant not satisfied before loop | the invariant is false when the loop starts | check it at `i = 0`: the prefix `x[0..0)` is empty, so its `cnt` is 0 |
| Resource limit (rlimit) exceeded | the solver gave up, often because of state left over from a failed proof earlier in the file | fix the earlier failure first; the kernel's `#[verifier::spinoff_prover]` keeps it out of the way |
| not all errors may have been reported | Verus stopped at the first failures in that function | fix them and run again; later failures show up then |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall` (the `pos` requires, an invariant), not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes every parameter as `old(x)`, even by-value ones such as `old(s)`, and a
`nat` sum as `clip(nat, …)`.

---

## Part 1 · `lemma_step` (milestone)

Statement: for `0 <= i < s.len()`, `cnt` of the prefix `s[0..i+1)` is `cnt(s[0..i))` plus one
when `s[i]` is kept, and `kept(s[0..i+1))` is `kept(s[0..i))` with `s[i]` pushed when it is kept,
else unchanged.

### Unfolding a filter

**R1 · `reveal(Seq::filter);`** changes the **context**. `Seq::filter` is opaque: its body is
unknown until this line, and from there to the end of the block `s.filter(p)` unfolds one level,
to `s.drop_last().filter(p)` with `s.last()` pushed when `p(s.last())`. Without it only vstd's
default facts about filters are known: the filter is no longer than `s`, every entry of it
satisfies `p`, and every element of `s` that satisfies `p` is contained in it. Those say nothing
about the order or the exact length. Placeholders: a byte string `s: Seq<u8>`, `strip(s)` = `s`
without its spaces (byte 32).

| Experiment | Verifier |
|---|---|
| probe `assert(strip(s).len() <= s.len());` | ✓ known |
| off R1 `reveal(Seq::filter);` | ✗ postcondition `strip(s) == if s.last() != 32 { strip(s.drop_last()).push(s.last()) } else { strip(s.drop_last()) },` |

### Unfolding on a prefix

**R2 · `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));`** changes the
**context**, as in M037. A spec fn that peels off the last element unfolds `f(s[0..i+1))` to a fact
about `s[0..i+1).drop_last()`; the `=~=` (element by element) tells the solver that this is
`s[0..i)`. Placeholders: `nsp(s)` = the number of spaces in `s`, peeling off the last byte.

| Experiment | Verifier |
|---|---|
| off R2 `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));` | ✗ postcondition `nsp(s.subrange(0, i + 1)) == nsp(s.subrange(0, i))` |

### Worked combination: one byte more

**W1 · R1 + R2:** `strip(s[0..i+1))` from `strip(s[0..i))`. The reveal unfolds the filter on
`s[0..i+1)`, and the `=~=` makes that prefix's `drop_last()` the shorter prefix. Each alone is not
enough. `lemma_step`'s `kept` clause is this pattern; its `cnt` clause needs only R2, since `cnt`
is not opaque.

| Experiment | Verifier |
|---|---|
| off W1 `reveal(Seq::filter);` | ✗ postcondition `strip(s.subrange(0, i + 1)) == if s[i] != 32` |
| off W1 `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));` | ✗ postcondition `strip(s.subrange(0, i + 1)) == if s[i] != 32` |

## Part 2 · `lemma_kept_len` (milestone)

Statement: `kept(s).len() == cnt(s)`: the compacted sequence has one entry per kept element.

### Induction on a sequence

**R3 · a recursive call on `s.drop_last()`, with `decreases s.len()`,** changes the **context**:
the call is the induction hypothesis, the lemma's `ensures` for the shorter sequence. Verus checks
that `s.drop_last()` is shorter (the call sits under `s.len() > 0`). A non-opaque spec fn unfolds
one level by itself, and the call supplies the rest. Placeholders: `nsp(s) <= s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(nsp(s.drop_last()) <= s.drop_last().len());` | ✗ unknown |
| off R3 `r3_induct(s.drop_last());` | ✗ postcondition `nsp(s) <= s.len(),` |

The probe sits just before the call: there, the fact for the shorter sequence is not yet known.

### Worked combination: an identity by induction

**W2 · R1 + R3:** every byte is either kept by `strip` or counted by `nsp`, so
`strip(s).len() + nsp(s) == s.len()`. The filter must unfold one level at each step, so the
reveal comes first, then the recursive call. `lemma_kept_len` has the same shape with `kept` and
`cnt`.

| Experiment | Verifier |
|---|---|
| off W2 `reveal(Seq::filter);` | ✗ postcondition `strip(s).len() + nsp(s) == s.len(),` |
| off W2 `w2_split(s.drop_last());` | ✗ postcondition `strip(s).len() + nsp(s) == s.len(),` |

## Part 3 · `lemma_cnt_mono` (milestone)

Statement: for `0 <= i <= j <= s.len()`, `cnt(s[0..i)) <= cnt(s[0..j))`.

### Induction on the distance between two prefix ends

**R4 · `decreases j - i` with a recursive call at the end `j - 1`** changes the **context**: the
call is the hypothesis for the shorter distance, and a one-element lemma at `j - 1` (here R2's
`r2_prefix`) carries it from `s[0..j-1)` to `s[0..j)`. The spec fn does not unfold on `s[0..j)` by
itself, since `s[0..j)` is not written as something's `drop_last()`. Both calls go under `i < j`;
when `i == j` there is nothing to prove. Placeholders: the spaces between two ends,
`nsp(s[0..j)) <= nsp(s[0..i)) + (j - i)`.

| Experiment | Verifier |
|---|---|
| off R4 `r4_gap(s, i, j - 1);` | ✗ postcondition `nsp(s.subrange(0, j)) <= nsp(s.subrange(0, i)) + (j - i),` |
| off R4 `r2_prefix(s, j - 1);` | ✗ postcondition `nsp(s.subrange(0, j)) <= nsp(s.subrange(0, i)) + (j - i),` |

In the exercise the one-element lemma is your `lemma_step`.

## Part 4 · `lemma_cnt_strict` (milestone)

Statement: for `0 <= i < j <= s.len()` with `keep(s[i])`, `cnt(s[0..i)) < cnt(s[0..j))`.

This is the race-freedom fact, and it needs no new entry: two calls of your earlier lemmas. Read it
twice. With `j` the index of a later kept thread, it says `pos[i] < pos[j]`: two kept threads never
get the same slot. With `j = n`, it says `pos[i] < cnt(x[0..n))`: thread `i`'s slot is inside
`out`, which is what `store` requires (once `x[0..n)` is seen to be `x@`). Element `i` itself adds
one (Part 1), and the elements after it cannot take that away (Part 3); choosing the prefix ends
for those two calls is the step to think about.

## Part 5 · `compact_scatter`

Statement: the frozen scatter stores `x[i]` at `pos[i]` for every kept `i`. Afterwards
`out.data() == kept(x@)`, and every slot `k < cnt(x@)` was written exactly once. You fill the
invariant gap and two proof blocks.

### Worked combination: a cursor that is a spec value

**W3 · W1 + M230's split:** copy the non-space bytes of `src` onto a tape, in order, with a cursor
`j`. After `i` bytes the cells written so far are exactly `0 .. j-1`, where `j` is the length of
`strip(src[0..i))`, and they hold `strip(src[0..i))`. So the write counter splits at `j`, not at
`i` as in M230, and the values are compared with the filter of the prefix. A proof block calls W1
at `i`, which says what `strip` of the next prefix is. After the loop the prefix `src[0..n)` must
be seen to be `src@`. The tape is as long as `src`, so `put`'s index needs only `j <= i < n`, which
vstd's default filter facts give (the probe). Placeholders: `src: &Vec<u8>`, `t: &mut Tape` with
closed `cells()` and `marks()`.

| Experiment | Verifier |
|---|---|
| off W3 `j == strip(src@.subrange(0, i as int)).len(),` | ✗ precondition `t.put(j, src[i]);` · ✗ overflow `j = j + 1;` · ✗ postcondition `final(t).cells()[k] == strip(src@)[k],` · ✘ `tmp% < (mut_ref_current(tmp%)).cells().len()` |
| off W3 `forall\|k: int\| 0 <= k < n ==> t.marks()[k] == if k < j { 1nat } else { 0nat },` | ✗ postcondition `final(t).marks()[k] == if k < strip(src@).len() { 1nat } else { 0nat },` |
| off W3 `forall\|k: int\| 0 <= k < j ==> t.cells()[k] == strip(src@.subrange(0, i as int))[k],` | ✗ postcondition `final(t).cells()[k] == strip(src@)[k],` |
| off W3 `w1_strip_step(src@, i as int);` | ✗ invariant maintained `j == strip(src@.subrange(0, i as int)).len(),` · ✗ invariant maintained `0 <= k < j ==> t.cells()[k] == strip(src@.subrange(0, i as int))[k],` |
| probe `assert(j <= i);` | ✓ known |
| off W3 `assert(src@.subrange(0, n as int) =~= src@);` | ✗ postcondition `final(t).marks()[k] == if k < strip(src@).len() { 1nat } else { 0nat },` · ✗ postcondition `final(t).cells()[k] == strip(src@)[k],` |

Without the cursor's meaning nothing bounds `j`: `put`'s index and `j + 1` both fail.

The exercise differs in three places. Its cursor is not a variable: thread `i` uses `pos[i]`, and
the `requires` says what it equals, so the split point is a spec value. W3 kept `j == ….len()` as
an invariant; here one of your milestones has to supply that link. Its buffer is not as long as
`x` but exactly `cnt(x@)`, so the default facts do not put the slot inside it (Part 4 does). And
the store sits inside the mask `x[i] > 0`, the same test as `keep(x[i])`: a lemma that requires
`keep` can be called only under that test, and a proof block may contain an `if`.

## Traps

- **`Seq::filter` is opaque.** `kept(s)` is an open spec fn, but its body is a filter, and that
  unfolds only after `reveal(Seq::filter);` (R1). A reveal in one branch of an `if` is missing on
  the path through the other branch, so a goal after the `if` does not have it.
- **The default filter facts are weak.** vstd knows `kept(s).len() <= s.len()` and that kept
  entries are kept, but not `kept(s).len() == cnt(s)` or where an entry sits. Those are your
  lemmas.
- **A prefix's last element is not unfolded by itself.** `cnt(x@.subrange(0, i + 1))` unfolds only
  after the `=~=` of R2, and an induction over the end `j` needs the one-element lemma at `j - 1`
  (R4).
- **The prefix `x[0..n)` is not `x@` until you say so.** Your lemmas speak of prefixes,
  `cnt(x@.subrange(0, j))`; the store and the ensures speak of `cnt(x@)`. Say so with W3's
  last step, written for `x`, in both proof blocks.
- **The data ensures needs no `=~=` of its own.** `final(out).data() == kept(x@)` is a `==`
  between sequences written in the `ensures`, so Verus proves it element by element (see
  `ANNOTATION_EFFECTS.md`): equal lengths and equal entries suffice. An extra
  `assert(out.data() =~= kept(x@));` after the loop is harmless but proves nothing new.
- **The counter splits at `cnt(x[0..i))`, not at `i`.** Slot `k` and thread `i` are different
  indices: the filled slots after `i` threads are `0 .. cnt(x[0..i))-1`. M230's `k < i` split is
  false here.
- **The ghost counter has type `nat`.** Write the counter invariant as
  `if … { 1nat } else { 0nat }`.
- **`pos[i] as usize` needs nothing.** A `u32` always fits a `usize` in Verus, so the cast keeps the
  value.
- **A failed lemma can make the kernel run out of resources.** Verus checks the fns of a file in one
  solver, one after another. With a broken `lemma_cnt_mono` above it, the kernel without
  `#[verifier::spinoff_prover]` reports "Resource limit (rlimit) exceeded" although its own proof
  is fine. The attribute checks the kernel in a fresh solver; keep it.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a filter one level | `reveal(Seq::filter);` (to the end of the block) | R1 |
| unfold a last-element spec fn on a prefix | `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));` | R2 |
| the filter of a one-longer prefix | R1 + R2 in one lemma | W1 |
| prove a fact for every sequence | `decreases s.len()`, `if s.len() > 0 { lemma(s.drop_last()); }` | R3 |
| an identity about a filter, by induction | `reveal(Seq::filter);` then R3's recursive call | W2 |
| prove a fact for every pair of prefix ends | `decreases j - i`, `if i < j { lemma(s, i, j - 1); step(s, j - 1); }` | R4 |
| "exactly once", split at a spec value `c` | `forall\|k: int\| 0 <= k < N ==> b.writes()[k] == if k < c { 1nat } else { 0nat }` | W3 |
| the filled part equals the filter of the prefix | `forall\|k: int\| 0 <= k < c ==> b.data()[k] == F(src@.subrange(0, i as int))[k]` | W3 |
| the whole prefix is the sequence | `assert(src@.subrange(0, n as int) =~= src@);` | W3 |
| check one fn in a fresh solver | `#[verifier::spinoff_prover]` above the fn | Traps |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
