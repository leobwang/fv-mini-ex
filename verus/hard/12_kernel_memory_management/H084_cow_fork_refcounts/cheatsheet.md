# H084 · Copy-on-write fork: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entries **W1**–**W2** are `w1_tally_zero` with `w1_only_one`, and `w2_clone`.
Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`, `spec fn`, `proof fn` with `requires`/`ensures`, `for` loops with
invariants, `Vec` and its view `v@`, `Option` and `match`, structs with a `wf()`-style predicate,
`&mut self` methods with `old(self)`/`final(self)`. From M156: a count spec that peels the last
entry, an induction lemma (`decreases s.len()` and a recursive call at `s.drop_last()`), `=~=` on
sequences, and a witness named with `choose`. **New here:** an induction over `Seq::update`, a
lemma whose `ensures` is a forall (and its induction), a lemma about every index of a sequence,
`Vec::pop` and the term its result must be equated with, a copy loop over a window of a `Vec`,
several triggers for a forall over an offset index, and loops inside `&mut self` methods.

**Domain words.** A *physical frame* is a page-sized block of RAM; a *page-table entry* maps one
virtual page of an *address space* to a frame, with a *writable* bit. *fork* creates a child
process whose memory starts as a copy of the parent's. Linux copies nothing at fork: it maps the
child's pages to the parent's frames, clears the writable bit in **both** spaces, and keeps a
*reference count* per frame (the number of entries that map it; `page_count`/`mapcount`). A write
to a read-only page traps (a *page fault*); if the frame is shared, the kernel copies it to a
fresh frame from the free list, maps that writable, and drops the old frame's count
(*copy-on-write*, COW). If the count is already 1 it just makes the entry writable again. The rule
that makes this safe is *writable implies exclusive*: a writable entry is the only mapping of its
frame. Here an address space has 8 pages, a frame has 4 words instead of 512, and `read(pt, data,
s, p, o)` is the *abstraction function*: what space `s` sees at word `o` of page `p`. The theorem is
a refinement: on `read`, `fork` and `write` behave exactly as if fork had copied everything.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H084` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `final(self).wf()` | some clause of `wf()` at the end is not proved; the ✔/✘ tree marks which | read the `✘` line: a count clause needs `lemma_refs_update` at the entry you changed; the free-list clause needs `lemma_pop` and R7's assert |
| postcondition not satisfied, on a `read(…)` ensures | for some (space, page, word) the new and old reads are not shown equal | the entry's frame is not known (an invariant, R4's trigger), or a write to `data` is not known to miss that frame (`lemma_sole`, `lemma_refs_bound` at the new frame) |
| invariant not satisfied at end of loop body, on `self.wf()` | one page of `fork` breaks `wf()` | the proof-block facts before the two writes (SKELETON step 5) |
| assertion failed, on an `assert forall … by { }` | one instance is not proved from the block | add the missing fact inside the block: a lemma call, or a mention of the hypothesis's trigger term (R2) |
| possible arithmetic underflow/overflow, on `c + 1` or `c - 1` | the count is not known to be `<= 16`, or `>= 1` | `lemma_refs_bound` at the old pt and the entry's frame |
| precondition not satisfied, at `self.pt[p]`, a `set` or a lemma call | the length or `wf()` fact is not known at that point (inside a loop: not in the invariant) | add `self.wf()` to the invariant (R5) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `mut_ref_future(old(self))` is `final(self)`, `mut_ref_current(old(self))` is `old(self)`, `old(x)` is the parameter `x` |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing, or a `#[trigger]` of your choice |

In this exercise the trees are long: `./check verus H084` prints the last 25 lines of Verus's
output and only the message and location of each earlier error. `./check -v verus H084` prints
all of it.

---

## Part 1 · the count milestones: `lemma_refs_update`, `lemma_refs_bound`, `lemma_sole`

Statement: three optional helpers about `refs(pt, f)`, the number of entries of `pt` that map
frame `f` (here `pt` is any sequence of entries, the lemmas' parameter). `lemma_refs_update(pt,
i, e)`: replacing entry `i` by `e` lowers every frame's count by one at the old entry's frame and
raises it by one at `e`'s, written without subtraction as `refs(pt.update(i, e), f) + [pt[i] maps
f] == refs(pt, f) + [e maps f]` for every `f`. `lemma_refs_bound(pt, f)`: `refs(pt, f) <=
pt.len()`, and a count of 0 means no entry maps `f`.
`lemma_sole(k, j)`: under `wf()`, if entry `k`'s frame has count 1, entry `j != k` does not map it.

### Induction over `update`

**R1 · an induction lemma about `s.update(i, x)`** changes the **goal** of the induction case. A
spec fn that peels the last entry (`total` in the guide, `refs` in the exercise) unfolds
`total(s.update(i, x))` to `total(s.update(i, x).drop_last()) + …`, and the induction hypothesis
speaks of `s.drop_last().update(i, x)`. For `i` below the last index the two are equal, but the
verifier sees it only after `=~=` compares them element by element. At the last index, updating
then dropping is just `s.drop_last()`: a second `=~=`. Placeholders: `s: Seq<nat>`, `i: int`, the
new value `x: nat`.

| Experiment | Verifier |
|---|---|
| off R1 `assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));` | ✗ postcondition `total(s.update(i, x)) + s[i] == total(s) + x,` |
| probe `assert(total(s.update(i, x)) == total(s.drop_last()) + x);` | ✗ unknown |
| off R1 `assert(s.update(i, x).drop_last() =~= s.drop_last());` | ✗ postcondition `total(s.update(i, x)) + s[i] == total(s) + x,` |

The probe sits in the last-index case before the step: without the `=~=` even the unfolding of
`total(s.update(i, x))` is not connected to `s.drop_last()`.

### A lemma with a forall `ensures`

**R2 · `ensures forall|x| … #[trigger] tally(s.remove(i), x) …`** changes the **goal list** of
every caller: one call gives the fact at every `x`, so a caller that needs it at all frames (as
`wf()`'s count clause does) writes one line, not an `assert forall`. In the lemma's own induction
the hypothesis is a forall too, and the verifier uses it only at a term that matches its trigger,
here `tally(s.drop_last().remove(i), x)`. Prove the goal with `assert forall|x| … by { … }` and,
inside, an assert that mentions that term at `x`. Placeholders: `s: Seq<u32>`, the removed index
`i`, `tally(s, x)` the number of entries equal to `x`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(tally(s.drop_last().remove(i), x) + (if s[i] == x { 1nat } else { 0nat }) == tally(s.drop_last(), x));` | ✗ assertion `assert forall\|x: u32\| (#[trigger] tally(s.remove(i), x)) + (if s[i] == x { 1nat } else { 0nat }) == tally(s, x) by {` |
| probe `assert(tally(s.remove(i), s[i]) + 1 == tally(s, s[i]));` | ✓ known |

The exercise's `lemma_refs_update` is R1's `update` with R2's forall: commute `update` with
`drop_last`, then mention the hypothesis at `f` inside the assert forall.

### A lemma about every index

**R3 · `ensures forall|j| 0 <= j < s.len() ==> … s[j] …` by induction** changes the **goal**:
the hypothesis is about `s.drop_last()[j]`, the goal about `s[j]`, and the verifier does not
connect them by itself. `assert forall|j: int| 0 <= j < s.len() - 1 implies #[trigger] s[j] ==
s.drop_last()[j] by {}` does (the last index is the unfolded entry itself). Placeholders:
`s: Seq<nat>`; the fact is "every entry is at most the total".

| Experiment | Verifier |
|---|---|
| off R3 `assert forall\|j: int\| 0 <= j < s.len() - 1 implies #[trigger] s[j] == s.drop_last()[j] by {}` | ✗ postcondition `forall\|j: int\| 0 <= j < s.len() ==> #[trigger] s[j] <= total(s),` |

`lemma_refs_bound` has this shape for its zero clause ("count 0 means no entry `pt[j]` maps `f`");
the `<= pt.len()` clause follows from the recursive call alone.

### Worked combination: a value counted once

**W1 · R2 + R3:** a value whose tally is 1 sits at one index only. `w1_tally_zero` is R3's shape
for "tally 0 means no entry equals `x`". `w1_only_one` removes entry `k` with R2's lemma, so the
tally of `s[k]` in `s.remove(k)` is 0, and `w1_tally_zero` there says no entry of `s.remove(k)`
equals `s[k]`. Entry `j` of `s` is entry `j` (for `j < k`) or `j - 1` of `s.remove(k)`.

| Experiment | Verifier |
|---|---|
| off W1 `w1_tally_zero(s.drop_last(), x);` | ✗ postcondition `tally(s, x) == 0 ==> forall\|j: int\| 0 <= j < s.len() ==> #[trigger] s[j] != x,` |
| off W1 `assert forall\|j: int\| 0 <= j < s.len() - 1 implies #[trigger] s[j] == s.drop_last()[j] by {}` | ✗ postcondition `tally(s, x) == 0 ==> forall\|j: int\| 0 <= j < s.len() ==> #[trigger] s[j] != x,` |
| off W1 `r2_tally_remove(s, k);` | ✗ postcondition `s[j] != s[k],` |
| off W1 `w1_tally_zero(s.remove(k), s[k]);` | ✗ postcondition `s[j] != s[k],` |
| off W1 `assert(s.remove(k)[j] == s[j]);` | ✗ postcondition `s[j] != s[k],` |
| off W1 `assert(s.remove(k)[j - 1] == s[j]);` | ✗ postcondition `s[j] != s[k],` |

`lemma_sole` is the same argument with `update(k, None)` in place of `remove(k)`: the indices do
not shift, so one assert `pt.update(k, None)[j] == pt[j]` replaces the two cases.

## Part 2 · `fork`

Statement: with space 1 empty (entries 8..15 None), share every page of space 0 with space 1:
afterwards space 1 reads what space 0 read, space 0 reads what it read, `data` and `free` are
unchanged (nothing copied, nothing allocated), and `wf()` holds, so every shared page is read-only
in both spaces.

### Triggers on an offset index

**R4 · `#![trigger v@[q]]` and `#![trigger v@[4 + q]]` on one forall** change the **context**: a
forall is used only at terms matching one of its triggers, and these lines give it two. An
invariant `forall|q| 0 <= q < p ==> v@[4 + q] == v@[q]` that Verus triggers on `v@[q]` fires only
where the new `v@[q]` appears. A goal such as `half(final(v)@, 1, q) == half(old(v)@, 0, q)`
unfolds to `v@[1 * 4 + q]` and `old(v)@[0 * 4 + q]`: it never mentions the new `v@[q]`. A trigger
on the offset term `v@[4 + q]` fires on the first one. In the exercise, `read(pt, data, 1, p, o)`
unfolds to `pt[1 * 8 + p]`, so the copy invariant is triggered on `pt@[8 + q]`. Placeholders: an
8-entry `v: Vec<u32>`, `half(v, h, q) = v[h * 4 + q]`.

| Experiment | Verifier |
|---|---|
| off R4 `#![trigger v@[4 + q]]` | ✗ postcondition `forall\|q: int\| 0 <= q < 4 ==> #[trigger] half(final(v)@, 1, q) == half(old(v)@, 0, q),` · ✘ `half((mut_ref_future(old(v))).view(), 1, q) == half((mut_ref_current(old(v))).view(), 0, q)` |

A single `#[trigger] v@[4 + q]` also works; the two `#![trigger …]` lines only make the
experiment possible. The first invariant, `v@[q] == old(v)@[q]`, carries the old half across the
loop: the loop writes `v`, so it forgets everything about `v` the invariants do not say.

### Loops inside `&mut self` methods

**R5 · `self.wf()` (here `self.ok()`) in a loop invariant** changes the **context** inside the
loop and after it. Of the fields a loop writes, the verifier keeps only what the invariants say;
`old(self)` in an invariant is `self` at the method's start. A field the loop never writes keeps
its value with no invariant (the probe). Placeholders: a `Pool` with `recs: Vec<u32>` (12 words)
and `spare: Vec<u32>`, `ok()` its length and list facts.

| Experiment | Verifier |
|---|---|
| off R5 `self.ok(),` | ✗ precondition `self.recs.set(i, 0);` · ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> #[trigger] self.recs@[k] == 0,` · ✗ postcondition `final(self).ok(),` |
| probe `assert(self.spare@ == old(self).spare@);` | ✓ known |

In the exercise `fork`'s loop writes `pt` and `cnt` and never `data` or `free`, so `data@ ==
old(self).data@` and `free@ == old(self).free@` need no invariant. `wf()` does: it is what the
lemma calls and the `set`s inside the loop need, and what `fork` must return.

## Part 3 · `write` and `lemma_pop`

Statement: write `v` at word `o` of page `p` of space `s`, the page mapped and a free frame
available. Afterwards `(s, p, o)` reads `Some(v)`, every other (space, page, word) reads what it
read, and `wf()` holds. `lemma_pop(fr)` (optional): a free list `fr` with no duplicates contains
its last entry, and `fr.drop_last()` contains exactly its other entries.

### A witness for `contains`

**R6 · `assert(t[k] == x);` for a goal `t.contains(x)`** changes the **context**: `contains` is an
exists, and the verifier proves it only from an index it is shown. For `t = s.subrange(1, n)` (`s`
without its first entry) that index is `x`'s index in `s` minus one, named by `choose` from the
known `s.contains(x)`. The other direction needs no help: an entry of the subrange is an entry of
`s`, and not `s[0]`, since `s` has no duplicates. Placeholders: `s: Seq<u32>` with
`s.no_duplicates()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.subrange(1, s.len() as int).contains(x));` | ✗ unknown |
| off R6 `assert(s.subrange(1, s.len() as int)[i - 1] == x);` | ✗ postcondition `s.subrange(1, s.len() as int).contains(x) <==> (s.contains(x) && x != s[0]),` · ✘ `old(s).subrange(1, old(s).len()).contains(old(x))` |

`lemma_pop` is the same with the last entry dropped instead of the first; there the index of `x`
in `fr.drop_last()` is its index in `fr`.

### `Vec::pop`

**R7 · `let t = v.pop().unwrap();`** changes the **context**: `t` is the old last entry (the
probe), and `v@` is the old `v@` without it. The verifier links the new `v@` with the term
`s.drop_last()` (`s` the old `v@`) only once a line mentions `s.drop_last()` outside a
quantifier. A lemma whose forall is triggered on `tally(s.drop_last(), x)` mentions it only
inside the forall, so it does not fire on `tally(v@, x)` until `assert(v@ == s.drop_last());`.
Placeholders: `v: &mut Vec<u32>` in which no value occurs twice (every `tally(v@, x) <= 1`), and
`r7_tally_drop(s)`: dropping the last entry does not raise any tally.

| Experiment | Verifier |
|---|---|
| probe `assert(t == s.last());` | ✓ known |
| off R7 `assert(v@ == s.drop_last());` | ✗ postcondition `forall\|x: u32\| #[trigger] tally(final(v)@, x) <= 1,` |

In the exercise the lemma is `lemma_pop`, whose forall is triggered on `fr.drop_last().contains(x)`.

### A copy loop over a window

**R8 · two invariants for a loop that copies a window** change the **goal list**: every entry
outside the part written so far is unchanged, and the part written so far is right. One `set`
changes one entry, so both survive one more step, and at the end they are the two halves of the
postcondition. Write "outside the part written so far" as a negated range,
`!(b * 3 <= i < b * 3 + j)`, and restate the bounds of the parameters (`a < 4`, `b < 4`): the
function's requires are not known inside the loop. Placeholders: `v: Vec<u32>` of 4
records of 3 words, records `a` (source) and `b` (target).

| Experiment | Verifier |
|---|---|
| off R8 `forall\|i: int\| 0 <= i < 12 && !(b * 3 <= i < b * 3 + j) ==> #[trigger] v@[i] == old(v)@[i],` | ✗ invariant maintained `forall\|i: int\| 0 <= i < j ==> #[trigger] v@[b * 3 + i] == old(v)@[a * 3 + i],` · ✗ postcondition `forall\|i: int\| 0 <= i < 12 && !(b * 3 <= i < b * 3 + 3) ==> #[trigger] final(v)@[i] == old(v)@[i],` · ✘ `(mut_ref_future(old(v))).view().index(i) == (mut_ref_current(old(v))).view().index(i)` |
| off R8 `forall\|i: int\| 0 <= i < j ==> #[trigger] v@[b * 3 + i] == old(v)@[a * 3 + i],` | ✗ postcondition `forall\|i: int\| 0 <= i < 3 ==> #[trigger] final(v)@[b * 3 + i] == old(v)@[a * 3 + i],` · ✘ `(mut_ref_future(old(v))).view().index(old(b) * 3 + i) == (mut_ref_current(old(v))).view().index(old(a) * 3 + i)` |

Without the "unchanged" invariant the "copied" one also breaks: the verifier no longer knows the
source words survive the writes before them. Word `j` of the source is read before the loop
writes word `j` of the target, so the two records need not even differ. In the exercise the
source is `d0[f * 4 + i]`, the data named (let ghost) before the loop.

### Worked combination: take a spare record and copy into it

**W2 · R7 + R8 + R5:** pop a spare id `t` from a list in which no id occurs twice, and copy record
`src` into it. `t < 4` and `t != src` follow from `ok()` and the requires at the old list with no
help. `ok()`'s tally clause holds for the new list once it is equated with the old one's
`drop_last` (R7, with `r7_tally_drop`); it is needed already on entry to the loop, whose
invariant is `ok()` (R5). The loop is R8's.

| Experiment | Verifier |
|---|---|
| off W2 `assert(self.spare@ == s.drop_last());` | ✗ invariant on entry `self.ok(),` |
| off W2 `self.ok(),` | ✗ precondition `let x = self.recs[src * 3 + j];` · ✗ precondition `self.recs.set(tu * 3 + j, x);` · ✗ postcondition `final(self).ok(),` |
| off W2 `forall\|i: int\| 0 <= i < j ==> #[trigger] self.recs@[tu * 3 + i] == r0[src * 3 + i],` | ✗ postcondition `forall\|i: int\| 0 <= i < 3 ==> #[trigger] final(self).recs@[t * 3 + i] == old(self).recs@[src * 3 + i],` · ✘ `(mut_ref_future(old(self))).recs.view().index(t * 3 + i) == (mut_ref_current(old(self))).recs.view().index(old(src) * 3 + i)` |

The exercise's shared case adds the counts: the popped frame `g` had count 0, so no entry maps it
(`lemma_refs_bound`), and the new words are seen through entry `k` only.

## Traps

- **Exclusive is count 1, whatever the writable bit.** A writable entry has count 1 by `wf()`,
  and so does a read-only page whose other mapping was already copied away; both are written in
  place: test `w || cnt[f] == 1`. Copying it too would be
  correct but needs a free frame and leaks nothing only if the old frame goes back on the list.
- **Fork must clear the writable bit in both spaces.** A shared frame has count 2, and `wf()`
  allows a writable entry only on a count-1 frame.
- **`c + 1` in fork needs `cnt[f] <= 16`**, which only `lemma_refs_bound` gives; the same call
  gives `cnt[f] >= 1`, so `f` is not on the free list. In `write`, the same call makes `c - 1`
  safe in the shared case.
- **Exec arithmetic on frames and words is u64.** `f * 4 + o` needs `f < 16`, which `wf()` gives
  for a mapped entry; a loop must restate it (R8).
- **The copy invariant's trigger** must be the offset entry `pt@[8 + q]` (R4): `read(…, 1, p, o)`
  unfolds to `pt[1 * 8 + p]`.
- **After `pop`, equate the list with `fr.drop_last()`** (R7), or `lemma_pop`'s forall never fires
  and the free-list clause of `wf()` fails.
- **A forall lemma's induction needs a mention** of the hypothesis's trigger term inside an
  `assert forall` (R2); without it the hypothesis is never used.
- **`write` requires a free frame even when it writes in place.** One exists whenever a copy is
  needed (16 entries, a shared frame has two), but that counting proof is not part of this
  problem.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction case of a lemma about `s.update(i, x)` | `assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));` | R1 |
| last-index case of it | `assert(s.update(i, x).drop_last() =~= s.drop_last());` | R1 |
| a lemma true for every key at once | `ensures forall\|f: nat\| (#[trigger] cnt(s.update(i, e), f)) + … == …` | R2 |
| use a forall induction hypothesis at `f` | `assert forall\|f\| … by { assert(<hypothesis at f, mentioning its trigger term>); }` | R2 |
| induction over every index | `assert forall\|j: int\| 0 <= j < s.len() - 1 implies #[trigger] s[j] == s.drop_last()[j] by {}` | R3 |
| a value counted once sits at one index | remove/clear that index, then "count 0 means absent" | W1 |
| a forall over an offset index | `#[trigger] v@[4 + q]`, or several `#![trigger …]` lines | R4 |
| a loop in a `&mut self` method | `invariant self.wf(), …` (unwritten fields keep their value) | R5 |
| prove `t.contains(x)` | `let i = choose\|i: int\| … s[i] == x; assert(t[i'] == x);` | R6 |
| pop and keep using a lemma on `s.drop_last()` | `let t = v.pop().unwrap(); assert(v@ == s.drop_last());` | R7 |
| copy a window | invariants `!(dst <= i < dst + j) ==> v@[i] == old(v)@[i]` and `i < j ==> v@[dst + i] == old(v)@[src + i]` | R8 |
| pop, then copy into the popped slot | R7's assert before the loop, then R8's two invariants plus `wf()` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
