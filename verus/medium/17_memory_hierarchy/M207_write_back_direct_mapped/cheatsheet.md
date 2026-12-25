# M207 · Write-back direct-mapped cache refines memory: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec`, its
view `v@` and `v.set(i, x)`, `spec fn`, structs and `impl` blocks, `&mut self` methods with
`old(self)`/`final(self)` in the `ensures`, `forall` in specs. E129 (*Direct-mapped hit check*) met
the set/tag hit test. **New here:** a struct whose spec is a view (`view()`) and an invariant
(`well_formed()`); `#[verifier::loop_isolation(false)]`; the view and the invariant kept as loop
invariants (refinement at every step of a copy); a progress invariant whose trigger is a plain
index; `u64` to `usize` casts; what a caller knows after a `&mut self` call.

Symbols: a word address `a` is below 1024. `line_of(a) = a / 8` is the 8-word line holding `a`,
`off_of(a) = a % 8` the word within it, `set_of(a) = line_of(a) % 16` the cache line it maps to and
`tag_of(a) = line_of(a) / 16` the tag stored beside that line, so
`a == tag_of(a) * 128 + set_of(a) * 8 + off_of(a)`. Cache line `s` owns `data[s * 8 .. s * 8 + 8]`,
and data word `i` copies address `tags[i / 8] * 128 + i`. **Refines memory** means: every operation
changes `view()`, the memory the CPU sees, exactly as a plain memory would (reads change nothing, a
write updates one word), whatever the cache does underneath.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M207` checks that.
To try a step of the exercise, copy `problem.rs`, edit the copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at the end of the fn the context does not give that clause | the loop invariant that carries it (R3–R5), or the missing step after the loop (marking the line clean) |
| invariant not satisfied before loop | the invariant is false when the loop starts: on the view invariant, the code before the loop already changed the view | write back before invalidating; invalidate before loading (R7) |
| invariant not satisfied at end of loop body | one pass breaks the invariant: on the view or well_formed invariant, a word was written where the view reads it, or into a line that is not excused | make the line dirty (copy out) or invalid (copy in) for the whole loop (R3, R4) |
| precondition not satisfied, at `v[i]` or `v.set(i, x)` | `i < v.len()` is not known there; inside a loop, the lengths come only from the invariant or, with `loop_isolation(false)`, from before the loop | R2, or `self.well_formed()` in the invariant (R4) |
| possible arithmetic underflow/overflow, on an index such as `(b as usize) * 4 + k` | a bound on `b` from the `requires` is not known inside the loop | R2 |
| Could not automatically infer triggers for this quantifier | a `forall` whose only candidate terms are indexed by arithmetic (`data[s * 8 + j]`). Verus stops before verifying | index with the bare variable, range in the condition (R5) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `final(self)` as `mut_ref_future(old(self))` and `old(self)` as
`mut_ref_current(old(self))`, `v[k]` as `v.view().index(k)`, a cast `b as usize` as `clip(usize, b)`,
and a failed `==` between two views as `=~=`, followed by `datatype is opaque here` (not a separate
error).

---

## Part 1 · `write_back`

Statement: for a cache line `s < 16`, make sure it is no longer valid and dirty at the same time: a
valid dirty line is copied back to `mem` word by word and then marked clean. `valid`, `tags` and
`data` must not change, `well_formed` must still hold, and the view must be the same as before:
copying a line back must not change what the CPU reads. The view cannot see everything: a wrong
word in `mem` behind a hit stays invisible until the line is replaced. So the last clause, `stores`,
also says what `mem` is: the line's 8 words are copied if it was valid and dirty, and every other
word is unchanged. A statement of what an operation leaves alone is called a **frame**.

### Index arithmetic

**R1 · a narrowing cast `x as usize`** (from `u64`) changes the **context** only when `x` is known to
fit: then the result equals `x`. `usize` may have 32 bits, so for an unbounded `u64` nothing is
known. Reduce first (`((i / 4) % 8) as usize` is below 8), or rely on a known bound. In the exercise
`a < 1024` and `tags[s] < 8` (from `well_formed`) make every cast exact. Placeholders: `i: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(((i / 4) as usize) == i / 4);` | ✗ unknown |
| probe `assert((i as usize) == i);` | ✓ known |

The second probe sits in `r1_slot_bounded`, whose `requires i < 32` bounds `i`.

### Loops inside a `&mut self` method

**R2 · `#[verifier::loop_isolation(false)]`** on a fn changes the **context** inside its loops: the
`requires`, and the facts known before the loop about every variable or field the loop does not
write, stay known. By default a loop body sees only its invariant and its range. In the exercise
the attribute stands above `write_back` and `fill` (outside the frozen spec). With it, the loops
need no restated `s < 16`, no `base == …` and no `valid[s] && dirty[s]` in their invariants.
Placeholders: a `Stage` with `!open`, a block number `b < 8`.

| Experiment | Verifier |
|---|---|
| off R2 `#[verifier::loop_isolation(false)]` | ✗ overflow `let x = self.base[(b as usize) * 4 + k];` · ✗ precondition `let x = self.base[(b as usize) * 4 + k];` · ✘ `clip(usize, b) * 4 < 4294967296` |

### The refinement as a loop invariant

**R3 · `self.table() == old(self).table()` as a loop invariant** changes the **goal list**: the view
must be unchanged after every pass, not only after the whole loop. That is the refinement argument
for a copy: each single write lands where the view does not read it. The `==` between two
`Seq::new` values is proved entry by entry, as `=~=` would be. In `write_back` the line is valid
with its tag, so the view reads `data` at its addresses and never the `mem` words being written.
Placeholders: an open `Stage`, copying `buf` into `base` inside its block.

| Experiment | Verifier |
|---|---|
| off R3 `self.table() == old(self).table(),` | ✗ postcondition `final(self).table() == old(self).table(),` |

**R4 · `self.ok()` as a loop invariant** changes the **goal list**: the struct predicate must hold
after every pass, while the state is half updated. It holds only if the half-written part is
excused by the predicate: in `write_back` the line stays dirty until the loop ends, so the
clean-line clause says nothing about it; in `fill` the line is invalid while it loads. In
`write_back` the call `lemma_copy_back(before, *self, i)` (GIVEN, complete) proves R3 and R4 for one
copied word `i`, with `let ghost before = *self;` taken just before the write. The
predicate also brings the lengths, which every `v[i]` and `v.set(i, x)` in the body needs.
Placeholders: a closed `Stage`, loading `buf` from `base`.

| Experiment | Verifier |
|---|---|
| off R4 `self.ok(),` | ✗ precondition `self.buf.set(k, x);` · ✗ postcondition `final(self).ok(),` |

### How far the copy has got

**R5 · `forall|j: int| lo <= j < lo + k ==> #[trigger] v[j] == …`** changes the **goal list**: the
entries copied so far are right. At `k` = the line length it is the whole copy, which the code after
the loop needs (to mark the line clean, or valid again). Index with the bare `j` and put the range
in the condition: then `v[j]` is the trigger, the same term as in the struct predicate's `forall`.
Verus picks it without the `#[trigger]`, which only makes it explicit. The same shape with the range
negated is the frame of a copy: `forall|b: int| 0 <= b < n && !(lo <= b < lo + k) ==>
#[trigger] v[b] == old(self).v[b]` says that the words not copied yet are the old ones. `stores` needs
it in `write_back`. Placeholders: `buf[j]` against `base[b * 4 + j]`.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|j: int\| 0 <= j < k ==> #[trigger] self.buf[j] == self.base[b * 4 + j],` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).ok()` |

### Worked combination

**W1 · R2 + R3 + R4 + R5:** write an edited buffer back to `base`, then mark it unchanged. While
copying, the reader sees `buf` inside the block, so the view survives each write to `base` (R3), and
the buffer is still `changed`, so `ok()` excuses it (R4). The progress clause (R5) gives, at
`k = 4`, the agreement that `changed = false` needs. This is `write_back`'s shape, with `changed`
for `dirty`.

| Experiment | Verifier |
|---|---|
| off W1 `self.ok(),` | ✗ precondition `self.base.set(b + k, x);` · ✗ invariant maintained `forall\|j: int\| 0 <= j < k ==> #[trigger] self.buf[j] == self.base[self.blk * 4 + j],` |
| off W1 `self.table() == old(self).table(),` | ✗ postcondition `final(self).table() == old(self).table(),` · ✘ `(mut_ref_future(old(self))).table() =~= (mut_ref_current(old(self))).table()` |
| off W1 `forall\|j: int\| 0 <= j < k ==> #[trigger] self.buf[j] == self.base[self.blk * 4 + j],` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).ok()` |
| off W1 `self.changed = false;` | ✗ postcondition `!final(self).changed \|\| !final(self).open,` · ✘ `!(mut_ref_future(old(self))).open` |

## Part 2 · `fill`

Statement: for an address `a < 1024`, make `a` hit: afterwards line `set_of(a)` is valid with tag
`tag_of(a)`. `well_formed` must still hold and the view must not change. On a miss the line in
`a`'s set may hold another address's words, and if it is dirty they exist nowhere else. The last
clauses fix the policy: `allocated` says that `mem` changes only on a miss, and then only by the
write-back of that line; a newly loaded line is clean; a hit changes nothing at all.

### Calling the other methods

**R6 · a call `self.m()` of a `&mut self` method** changes the **context**: afterwards the caller
knows about `*self` only what `m`'s `ensures` say about `final(self)`. A field that `m` leaves alone
is known unchanged only if an `ensures` says so (a frame clause), even when `m`'s body never touches
it. After `self.write_back(s)`, `fill` knows that line `s` is clean or invalid, that `valid`, `tags`
and `data` are unchanged, that the view is unchanged, and what `mem` holds (`stores`); nothing about
`dirty` at other lines. Placeholders: `mark` sets
`changed`; `r6_call` calls it.

| Experiment | Verifier |
|---|---|
| off R6 `final(self).open == old(self).open,` | ✗ postcondition `final(self).open,` |
| probe `assert(self.buf == old(self).buf);` | ✓ known |

### Dropping a clean line

**R7 · a change the view does not read keeps an `ensures final(self).table() == old(self).table()`.**
That `ensures` is a **goal** proved entry by entry. Closing a buffer that was not edited is such a
change: inside its block, `buf` and `base` agree (`ok()`), so the reader sees the same value either
way. An edited buffer cannot be closed without losing its entries. In `fill`, invalidating line
`s` keeps the view only after `write_back(s)` has made it clean. Placeholders: a `Stage` with
`!changed`.

| Experiment | Verifier |
|---|---|
| off R7 `!old(self).changed,` | ✗ postcondition `final(self).table() == old(self).table(),` |

After the invalidation, `fill`'s loop is R3 + R4 + R5 again, copying `mem` into `data`. The line is
invalid while it loads, so the view reads `mem` at its addresses and `well_formed` excuses it.
Setting `tags[s]`, `dirty[s] = false` and `valid[s] = true` comes after the loop, when the progress
invariant covers all 8 words.

## Part 3 · `read` and `write`

Statement: `read(a)` returns `view[a]` and leaves the view unchanged; `write(a, v)` makes the view
`view.update(a, v)` and leaves line `set_of(a)` dirty. Both allocate: afterwards `a` hits. Each is
`self.fill(a)` (R6: afterwards `a` hits, the view is the old one and `mem` is as `allocated` says)
followed by one access to
`data[s * 8 + off]`, with `s` and `off` cast as in R1. In `write`, marking the line dirty is what
keeps `well_formed`: a dirty line is excused from the clean-line clause, as `changed` is in W1.
`write` does not touch `mem`: that is the difference between write-back and write-through, and
`allocated` checks it.

## Traps

- **Order in `fill`: write back, then invalidate, then load.** Invalidating first loses a dirty
  line's words: "invariant not satisfied before loop" on the view invariant. Invalidating after the
  load breaks the view mid-loop: "invariant not satisfied at end of loop body".
- **The loops need an excuse.** `well_formed` and the view hold after every pass only because the
  line being copied is dirty (`write_back`) or invalid (`fill`) for the whole loop. Change
  `dirty[s]` or `valid[s]` before or after the loop, never inside it.
- **Mark the line clean only after the loop.** The clean-line clause for line `s` is the progress
  invariant at `k = 8`.
- **Trigger on a bare index** (R5). Measured on the exercise: the progress clause written as
  `forall|j| 0 <= j < k ==> data[s * 8 + j] == mem[…]` stops Verus with "Could not automatically
  infer triggers". Forcing `#[trigger] self.data[s * 8 + j]` is accepted, but the clause no longer
  matches `well_formed`'s `self.data[i]`, and the postcondition fails.
- **Without `#[verifier::loop_isolation(false)]`** (R2), removing the attribute gives
  "precondition not satisfied" and "possible arithmetic underflow/overflow" at the first read in
  each loop. Measured on `write_back`: its loop then verifies again once the invariant also holds
  `s < 16`, `base == self.tags[s as int] * 128 + s * 8` and `self.valid[s as int] && self.dirty[s as int]`.
  Frame clauses such as `self.tags == old(self).tags` are not needed: fields the loop does not
  write keep their values either way.
- **After `self.fill(a)` you know only its `ensures`** (R6). `read` and `write` need only "`a` hits",
  "the view is the old one" and `allocated`.
- **The same view does not mean the same memory.** Writing 99 to `mem[a]` after a `write` leaves every
  later read right as long as the line stays in the cache. `view()` cannot see it; `allocated` does.
- **"Resource limit (rlimit) exceeded" on `write_back`** usually means that the `lemma_copy_back` call
  or the view invariant is missing: the verifier then has to compare the two views word by word.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a `usize` index from a bounded `u64` | `((a / 8) % 16) as usize`, `(self.tags[s] as usize) * 128 + s * 8` | R1 |
| loops that still see the `requires` and the untouched fields | `#[verifier::loop_isolation(false)]` above the fn | R2 |
| the view survives every pass of a copy | `invariant self.view() == old(self).view()` | R3 |
| the struct invariant survives every pass | `invariant self.well_formed()`, with the line dirty or invalid during the loop | R4 |
| the words copied so far are right | `forall\|j: int\| s * 8 <= j < s * 8 + k ==> #[trigger] self.data[j] == self.mem[… + j]` | R5 |
| the words of `mem` not copied yet are the old ones | `forall\|b: int\| 0 <= b < 1024 && !(base <= b < base + k) ==> #[trigger] self.mem[b] == old(self).mem[b]` | R5 |
| one copied word keeps the view and `well_formed` | `let ghost before = *self;`, the write, then `proof { lemma_copy_back(before, *self, i); }` | R3, R4 |
| what is known after `self.m()` | only `m`'s `ensures` about `final(self)` | R6 |
| invalidate a line without changing the view | make it clean first (`write_back`), then `self.valid.set(s, false)` | R7 |
| copy a line back, then mark it clean | R2 + R3 + R4 + R5, then `self.dirty.set(s, false)` after the loop | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
