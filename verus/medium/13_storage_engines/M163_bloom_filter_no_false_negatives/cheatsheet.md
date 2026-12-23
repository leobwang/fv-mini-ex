# M163 · Bloom filter has no false negatives: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`/`usize`, `Vec` and its view
`v@`, `v.set`, `spec fn`, `proof fn`, `forall`, `&mut` parameters with `old`/`final` (E115), and a
`Ghost<Set<…>>` struct field (E114).
**New here:** a bit array stored in machine words (the word/bit split), the bit-vector solver
(`by (bit_vector)`) for facts about `>>`, `&`, `|`, a bit-vector `forall` used through its
trigger, `assert forall … implies … by` to prove a frame clause one position at a time, a `&mut`
helper whose `ensures` carry everything its caller needs, and `choose` with a witness to carry an
`exists` over to a larger set.

**The filter (frozen in the exercise).** A Bloom filter keeps a bit array instead of its keys. Here
it has 256 bits in 4 `u64` words. Bit `i` is bit `i % 64` of word `i / 64`, where bit 0 is the
least significant: `has_bit(w, i) = (w[i / 64] >> (i % 64)) & 1 == 1`. A key `k` owns two
positions, given by the frozen hashes `h1(k) = k % 256` and `h2(k) = (k / 256) % 256`. `insert(k)`
sets those two bits, and `may_contain(k)` answers whether both are set. The ghost field `keys`
(proof-only, erased when the code runs) is the set of keys inserted so far. `wf` says there are 4
words, every key in `keys` has both bits set, which is exactly "no false negatives", and every set
bit `i` satisfies `hashed(keys, i)`: it is a position of some key in `keys`. Together the last two
say that the set bits are the union, over the inserted keys, of each key's two positions, so the
filter of a key set is the union of single-key filters. A filter with all bits set fails this when
`keys` has only one key. A key
never inserted can still find both of its bits set by other keys: a false positive, which a Bloom
filter allows.

```
 word 0 (bits 0-63)   word 1 (bits 64-127)   word 2 (bits 128-191)   word 3 (bits 192-255)
 k = 0x0305: h1 = 0x05 = 5 -> word 0, bit 5      h2 = 0x03 = 3 -> word 0, bit 3
 k = 0x41C8: h1 = 0xC8 = 200 -> word 3, bit 8    h2 = 0x41 = 65 -> word 1, bit 1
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

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M163` checks that.
To try a checkpoint on the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied | what is known at the return does not imply the `ensures` clause marked `failed this postcondition` | the step that supplies it: a bit-vector fact (R2), the ghost update (R5), an `assert forall` (R6), or a key for a set bit (R7, R8) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires` (it sees nothing else), or the fact is false at the fixed width | add the missing hypothesis to the assert's `requires`, such as `b < 64` (R1) |
| unsupported for bit-vector: expression conversion `Call(… Seq … index …)` (a long dump), pointing at `has_bit`'s `w[(i / 64) as int]` | a bit-vector assert mentions a `Seq` (here through `has_bit`); the run stops before verification | state the fact about a plain word `x` and a shift `c` instead (R6) |
| `old` is not supported in `bit_vector` assert | the same, for `old(…)`; the run stops before verification | name the old word with a `let` before the write (W1's `x`) |
| assertion failed (on an `assert forall … by { }`) | the block did not prove the body for the named value | the step inside the block (R6); for a body that is an `exists`, a witness (R8) |
| cannot access spec-mode place in executable context | exec code wrote `self.keys@ = …` (a spec value); the run stops before verification | wrap it in `proof { }`, or assign `self.keys = Ghost(…)` (R5) |
| precondition not satisfied, at a call of your own helper | the helper's `requires` (shown as `failed precondition`) is not known at the call | the earlier call's `ensures` must state it (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, an exec
temporary (such as the `&mut self.words` just passed) as `tmp%`, and for a `&mut` parameter `old(v)`
as `mut_ref_current(old(v))` and `final(v)` as `mut_ref_future(old(v))`.

---

## Part 1 · `new`

Statement: return a well-formed filter with `keys` empty and no bit set:
`forall|i: u64| i < 256 ==> !has_bit(r.words@, i)`.

### Bit facts need the bit-vector solver

**R1 · `assert(F) by (bit_vector) requires A;`** changes the **context**. For the ordinary solver,
`<<`, `>>`, `&` and `|` mean nothing (they are uninterpreted), so even `((1 << b) >> b) & 1 == 1`
is unknown. The bit-vector solver proves `F` at the fixed width of its variables, from `A` alone:
it sees neither the function's `requires` nor earlier facts. A shift by the width or more gives 0
there, so a fact may need a bound such as `b < 32` in `A`. Afterwards `F` is known. Placeholders:
`b: u32` with `b < 32`.

| Experiment | Verifier |
|---|---|
| probe `assert(((1u32 << b) >> b) & 1 == 1);` | ✗ unknown |
| probe `assert(((1u32 << b) >> b) & 1 == 1) by (bit_vector);` | ✗ assertion `assert(((1u32 << b) >> b) & 1 == 1) by (bit_vector);` |
| off R1 `assert(((1u32 << b) >> b) & 1 == 1) by (bit_vector) requires b < 32;` | ✗ postcondition `((1u32 << b) >> b) & 1 == 1,` |

The second probe's message is "bitvector assertion not satisfied": without `b < 32` the fact is
false at `b = 32`, where `1 << 32` is 0.

**R2 · a bit-vector assert of a `forall`** changes the **context**: afterwards the `forall` is
known, and like any `forall` it is used at the terms that match its trigger, here `0u32 >> j`.
Unfolding `used(m@, p)` on a zero word writes exactly such a term, `0 >> (p % 32)`, so "no page is
in use" follows with no further step. `vec![0u32; 3]` gives 3 words, each known to be 0. In the
exercise this is the step of `new`, at width 64; it also gives `wf`'s last part, since with no bit
set no bit needs a key. Placeholders: the guide's usage map `m` (3 words
of 32 bits).

| Experiment | Verifier |
|---|---|
| probe `assert(!used(m@, 40));` | ✗ unknown |
| off R2 `assert(forall\|j: u32\| (0u32 >> j) & 1 != 1) by (bit_vector);` | ✗ postcondition `forall\|p: u32\| p < 96 ==> !used(m@, p),` · ✘ `!(used(m.view(), p))` |

## Part 2 · `insert`

Statement: from a well-formed filter, add `k` to `keys` and set exactly bits `h1(k)` and `h2(k)`:
for every `i < 256`, `has_bit` after is `has_bit` before, or `i` is one of the two positions. This
**frame clause** says that every other bit keeps its value, so `insert` cannot just set all bits.
`wf` must hold again,
including its last part: every bit set now is a position of some key in the new `keys`.

### Finding a bit

**R3 · the word/bit split** changes the **context**: `p / 32` picks the word and `p % 32` the
bit inside it. The verifier does division and remainder by a literal as linear arithmetic, so
from the bound `p < 96` it gets `p / 32 < 3` (the read is in bounds) with no proof step, and two
positions with the same word and the same bit are equal. The one thing you supply is the bound
itself, known at the read (here in the `requires`; that line is the toggled step). Code that reads a bit with the spec fn's
own formula returns exactly the spec value. A different formula, such as a mask test
`m[w] & (1 << b) != 0`, computes the same bit but is not known to, since that link is a bit-vector
fact. Placeholders: `m: &Vec<u32>` of length 3, `p q: u32`.

| Experiment | Verifier |
|---|---|
| off R3 `p < 96,` | ✗ precondition `(m[(p / 32) as usize] >> (p % 32)) & 1 == 1` |
| probe `assert(q / 32 == p / 32 && q % 32 == p % 32 ==> q == p);` | ✓ known |
| probe `return m[(p / 32) as usize] & (1u32 << (p % 32)) != 0;` | ✗ postcondition `b == used(m@, p),` · ✘ `used(old(m).view(), old(p))` |

### A helper that sets one bit

**R4 · a call `f(&mut v.map, …)`** changes the **context**: afterwards the caller knows about
`v.map` only what `f`'s `ensures` say about `final(m)`, not even its length. A helper that is
called twice must ensure what its own `requires` needs, here the length, or the second call fails.
In the exercise, `insert` calls its helper once per hash. Placeholders: `claim_word(m, w)` sets
word `w` to all ones; `v: &mut Volume`.

| Experiment | Verifier |
|---|---|
| off R4 `final(m).len() == 3,` | ✗ precondition `claim_word(&mut v.map, 1);` · ✘ `spec_vec_len((mut_ref_current(tmp%))) == 3` |

**R5 · `proof { v.files@ = v.files@.insert(f); }`** changes the **context**: afterwards
`v.files@` is the new set, and the exec fields are untouched. Writing through `@` (the spec value
inside the `Ghost`) needs a proof block. Exec code may instead store a whole new wrapper,
`v.files = Ghost(v.files@.insert(f));`, with the same effect (the second probe; its `return` skips
the R5 line). Placeholders: `v: &mut Volume`, a file id `f: u32`.

| Experiment | Verifier |
|---|---|
| probe `v.files@ = v.files@.insert(f);` | ✗ rejected: cannot access spec-mode place in executable context |
| probe `v.files = Ghost(v.files@.insert(f)); return;` | ✓ verifies |
| off R5 `proof { v.files@ = v.files@.insert(f); }` | ✗ postcondition `final(v).files@ == old(v).files@.insert(f),` · ✘ `(mut_ref_future(old(v))).files == (mut_ref_current(old(v))).files.insert(old(f))` |

### Proving the frame clause

**R6 · `assert forall|p| R(p) implies Q(p) by { … }`** changes the **context**: inside the block
`p` is a fixed, named value with `R(p)` known, so a step can mention `p`, for example a bit-vector
fact at the shift `c = p % 32`. After the block, `forall p. R(p) ==> Q(p)` is known. The bit-vector
solver never sees `used` itself, since it cannot read a `Seq`. The block's ordinary solver unfolds
`used(m, p)` to `(m[p / 32] >> (p % 32)) & 1 == 1` and links it to the bit fact. Placeholders:
`m: Seq<u32>` whose 3 words are all ones.

| Experiment | Verifier |
|---|---|
| probe `assert(used(m, p));` | ✗ unknown |
| off R6 `assert((0xFFFF_FFFFu32 >> c) & 1 == 1) by (bit_vector) requires c < 32;` | ✗ assertion `assert forall\|p: u32\| p < 96 implies used(m, p) by {` |

### A key for every set bit

**R7 · writing a trigger term: `assert(on_page(files, h));`** changes the **context**. A `forall`
marked `#[trigger] on_page(files, q)` is used only at terms of that form. Knowing `used(m, h)`, the
`forall`'s hypothesis, is not enough: the term must appear. The assert writes it, so the `forall`
fires at `h` and proves it, and `on_page` then unfolds to its `exists`. In the exercise the last
part of `wf` has the trigger `hashed(self.keys@, i)`, so the old `wf` says nothing about bit `i`
until you write `hashed(old(self).keys@, i)`. Placeholders: `m: Seq<u32>`, `files: Set<u32>`, a page
`h` in use; `on_page(files, h)` says some file `f` in `files` has `h == f % 96`.

| Experiment | Verifier |
|---|---|
| probe `assert(used(m, h));` | ✓ known |
| off R7 `assert(on_page(files, h));` | ✗ postcondition `exists\|f: u32\| #[trigger] files.contains(f) && h == f % 96,` |

**R8 · `let g = choose|g| P(g);` and a witness** change the **context**. When `exists|g| P(g)` is
known, `choose` gives a named `g` with `P(g)`. An `exists` about another set is proved by a
**witness**, a value that satisfies it: write the trigger term for `g`,
`files.insert(f).contains(g)`. The verifier does not try `g` by itself, because so far only
`files.contains(g)` was written. In the exercise the witness is an old key, or `k` itself for a bit
that was not set before. Placeholders: `files: Set<u32>`, a new file `f`, a page `p`.

| Experiment | Verifier |
|---|---|
| probe `assert(on_page(files.insert(f), p));` | ✗ unknown |
| probe `assert(p == g % 96);` | ✓ known |
| off R8 `assert(files.insert(f).contains(g));` | ✗ postcondition `on_page(files.insert(f), p),` |

### Worked combination

**W1 · R3 + R4 + R6 + R1:** free page `p` and say exactly what changed. Word `w = p / 32`, bit
`b = p % 32` (R3). Read the old word into `x` before the write, then clear the bit with
`m.set(w, x & !(1u32 << b))`. The `ensures` keep the length (R4) and give the exact effect on every
page `q`. The proof is an `assert forall` over `q` (R6) whose block holds one bit-vector fact about
the new word at `c = q % 32` (R1). Pages in other words need no step: their word did not change,
and `q != p` follows from R3. Clearing needs no bound in the `requires`: a mask shifted out of range
is 0, and clearing with it changes nothing.

| Experiment | Verifier |
|---|---|
| probe `assert(used(m@, q) == (used(old(m)@, q) && q != p)) by (bit_vector);` | ✗ unknown |
| off W1 `assert(((x & !(1u32 << b)) >> c) & 1 == 1 <==> ((x >> c) & 1 == 1 && c != b)) by (bit_vector);` | ✗ assertion `assert forall\|q: u32\| q < 96 implies used(m@, q) == (used(old(m)@, q) && q != p) by {` · ✘ `used((mut_ref_current(m)).view(), q)` |

The probe is rejected before verification: "`old` is not supported in `bit_vector` assert". With
`old` removed it would be "unsupported for bit-vector" instead, because `used` reads a `Seq`. That
is why `x` names the old word.

The exercise's helper is W1 with `|` instead of `& !`: setting a bit. That fact is false for a
shift of 64 or more (there `1 << b` is 0 and sets nothing, yet `c == b` could hold), so its
bit-vector assert needs `b < 64` in its `requires`.

## Part 3 · `may_contain`

Statement: return whether both of `k`'s bits are set,
`r == (has_bit(self.words@, h1(k)) && has_bit(self.words@, h2(k)))`, and so no false negatives:
`self.keys@.contains(k) ==> r`.

No new entry. R3 again: compute `a = k % 256` and `b = (k / 256) % 256`, then read each bit with
`has_bit`'s own formula. `wf` gives 4 words, so `(a / 64) as usize` is in bounds. The last
`ensures` then needs no step: it mentions `self.keys@.contains(k)`, which is `wf`'s trigger, so the
`forall` in `wf` fires at `k` and gives both bits. So the theorem "no false negatives" is really
`wf` itself; the proof work of the exercise is keeping `wf` true across `insert` (its frame clause
and a key for every set bit, Part 2). The first clause stops a `may_contain` that
always answers `true`, which would satisfy the last clause on its own.

## Traps

- **The ordinary solver knows nothing about `>>`, `&`, `|`** (R1). Only a formula written exactly
  as in `has_bit` is known to equal it (R3). Anything else, such as a mask test or "this bit of
  `x | mask`", is a bit-vector fact.
- **The bit-vector solver sees only its own assert and `requires`** (R1). It cannot read a `Seq`,
  so `has_bit` and `old(words)@` are rejected there before verification. Name the old word
  (`let x = words[w];`) before the write, and state the fact about `x` and a shift `c` (W1).
- **A shift by 64 or more is 0 for the bit-vector solver**, so "bit `c` of `x | (1 << b)` is set
  exactly when bit `c` of `x` is set or `c == b`" needs `b < 64` in the assert's `requires`.
- **After a call the caller knows only the helper's `ensures`** (R4). The helper must ensure the
  length (the second call needs it) and the exact effect on every bit. With only "bit `i` is set",
  the old keys' bits might have been cleared, and `wf` fails.
- **`wf`'s last part fires at `hashed(…)`, not at `has_bit(…)`** (R7). Knowing that a bit was set
  gives no key until you write `hashed(old(self).keys@, i)`. A `choose` without it returns a value
  about which nothing is known.
- **"In the old set" does not show "in the new set" by itself** (R8). Write
  `self.keys@.contains(q)`, the trigger term of the `exists` you are proving.
- **Casts.** In exec code the word index needs `as usize`: `words[(i / 64) as usize]`. The shift
  amount stays `u64`: `x >> (i % 64)`, `1u64 << b`. In the spec, `has_bit` already writes
  `(i / 64) as int` for you.
- **Writing through `@` needs a proof block** (R5): `proof { self.keys@ = self.keys@.insert(k); }`.
  In exec code `self.keys@ = …;` is rejected ("cannot access spec-mode place in executable
  context"); the exec form stores a new wrapper, `self.keys = Ghost(self.keys@.insert(k));`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about `<<`, `>>`, `&`, `\|` | `assert(F) by (bit_vector) requires A;`, with every needed hypothesis in `A` | R1 |
| a bit-vector fact for every shift | `assert(forall\|j: u64\| (0u64 >> j) & 1 != 1) by (bit_vector);` (it fires where the term appears) | R2 |
| bit `i` of a word array | word `(i / 64) as usize` (exec index), bit `i % 64` (stays `u64`); in-bounds and "same word and bit means same `i`" need no step | R3 |
| test a bit with no proof | the spec fn's own formula: `(w[(i / 64) as usize] >> (i % 64)) & 1 == 1` | R3 |
| a `&mut` helper called twice | its `ensures` state what the next call's `requires` needs: `final(words).len() == 4` | R4 |
| update a ghost field | `proof { self.keys@ = self.keys@.insert(k); }`, or in exec code `self.keys = Ghost(self.keys@.insert(k));` | R5 |
| a frame clause over all bits | `assert forall\|j: u64\| j < 256 implies Q(j) by { let c = j % 64; assert(…) by (bit_vector) requires …; }` | R6, W1 |
| use a `forall` whose trigger is `hashed(s, i)` | write the term: `assert(hashed(s, i));` | R7 |
| name the value an `exists` promises | `let q = choose\|q: u64\| #[trigger] s.contains(q) && P(q);` | R8 |
| prove an `exists` over a larger set | write the witness's trigger term: `assert(s.insert(k).contains(q));` | R8 |
| set / clear bit `b` of `x` | `x \| (1u64 << b)` / `x & !(1u64 << b)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
