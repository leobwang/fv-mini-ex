# H110 · Continuous batching with preemption: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R6 is
`take_last` with its caller `r6_call`), and entries **W1**, **W2** are `w1_shelve_front` and
`w2_cover_all`. Toggle a step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `while` loops with
invariants and `decreases`, `u32`, `Vec` and its view `v@`, `spec fn`, structs and `&mut self`
methods with `old(self)`/`final(self)`. Unfolding a `drop_last` spec fn with `=~=` (M037 R6). FCFS
admission with a token budget and a block budget, and the exec form of `blocks` (M195, E126). A
struct invariant `well_formed` kept by `&mut self` methods (M192). **New here:** an induction lemma
for a sum after `update` (R1), a sum is `>= 0` only by induction, and that fact is an overflow bound
(R2), `=~=` on a spec map over a concatenation after a `Vec` change (R3), moving `no_duplicates`
through multisets (R4, R5), a `&mut self` helper whose `ensures` is all the caller knows (R6), a
`loop` with `break`, `ensures` and a ghost counter (R7), and a loop whose bound shrinks while it runs.

**Domain words.** A *request* is one prompt being served by vLLM. Its *KV cache* (the attention keys
and values of its tokens) lives in GPU memory cut into *blocks* of 16 *token slots*; here there are
16 blocks in all. A request whose `len` tokens are cached holds `blocks(len) = (len + 15) / 16`
blocks, so its next token needs a new block exactly when `len % 16 == 0`. The *running* batch is the
requests the GPU works on, oldest first; each step a running request *decodes* one token. The
*waiting* queue holds requests not yet started, whose whole prompt is computed at once when they are
*admitted* (the *prefill*), first come first served. The *token budget* caps the tokens of one step:
one per decode, `len` per prefill. When a decode needs a block and none is free, vLLM *preempts* the
newest running request *by recompute*: it frees all its blocks and puts it back at the front of
waiting, to be prefilled again later. *Continuous batching* is this per-step mix of decodes and new
prefills. In the exercise `used(s)` is the blocks held by the requests of `s`, `tokens(s)` their total
`len`, and `ids(s)` the list of their ids.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H110` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause, `at this exit` under a `return`) | at that exit the context does not imply that clause. A clause that is a call such as `final(self).well_formed()` shows its failing conjunct in the tree | the step that supplies the conjunct: a lemma call, an `=~=` (R3), an invariant |
| invariant not satisfied at end of loop body | the invariant, the guard and the body do not give the invariant again. For `self.well_formed()` no tree is printed: probe its conjuncts one at a time with `assert` | the lemma call or `=~=` for the conjunct that broke |
| loop invariant not satisfied … `at this loop exit` | an `ensures` clause of a `loop` fails at a `break` | the invariant must carry it, or the `break`'s condition must give it (R7) |
| precondition not satisfied | a call's `requires` is not known at the call: a lemma's, or a library method's such as `set`'s `i < v.len()` | prove the `requires` first, often with an `=~=` that names the argument's form (W1) |
| possible arithmetic underflow/overflow | an exec `+`/`-` on `u32` may leave its range | a bound: R2's `>= 0` fact, or a budget invariant |
| note: while loop: not all errors may have been reported | Verus stopped listing failures in that loop | fix the listed one and save again |
| note: automatically chose triggers for this expression | information about a `forall`, not an error (`./check` hides it); only the `verification results:: N verified, M errors` line counts | nothing; see Traps before adding a `#[trigger]` by hand |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, `a + b` on
sequences as `a.add(b)`, `old(self)` as `mut_ref_current(old(self))` and `final(self)` as
`mut_ref_future(old(self))`; `tmp%` is an operand that was already computed.

---

## Part 1 · `step` (milestones `lemma_used_nonneg`, `lemma_used_update`, `lemma_swap_no_dup`, `preempt_newest`, `admit_waiting`)

Statement: one scheduler step. Decode every running request (oldest first) by one token, taking a
block when `len % 16 == 0`; if none is free, preempt the newest running request (recompute: its blocks
freed, itself moved to the front of waiting), and if that was the request itself, stop the phase.
Then, only if nothing was preempted, admit requests from the front of waiting while the head's `len`
fits what is left of the token budget and its `blocks(len)` fits `free_blocks`. Return the step's
token count. `well_formed` must hold again, and the `ensures` pin the outcome: the requests still
running are the old prefix, grown by one; after a preemption, waiting is the preempted tail then the
old waiting, and the last request preempted could not have stayed; otherwise running gained a prefix
of waiting, and the next head does not fit.

### Sums after a change in the middle

**R1 · a `proof fn` that calls itself on `s.drop_last()`** changes the **context** by induction: the
recursive call's `ensures` is the fact for the shorter sequence. To use it for `s.update(i, b)`, say
what dropping the last element of the updated sequence is. When `i` is the last index the update
disappears (`s.update(i, b).drop_last() =~= s.drop_last()`), and `pages` peels off `b` itself.
Otherwise it is the update of the shorter sequence, and the recursive call covers it. Placeholders:
`s: Seq<Book>`, `pages(s)` the sum of `.pages` (peels the last), `0 <= i < s.len()`.

| Experiment | Verifier |
|---|---|
| off R1 `assert(s.update(i, b).drop_last() =~= s.drop_last());` | ✗ postcondition `pages(s.update(i, b)) == pages(s) - s[i].pages + b.pages` |
| off R1 `assert(s.update(i, b).drop_last() =~= s.drop_last().update(i, b));` | ✗ postcondition `pages(s.update(i, b)) == pages(s) - s[i].pages + b.pages` |
| off R1 `r1_update(s.drop_last(), i, b);` | ✗ postcondition `pages(s.update(i, b)) == pages(s) - s[i].pages + b.pages` |

In the exercise this is `lemma_used_update`, with `blocks(len)` in place of `pages`. `step` calls it
on the running list just before `self.running.set(i, g)`: afterwards `used` of the new list is known,
and with the block just taken from `free_blocks` the conservation conjunct of `well_formed` holds again.

**R2 · `pages(s) >= 0` by induction** changes the **goal** of a later exec `+`. A sum of `u32` values
is never negative, but for a recursive spec fn the verifier knows that only one level at a time. With
the fact for the books left on the shelf, `room + pages(rest) + b.pages == 1000` bounds
`room + b.pages` by 1000, and the `u32` addition cannot overflow. Placeholders: `lib: &mut Library`
with `room + pages(shelf@) == 1000`, the popped book `b`.

| Experiment | Verifier |
|---|---|
| off R2 `r2_nonneg(s.drop_last());` | ✗ postcondition `pages(s) >= 0` |
| probe `assert(pages(lib.shelf@) >= 0);` | ✗ unknown |
| off R2 `proof { r2_nonneg(lib.shelf@); }` | ✗ overflow `lib.room = lib.room + b.pages;` · ✘ `(mut_ref_current(lib)).room + b.pages < 4294967296` |

In the exercise: `preempt_newest` adds the popped request's block count to `free_blocks`, which is
`16 - used(rest) - blocks(len)`; call `lemma_used_nonneg` on the rest first.

### The ids of two queues

**R3 · `assert(isbns(new) =~= isbns(old_form));`** changes the **context**. After a `Vec` change
(`set`, `pop`, `insert`, `remove`, `push`) the verifier knows the new view, but it does not rewrite a
spec map over a concatenation by itself. `=~=` compares the two sequences entry by entry; afterwards
they are equal, and a fact about one (`no_duplicates`) is a fact about the other. Placeholders:
`isbns(s) = s.map_values(|b: Book| b.isbn)`, a book re-bound in place (same isbn, one more page).

| Experiment | Verifier |
|---|---|
| off R3 `assert(isbns(lib.cart@ + lib.shelf@) =~= isbns(lib.cart@ + before));` | ✗ postcondition `isbns(final(lib).cart@ + final(lib).shelf@).no_duplicates()` |

In the exercise: after `set` in the decode loop, the same assert with `ids`, `waiting` and `running`.
After a move between the queues, the right-hand side is a concatenation that puts the moved id at
one end (W1).

**R4 · `s.lemma_multiset_has_no_duplicates();` and `t.lemma_multiset_has_no_duplicates_conv();`**
change the **context**. The first (requires `s.no_duplicates()`) gives: every value of
`s.to_multiset()` has count 1. The second goes back: from "every value of `t.to_multiset()` has count
1" (its `requires`) to `t.no_duplicates()`. With `s.to_multiset() == t.to_multiset()` the first
call's fact is the second's `requires`. Placeholders: `s t: Seq<u32>`.

| Experiment | Verifier |
|---|---|
| off R4 `s.lemma_multiset_has_no_duplicates();` | ✗ precondition `t.lemma_multiset_has_no_duplicates_conv();` |
| off R4 `t.lemma_multiset_has_no_duplicates_conv();` | ✗ postcondition `t.no_duplicates()` |

**R5 · `lemma_seq_union_to_multiset_commutative(a, b);`** (import it with
`use vstd::seq_lib::lemma_seq_union_to_multiset_commutative;`) changes the **context**:
`(a + b).to_multiset() == (b + a).to_multiset()`. Nothing about `to_multiset` of a concatenation is
known without it. Placeholders: `a: Seq<u32>`, one value `x`.

| Experiment | Verifier |
|---|---|
| probe `assert((seq![x] + a).to_multiset() =~= (a + seq![x]).to_multiset());` | ✗ unknown |
| off R5 `lemma_seq_union_to_multiset_commutative(seq![x], a);` | ✗ postcondition `(seq![x] + a).to_multiset() == (a + seq![x]).to_multiset()` |

R5 then R4, with `s = a + b` and `t = b + a`, is `lemma_swap_no_dup`.

### Helpers and loops

**R6 · a call to a `&mut self` method** changes the **context** to exactly its `ensures`, read with
`old(self)` as the object before the call and `final(self)` as the object after it. Nothing else
about the object is known after the call, not even a field the method never touches, unless an
`ensures` says so. A `let ghost` copy taken before the call names the old value. Placeholders:
`take_last` pops the last shelf book; `r6_call` calls it.

| Experiment | Verifier |
|---|---|
| off R6 `final(self).cart@ == old(self).cart@,` | ✗ postcondition `final(lib).cart@ == old(lib).cart@` · ✘ `(mut_ref_future(old(lib))).cart.view() =~= (mut_ref_current(old(lib))).cart.view()` |
| probe `assert(b == before.last());` | ✓ known |
| probe `assert(lib.room == old(lib).room);` | ✗ unknown |

In the exercise: inside the decode loop, `step` knows of `preempt_newest` only its four `ensures`
(well_formed, running lost its last entry, that entry is now `waiting[0]`, `free_blocks` grew by its
block count). Those are enough for the loop invariants; a helper you write yourself needs the same.

**R7 · `loop { … }` with `invariant`, `ensures` and `break`**, and a **ghost counter**, change the
**goal list**. A loop that stops for more than one reason is a `loop` with a `break` per reason. Its
`ensures` must hold at every `break`, and after the loop the invariant and the `ensures` are all that
is known (there is no guard to negate). `let ghost mut k: int = 0;` is a counter for proofs; it
changes only inside `proof { k = k + 1; }`. Placeholders: `v: &Vec<u32>`, a `limit`, a counter `c`.

| Experiment | Verifier |
|---|---|
| off R7 `c == v.len() \|\| v[c as int] > limit,` | ✗ postcondition `c == v.len() \|\| v[c as int] > limit` · ✘ `old(v).view().index(c) > old(limit)` |
| off R7 `proof { k = k + 1; }` | ✗ invariant maintained `k == c` |

In the exercise: `admit_waiting`'s loop breaks when waiting is empty or the head does not fit, and
its `ensures` adds that stop reason to the invariant. The ghost counter `a` (requests admitted so far)
is what lets the invariant say `running == r1 + w0.subrange(0, a)`.

### Worked combinations

**W1 · R2 + R3 + R4 + R5:** shelve the book at the front of the cart (`cart.remove(0)`, then
`shelf.push`), keeping `ok()`. The room: subtract the book's pages (tested first), then unfold
`pages(shelf)` one book. The isbns: `cart ++ shelf` was `[x] + rest` and is now `rest + [x]`; name
both with `=~=` (R3), then R5 and R4 on them.

| Experiment | Verifier |
|---|---|
| off W1 `assert(lib.shelf@.drop_last() =~= s0);` | ✗ postcondition `final(lib).ok()` · ✘ `(mut_ref_future(old(lib))).room + pages((mut_ref_future(old(lib))).shelf.view()) == 1000` |
| off W1 `assert(isbns(c0 + s0) =~= seq![b.isbn] + isbns(lib.cart@ + s0));` | ✗ precondition `(seq![b.isbn] + rest).lemma_multiset_has_no_duplicates();` |
| off W1 `assert(isbns(lib.cart@ + lib.shelf@) =~= isbns(lib.cart@ + s0) + seq![b.isbn]);` | ✗ postcondition `final(lib).ok()` · ✘ `.no_duplicates()` |
| off W1 `lemma_seq_union_to_multiset_commutative(seq![b.isbn], rest);` | ✗ precondition `(rest + seq![b.isbn]).lemma_multiset_has_no_duplicates_conv();` |
| off W1 `(seq![b.isbn] + rest).lemma_multiset_has_no_duplicates();` | ✗ precondition `(rest + seq![b.isbn]).lemma_multiset_has_no_duplicates_conv();` |
| off W1 `(rest + seq![b.isbn]).lemma_multiset_has_no_duplicates_conv();` | ✗ postcondition `final(lib).ok()` · ✘ `.no_duplicates()` |

`admit_waiting`'s move is W1 with `waiting`/`running`, plus `tokens` unfolded on the admitted prefix.
`preempt_newest`'s move is W1 backwards: `running.pop()`, then `waiting.insert(0, r)`, so the old ids
are `rest + [r.id]` and the new ones `[r.id] + rest`.

**W2 · R1 + R3, a loop that rewrites a `Vec` in place with `set`:** every shelf book gets a 2-page
cover, paid from `room`. Invariants: `ok()`, the covered prefix, the untouched rest (against the ghost
copy `s0`), the room still needed, and a bound on the untouched books where the next `+ 2` reads
them. Body: R1's lemma on the list before the `set`, R3's `=~=` after it.

| Experiment | Verifier |
|---|---|
| off W2 `lib.room >= 2 * (n - i),` | ✗ overflow `lib.room = lib.room - 2;` · ✘ `0 <= (mut_ref_current(lib)).room - 2` |
| off W2 `forall\|j: int\| i <= j < n ==> lib.shelf[j] == s0[j],` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> lib.shelf[j].pages == s0[j].pages + 2,` |
| off W2 `forall\|j: int\| i <= j < n ==> lib.shelf[j].pages < 1000,` | ✗ overflow `pages: lib.shelf[i].pages + 2` · ✘ `tmp%.pages + 2 < 4294967296` |
| off W2 `proof { r1_update(before, i as int, b); }` | ✗ invariant maintained `lib.ok(),` |
| off W2 `assert(isbns(lib.cart@ + lib.shelf@) =~= isbns(lib.cart@ + before));` | ✗ invariant maintained `lib.ok(),` |

The decode loop of `step` is W2 plus preemption. Two differences: its bound is
`self.running.len()`, which a preemption lowers (so the invariant is
`i <= self.running.len() <= n`, and the growth is guarded by `if i < self.running.len()`), and two more
invariants say where the preempted requests went and why the last one could not stay.

## Traps

- **Do not put `#[trigger]` on one conjunct's term.** The grown-prefix invariant
  `forall|j: int| 0 <= j < i ==> self.running[j].id == r0[j].id && self.running[j].len == r0[j].len + 1`
  verifies with the trigger Verus picks. With `#[trigger]` on `self.running[j].id` it gives
  "invariant not satisfied at end of loop body" on that forall (measured on the solution): the
  `.len` half is then only usable where an `.id` term happens to exist.
- **A preemption can remove entry `i` itself.** When the newest request is the one that needs the
  block, `preempt_newest` pops it and `i == self.running.len()` afterwards. Growing it anyway gives
  "precondition not satisfied" on `lemma_used_update` and on `set`. Guard the growth with
  `if i < self.running.len()`; the loop then ends by its own test.
- **`well_formed` has no ✘ tree inside a loop.** "invariant not satisfied at end of loop body" on
  `self.well_formed()` names no conjunct. Probe them with four `assert`s before `i = i + 1`:
  conservation (`lemma_used_update`), the len bounds (the `< 256` invariant), and the ids (`=~=`).
- **The requires are not known inside the loop** (loop isolation). The bound `len < 256` must be
  restated, and for the current list: `forall|j| i <= j < self.running.len() ==> self.running[j].len < 256`.
  Restating it only about the ghost copy `r0` (`forall|j| 0 <= j < r0.len() ==> r0[j].len < 256`)
  gives "invariant not satisfied at end of loop body" on `self.well_formed()` (measured on the
  solution). State the bound about the list the conjunct reads, `self.running`.
- **Why `len < 256` is a requires at all.** `well_formed` allows `len == 256` (max_model_len, the
  whole cache), and such a request would preempt itself, so it never grows. That argument is true
  but longer than the requires: in vLLM a request at max_model_len has finished and is not running.
- **`used(rest) >= 0` is not automatic.** Without `lemma_used_nonneg`, `free_blocks + need` in
  `preempt_newest` is "possible arithmetic underflow/overflow", even though `free_blocks <= 16`.
- **`Vec::insert(0, r)` and `Vec::remove(0)`** shift every entry: `waiting@` is then
  `seq![r] + old` or `old.subrange(1, len)`, but a spec fn over `waiting@ + running@` is not rewritten
  until an `=~=` names the new form (R3).
- **No admission after a preemption** (vLLM V1 does the same). The ensures' preemption case fixes
  `waiting` and `scheduled`. Calling `admit_waiting` in that case too gives "postcondition not
  satisfied" on the preemption clause (✘ `scheduled == m`) and on the grown-by-one clause.
- **The minimality fact is about the last request preempted**, `r0[self.running.len()]`, not the
  request being decoded. Keeping it would have cost `blocks(len)` for what it holds plus one block
  more when `len % 16 == 0`, which is `blocks(len + 1)`. Without the `+ 1` the invariant is "not
  satisfied at end of loop body": a request that preempts itself leaves `free_blocks` equal to
  `blocks(len)`, not below it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a sum after `s.update(i, x)` | induction: `if i == s.len() - 1 { assert(s.update(i, x).drop_last() =~= s.drop_last()); } else { assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x)); lemma(s.drop_last(), i, x); }` | R1 |
| a recursive sum is `>= 0` | `if s.len() > 0 { lemma(s.drop_last()); }`, then call it before the exec `+` | R2 |
| a spec map over `a@ + b@` after a Vec change | `assert(f(a@ + b@) =~= f(a_old + b_old) …);` | R3 |
| `no_duplicates` from equal multisets | `s.lemma_multiset_has_no_duplicates(); t.lemma_multiset_has_no_duplicates_conv();` | R4 |
| `(a + b)` and `(b + a)` have one multiset | `lemma_seq_union_to_multiset_commutative(a, b);` | R5 |
| what a `&mut self` helper did | only its `ensures` (`final(self)…` from `old(self)…`) | R6 |
| a loop with several stop reasons | `loop invariant … ensures … decreases … { if … { break; } … }` | R7 |
| count steps for the invariant | `let ghost mut a: int = 0;` … `proof { a = a + 1; }` | R7 |
| move the front of one Vec to the back of another | `let h = w.remove(0); r.push(h);` then the `=~=` of W1 | W1 |
| move the back of one Vec to the front of another | `let x = r.pop().unwrap(); w.insert(0, x);` | W1 |
| rewrite entry `i` in a loop | lemma on the old view, `v.set(i, x)`, `=~=` on the spec map | W2 |
| a loop whose bound shrinks | `while i < v.len() invariant i <= v.len() <= n, … decreases v.len() - i` | Part 1 |
| block count of `len` in exec code | `let q = len / 16; if len % 16 == 0 { q } else { q + 1 }` | E126 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
