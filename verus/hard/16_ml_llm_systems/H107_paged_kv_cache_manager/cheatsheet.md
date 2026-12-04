# H107 · Paged KV-cache block manager: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entries **W1**, **W2** are `w1_lemma`/`w1_hang` and `w2_step`/`w2_empty_route`. Toggle its step,
save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `u32`/`usize`, `Vec` and
its view `v@`, `v.set(i, x)`, `spec fn`, `if`/`else`, `while` loops with invariants and
`decreases`. From M192: an explicit struct invariant on `&mut self` (`requires old(self).inv()`,
`ensures final(self).inv()`), a ghost field updated in a `proof { }` block, `Seq::contains` as an
exists (name the entry; open a known one with `choose`), `assert forall … implies … by { … }`,
`v.pop()`, `v.push(x)`. From E126: `blocks(len) = (len + 15) / 16`.
**New here:** writing the struct invariant yourself; a ghost `Map` as the inverse of a table
(two-way agreement) and what each direction proves; `Map` lookups after `insert`/`remove`;
two-state lemmas (`let ghost pre = *self;` and `Self::lemma(pre, *self, …)`); bridging
`assert forall` between two states; rounding up by a literal; a loop whose invariant is the
struct invariant around a `&mut self` step, with frame invariants over `old(self)`.

**Domain words.** A *KV cache* holds the attention keys and values of every token a sequence has
seen, so the next token attends to them without recomputing them. vLLM's *paged* KV cache cuts
it into physical *blocks* of B = 16 token slots, and each sequence has a *block table*: its
logical block `i` (tokens `16 i .. 16 i + 15`) lives in physical block `table[i]`. vLLM keeps
all block tables in one 2-D tensor (`block_tables`), here a flat `Vec` with row `s` at
`s * 4 .. s * 4 + 3`. The *block manager* hands a block to a sequence when its length crosses a
multiple of 16 (*append slot*), and takes all of a sequence's blocks back when it finishes
(*free*). Its bugs are *aliasing* (one block in two live table entries: two sequences overwrite
each other's keys and values, and attention silently reads the wrong ones) and *leaks* (a block
neither free nor live, lost to the cache for good). Here `blk(s, i)` is a table entry, `live(s, i)`
says it is meaningful, and the ghost map `owner` records, for each block in use, the (sequence,
logical index) holding it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H107` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, under `final(self).well_formed()` or `post.well_formed()` | one conjunct of your invariant is not known for the new state; the tree marks it with `✘` | a `✘` on forward agreement after a change: the bridging assert forall (R4). On the cover conjunct: M192's choose |
| postcondition not satisfied, under `final(self).safe()` | your invariant does not imply that part of `safe()` | the conjunct that buys it (R1): forward agreement for "no two live entries share a block", backward agreement for the exists |
| precondition not satisfied, at `Self::lemma(pre, *self, …)` | one `requires` of the two-state lemma does not describe the change the code made; the tree names it (`tmp%` is `*self`) | the missing update, often a ghost one (W1) |
| precondition not satisfied, at a `&mut self` call inside a loop | the loop invariant does not give the callee's `requires` | add the struct invariant to the loop invariant (R6) |
| invariant not satisfied at end of loop body | the step's `ensures` plus the invariant do not give the invariant back | a frame invariant over `old(self)` that the step's `ensures` carries over (W2) |
| assertion failed, on an `assert forall … by { … }` | for some instance, the block did not prove the right-hand side | a witness (M192 R1) or an `assert` that names a pre fact first |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts | look at the `✘` part only. `old(post)` is the parameter `post`; `mut_ref_future(old(self))` is `final(self)`; `clip(nat, s)` is `s as nat`; `m.dom().to_iset().contains(k)` is `m.contains_key(k)` |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

A failed `assert` is assumed afterwards, so it can hide later errors in the same function.

---

## Part 1 · `well_formed`

Statement: write the struct invariant. `new` must establish it, `append_token` and `free_seq` must
keep it, and at every return the frozen `safe()` must follow from it. The SKELETON gives the roles
of its conjuncts; the formulas are yours.

### A ghost map as an inverse

**R1 · two-way agreement between a sequence `v` and a ghost map `m`** changes the **context**.
*Forward agreement*, `m[v[t]] == t` for every index `t`, says that no two entries of `v` are
equal, and the verifier sees that with no proof text: an entry has one value in `m`, so
`v[t1] == v[t2]` gives `t1 == m[v[t1]] == t2`. *Backward agreement*, "`m[h]` is an index of `v`
that holds `h`", supplies the witness of `exists t. v[t] == h` with no proof text either: its
terms `v[m[h]]` match the exists. In the exercise, `v` is the live part of the table (indexed by
pairs `(s, i)`), `m` is `owner`, forward agreement gives safe()'s "no block serves two live
entries", and backward agreement gives "every block is free or live". Placeholders:
`v: Seq<u32>`, `m: Map<nat, nat>`.

| Experiment | Verifier |
|---|---|
| off R1 `forall\|t: int\| 0 <= t < v.len() ==> m.contains_key(v[t] as nat) && m[v[t] as nat] == t,` | ✗ postcondition `forall\|t1: int, t2: int\| 0 <= t1 < v.len() && 0 <= t2 < v.len() && v[t1] == v[t2] ==> t1 == t2,` · ✘ `t1 == t2` |
| off R1 `forall\|h: nat\| m.contains_key(h) ==> m[h] < v.len() && v[m[h] as int] == h,` | ✗ postcondition `forall\|h: nat\| m.contains_key(h) ==> exists\|t: int\| 0 <= t < v.len() && v[t] == h,` |

The invariant also needs what each change's proof uses: the free list's facts (M192's pool:
no repeats, ids < 16, none in use, every id free or in use), "every owned id is < 16" (the free
list gets the freed block back, and `safe()` wants live entries < 16), and the count from
`safe()`.

## Part 2 · `new`

Statement: a manager with every sequence empty (`lens[s] == 0`) and every block free, satisfying
your invariant and `safe()`.

M192's `new`, with nothing live: build the free list `0 .. 15` with a loop and prove that every id
is listed with one assert forall. Forward and backward agreement hold with nothing to prove (no
entry is live, `owner` is empty), and `blocks(0) == 0` is arithmetic by a literal (R3), so the
count is `16 + 0 == 16`.

## Part 3 · `append_token`

Statement: one more token for sequence `s`. If `lens[s] % 16 != 0` it fits in the last block.
Otherwise a block comes off the free list and becomes logical block `lens[s] / 16` of `s`; with no
free block, return `false` and change nothing. Other lengths and every live entry stay the same.

### Map lookups

**R2 · `m.insert(k, v)` and `m.remove(k)`** change the **context** with no step, once the verifier
knows how the key compares: at `k` the new value (or no entry), at a key `k2 != k` the old entry.
Without `k2 != k` neither is known, since `k2` might be `k`. The values may be tuples, read with
`.0`, `.1`. This is why recording `owner[b] = (s, k)` for a block `b` that was free leaves every
older owner entry alone: `b` was not owned, so every owned key differs from it. Placeholders:
`m: Map<nat, (nat, nat)>`, keys `k`, `k2`, value `v`.

| Experiment | Verifier |
|---|---|
| off R2 `k2 != k,` | ✗ postcondition `m.insert(k, v)[k2] == m[k2],` · ✗ postcondition `m.remove(k).contains_key(k2),` · ✘ `old(m).remove(old(k)).dom().to_iset().contains(old(k2))` |
| probe `assert(m.insert(k, v)[k].1 == v.1);` | ✓ known |
| probe `assert(!m.remove(k).contains_key(k));` | ✓ known |

### Rounding up by a literal

**R3 · `(n + 9) / 10`** (the exercise's `blocks`, with 16) is linear arithmetic: division by a
literal is known exactly, so no `div_mod` lemma is needed (unlike M191, whose block size is a
variable). What a proof needs is the case: one more rider needs no new bus exactly when
`n % 10 != 0`, which the verifier then proves by itself. The probes are the other facts the
exercise uses: dropping to the end of the previous group, and that it has one group fewer.
Placeholders: `buses(n) = (n + 9) / 10`.

| Experiment | Verifier |
|---|---|
| off R3 `n % 10 != 0,` | ✗ postcondition `buses(n + 1) == buses(n),` |
| probe `assert(n > 0 ==> 10 * (buses(n) - 1) < n);` | ✓ known |
| probe `assert(buses(10 * (buses(n) - 1)) == buses(n) - 1);` | ✓ known |
| probe `assert(n % 10 == 0 ==> buses(n + 1) == buses(n) + 1);` | ✓ known |

### Two states

**R4 · a two-state lemma and a bridging `assert forall`.** A `proof fn` may take two values of the
struct, `pre` and `post`, with the change between them in its `requires` (`post.cnt ==
pre.cnt - 1`, `post.hook == pre.hook`, …) and `post.inv()` in its `ensures`. When `post.inv()`
quantifies over a spec fn of post (`post.out(t)` here, `post.live(q, i)` in the exercise), the
quantifier in `pre.inv()` does **not** fire on it: it fires on `pre.out(..)` terms only, and
`post.out(t)` is a different term because `post.cnt` differs. The bridge
`assert forall|t| post.out(t) implies pre.out(t) by { }` changes the **context**: for every `t`
it puts `pre.out(t)` next to `post.out(t)`, and pre's invariant fires. It usually needs an empty
block, and its right-hand side lists the pre facts you want (`pre.out(t) && post.hook[t] ==
pre.hook[t]`). Placeholders: the cloakroom `Cloak`, `out(t)` = ticket `t` is out, `tagged()` =
every ticket out has its hook recorded in `whose`, pointing back at the ticket.

| Experiment | Verifier |
|---|---|
| probe `assert(post.tagged());` | ✗ unknown |
| off R4 `assert forall\|t: int\| post.out(t) implies pre.out(t) by { }` | ✗ postcondition `post.tagged(),` · ✘ `old(post).whose.index(old(post).hook.view().index(t)) == t` |

**R5 · `let ghost pre = *self;` and `proof { Self::lemma(pre, *self); }`** change the
**context**. The first names the whole struct before the change. After the change, the call's
`requires` are goals about `pre` and the current `*self`, and its `ensures` (`post.inv()` with
`post := *self`) are known afterwards. Each lemma is verified on its own, so the exec fn keeps a
small context: one big proof inside `append_token` can run out of resources. Placeholders: the
cloakroom, `r5_drop_last` = the last ticket comes back.

| Experiment | Verifier |
|---|---|
| probe `assert(pre.tagged());` | ✓ known |
| probe `assert(self.tagged());` | ✗ unknown |
| off R5 `proof { Self::r4_bridge(pre, *self); }` | ✗ postcondition `final(self).tagged(),` · ✘ `(mut_ref_future(old(self))).tagged()` |

### Worked combination

**W1 · R2 + R4 + R5:** hang a coat on the last spare hook `h` as ticket `cnt`. Name the state,
pop `h`, write it at `hook[cnt]`, record `whose[h] = cnt` in a proof block, count the ticket, and
call the two-state lemma. The lemma's bridge: every ticket out in post other than the new one was
out in pre with the same hook. `h` was spare, so not in `whose` (the `ok()` invariant says so),
and R2 keeps every older ticket's entry.

| Experiment | Verifier |
|---|---|
| off W1 `assert forall\|t: int\| post.out(t) && t != pre.cnt implies pre.out(t) && post.hook[t] == pre.hook[t] by { }` | ✗ postcondition `post.ok(),` · ✘ `old(post).whose.index(old(post).hook.view().index(t)) == t` |
| off W1 `proof { self.whose@ = self.whose@.insert(h as nat, t as nat); }` | ✗ precondition `proof { Self::w1_lemma(pre, *self, h); }` · ✘ `tmp%.whose == pre.whose.insert(h, pre.cnt)` |
| off W1 `proof { Self::w1_lemma(pre, *self, h); }` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).ok()` |

`append_token`'s block-boundary case is W1 on a 2-D table: the new entry is `(s, len / 16)`
instead of ticket `cnt`, the value recorded in `owner` is that pair, and your invariant has more
conjuncts (the cover conjunct needs M192's choose, after asserting that `x` was free before). Its
other case is R4 + R5 with R3: `blocks` does not change, so the bridge is an equality,
`post.live(q, i) == pre.live(q, i)`.

## Part 4 · `free_seq`

Statement: sequence `s` finishes: `lens[s]` becomes 0, its blocks go back to free, and the other
sequences keep their lengths and their live entries.

### A loop over a `&mut self` step

**R6 · the struct invariant as a loop invariant** changes the **goal list**: the call's
`requires` (`old(self).tagged()`) is a goal at every pass, and inside the loop only the invariant
describes `*self`. The step's `ensures` give the invariant back, so the loop needs nothing else
for it. Placeholders: the cloakroom, `r6_drop_all` = every ticket comes back, one per pass.

| Experiment | Verifier |
|---|---|
| off R6 `self.tagged(),` | ✗ postcondition `final(self).tagged(),` · ✗ precondition `self.r5_drop_last();` · ✘ `spec_vec_len((mut_ref_current(tmp%)).hook) == 8` |

### Worked combination

**W2 · R3 + R6:** three bus routes with `n[r]` riders each. `w2_step` sends off the last bus of
route `r`: `n[r]` drops to `10 * (buses(n[r]) - 1)`, the riders of the full buses before it (R3:
`(k - 1) * 10` cannot overflow, and the new value is smaller, which `decreases n[r as int]`
needs). The loop repeats it while `n[r] > 0`. A *frame invariant* says the other routes are as
they were at the start, written with `old(n)`; the step's own `ensures` ("every other route is
unchanged") carries it over each pass.

| Experiment | Verifier |
|---|---|
| off W2 `forall\|q: int\| 0 <= q < 3 && q != r ==> n[q] == old(n)[q],` | ✗ postcondition `forall\|q: int\| 0 <= q < 3 && q != r ==> final(n)[q] == old(n)[q],` · ✘ `(mut_ref_future(old(n))).view().index(q) == (mut_ref_current(old(n))).view().index(q)` |

`free_seq` is W2 with the struct: the step is the milestone `release_last`, which frees the last
block of `s` and drops `lens[s]` to `16 * (blocks(lens[s]) - 1)`, keeping your invariant; the loop
invariants are your invariant (R6) and two frame facts over `old(self)`. `release_last`'s
two-state lemma `lemma_release` is R4 again, plus one assert that `(s, k - 1)` is live, so that
forward agreement tells which owner entry is removed, and M192's release split (`x == t`) for the
cover conjunct.

## Traps

- **Your invariant is the whole design.** Every method `requires` it, so a conjunct you leave out
  is a fact no proof can use; a conjunct you add must be given back by every method. When a
  proof gets stuck, ask which conjunct would have made it go through.
- **`owner` must agree with the table both ways** (R1). Forward alone gives "no aliasing" but
  not `safe()`'s exists ("every block is free or live"); backward alone gives the exists but not
  the aliasing fact.
- **Bridge the two states** (R4). After a change, pre's foralls fire only on pre's terms. When
  the tree under `post.well_formed()` marks forward agreement `✘`, add
  `assert forall|q: int, i: int| post.live(q, i) … implies pre.live(q, i) && post.blk(q, i) ==
  pre.blk(q, i) by { }`, excluding the entry that changed.
- **Name the state before changing it**: `let ghost pre = *self;` (R5), and do the proof in a
  separate lemma: a single exec fn that does the updates and the whole invariant proof can run
  out of resources at `--rlimit 5`.
- **Hand the verifier the facts it would search for.** `lemma_grow_block` verifies without
  `assert(!pre.owner@.contains_key(b as nat));` and `assert(blocks(post.lens[s] as int) == k + 1);`,
  but at about 4x the cost (it then needs `--rlimit` 2 instead of 0.5). That close to the
  limit, a run in which another function fails can also report "Resource limit (rlimit)
  exceeded" on `lemma_grow_block`, although nothing in it is wrong (seen on a copy of the
  solution without lemma_grow's assert forall). Asserting the two facts first keeps it far
  below the limit.
- **A ghost update is not automatic.** Forget `proof { self.owner@ = …; }` and the lemma's
  `requires` on `post.owner@` fails (W1).
- **`blocks` is arithmetic by a literal** (R3): `blocks(len + 1) == blocks(len)` for
  `len % 16 != 0`, `blocks(16 * (k - 1)) == k - 1` and `16 * (blocks(len) - 1) < len` need no
  lemma.
- **The `false` case changes nothing.** Return before the first mutation; then
  `*final(self) == *old(self)` holds by itself.
- **Free the last block first.** Freeing blocks from the front leaves a state your invariant does
  not describe (a live entry whose block is free). Freeing from the back keeps the invariant
  after every pass, so the loop invariant is just the invariant plus the frame.
- **Frame invariants use `old(self)`**, which in a loop is `*self` at the start of the function,
  not of the loop (W2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| no two live entries share a block | forward agreement: `owner[blk(s, i)] == (s, i)` for every live `(s, i)` | R1 |
| every owned block is live (an exists witness) | backward agreement: `owner[b]` names a live entry holding `b` | R1 |
| read a map after a change | `m.insert(k, v)[k2] == m[k2]` and `m.remove(k).contains_key(k2)` once `k2 != k` is known | R2 |
| round up to whole groups | `(n + 15) / 16`; give the case `n % 16 != 0` or `== 0` | R3 |
| name the struct before a change | `let ghost pre = *self;` | R5 |
| prove the invariant after a change | `proof fn lemma(pre: T, post: T, …) requires pre.inv(), <the change> ensures post.inv()` | R4 |
| make pre's foralls fire on post's terms | `assert forall\|x\| post.p(x) implies pre.p(x) && … by { }` | R4 |
| use the lemma in the exec fn | `proof { Self::lemma(pre, *self, …); }` | R5 |
| record ownership | `proof { self.owner@ = self.owner@.insert(b as nat, (s as nat, k as nat)); }` / `.remove(t as nat)` | W1 |
| loop around a `&mut self` step | `while c invariant self.inv(), <frame over old(self)> decreases … { self.step(); }` | R6, W2 |
| other entries unchanged across a loop | `forall\|q\| … q != s ==> self.f(q) == old(self).f(q)` as an invariant | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
