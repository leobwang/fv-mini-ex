# H156 · Particle pool: age and cull by swap-remove without skipping: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R3's steps are in
`blank`, the errors show in `r3_caller`), and **W1**, **W2** are `front_all` with
`w1_front_page`, and `w2_trim_and_add`. Toggle its step, save, and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `old(p)`/`final(p)` of a `&mut` parameter,
`while` loops with invariants and `decreases`, `Vec` and its view `v@`, `spec fn`, `proof fn`.
**Seen before, repeated here** so the sheet stands alone: two regions in an invariant, a witness for
an `exists`, `assert forall`. **New here:** `Vec::swap_remove`, an index map that follows a move, a
loop whose index does not advance in every pass, an invariant stated by id instead of by place, and an
exact log of what a loop removed.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H156` checks that.
To try a step of the exercise on its own, copy your `problem.rs` somewhere, edit the copy, and run
`tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `final(p).wf()` | the pool that the function leaves is not known to be well formed; the tree marks the conjunct with `✘` | a slot that was not repaired (R2), or two parallel Vecs with different lengths (R1) |
| postcondition not satisfied, at the line that returns `dead` | the invariants at `i >= p.ids.len()` do not give that clause | another invariant, or a stronger one (R6) |
| invariant not satisfied at end of loop body | the invariants and the guard, then one pass, do not give this invariant again | a wrong move of `i` (R5), a step for the push (R7, W1), or one more invariant |
| invariant not satisfied before loop | the invariant is false at `i = 0` with `dead` empty | check the ends of the regions: `<` or `<=` (R6) |
| decreases not satisfied at end of loop | some pass does not make the measure smaller and leave it `>= 0` | a measure that covers both kinds of pass (R5) |
| loop must have a decreases clause | the `while` has no `decreases`; nothing is verified yet | R5 |
| precondition not satisfied | a `requires` is not known at the call; for `v[i]` and `v.set(i, x)` it is `i < v.len()` | a test on `i` (R1), or a missing invariant |
| assertion failed on the line `assert forall … by {` | the block does not prove the body for an arbitrary `y` | the missing witness (R4), or a lemma call for that `y` (W1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts. Under a failed `<==>` the marks are only a rough guide |
| note: automatically chose triggers for this expression | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees `mut_ref_current(old(p))` is `old(p)`, `mut_ref_future(old(p))` is `final(p)`,
`spec_vec_len(v)` is `v.len()`, `v.view().index(k)` is `v[k]`, and a constant prints as a call (`MAX_ID()`).
A name `tmp%` stands for a value that was already computed, and different values can print under the
same name. In the tree of a failed `requires` it is an argument of the call (`i < tmp%.view().len()`).
In the tree of `wf()`, `let tmp%% = 0 in let tmp%% = i in let tmp%% = spec_vec_len(…) in
tmp%% <= tmp%% && tmp%% < tmp%% ==>` is the chained comparison `0 <= i < self.ids.len() ==>`: the three
`let`s are its three parts, in this order.

---

## Part 1 · `remove_at` (milestone)

Statement: remove the particle in place `i`. The last particle moves into place `i`, and every id
other than the removed one stays live with its value. The contract also says where each slot is now.

**R1 · `v.swap_remove(i)`** adds a **goal**, `i < v.len()`, and then changes the **context**: `v` is one
entry shorter, the old last entry is in place `i`, and all others are where they were. It returns the
entry that was in place `i`. When `i` was the last place, the entry is just gone, and `v` has no place
`i` any more. So a line that reads `v[i]` afterwards needs a test. Placeholders: `v: &mut Vec<u32>`,
`i: usize`.

| Experiment | Verifier |
|---|---|
| off R1 `v.swap_remove(i);` | ✗ postcondition `final(v).len() == old(v).len() - 1,` · ✗ postcondition `i < final(v).len() ==> final(v)[i as int] == old(v)[old(v).len() - 1],` |
| probe `assert(i < v.len());` | ✗ unknown |
| probe `assert(i < v.len() ==> v[i as int] == old(v)[v.len() as int]);` | ✓ known |
| probe `let next = v[i];` | ✗ precondition `let next = v[i];` |

**R2 · an index map must follow every move.** A predicate such as `ok()` ties two Vecs together: the
runner `r` of a race stands at position `rank[r]`, so `order[rank[r]] == r`. A write to `order`
changes the **goal list**: `ok()` of the new state must be proved again. It holds once `rank[]` is
repaired for every runner that moved, and only for those. In the guide two runners trade positions,
so there are two repairs. Placeholders: `h: &mut Race`, `a b: usize` two runners, `at_a` and `at_b`
their old positions.

| Experiment | Verifier |
|---|---|
| probe `assert(a != b ==> h.order[h.rank[a as int] as int] == a);` | ✗ unknown |
| probe `assert(forall\|r: int\| 0 <= r < h.rank.len() && r != a && r != b ==> h.order[#[trigger] h.rank[r] as int] == r);` | ✓ known |
| off R2 `h.rank.set(b, at_a);` | ✗ postcondition `final(h).ok(),` · ✘ `(mut_ref_future(old(h))).ok()` |
| off R2 `h.rank.set(a, at_b);` | ✗ postcondition `final(h).ok(),` · ✘ `(mut_ref_future(old(h))).ok()` |

The two probes stand before the repairs: the entry of a runner that moved is out of date, and all
others are still right. In the race every runner has a position. In the exercise `slot` also has
entries for ids that are not in the pool. `live(id)` looks at the place *and* at the id there, so
nobody has to clean up the slot of a particle that was removed.

## Part 2 · `age_at` (milestone)

Statement: the particle in place `i` loses one tick; no other value, no slot and no id changes. The body
is one write. What matters is its contract, because the loop sees nothing else.

**R3 · after a call `f(v, …)` with a `&mut` argument**, the **context** holds about `v` only what
`f`'s `ensures` say. What the body of `f` does counts for nothing, not even that it leaves the length
alone. In the guide the steps are two `ensures` clauses of `blank`, and the errors are in the caller.
Placeholders: `v` with 3 entries.

| Experiment | Verifier |
|---|---|
| off R3 `final(v).len() == old(v).len(),` | ✗ postcondition `final(v).len() == 3,` · ✗ postcondition `final(v)[0] == old(v)[0],` |
| off R3 `forall\|k: int\| 0 <= k < i ==> final(v)[k] == old(v)[k],` | ✗ postcondition `final(v)[0] == old(v)[0],` |
| probe `assert(v[1] == 0);` | ✗ unknown |

## Part 3 · `lemma_push_contains` (milestone)

Statement: the members of `s.push(x)` are the members of `s`, and `x`.

**R4 · `s.contains(y)` is an `exists` over the indices of `s`.** As a **goal** it needs an index where
`y` is: an `assert` that names the entry supplies it. As a known fact it gives such an index, with
`choose`, which changes the **context**. In the guide `x` is put in front of `s`, so the entry with
index `k` moves to `k + 1`. Placeholders: `s: Seq<u32>`, `x y: u32`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(s.insert(0, x)[0] == y);` | ✗ postcondition `s.insert(0, x).contains(y) <==> y == x \|\| s.contains(y),` |
| probe `assert(s.contains(y) ==> s.insert(0, x).contains(y));` | ✗ unknown |
| off R4 `assert(s.insert(0, x)[k + 1] == y);` | ✗ postcondition `s.insert(0, x).contains(y) <==> y == x \|\| s.contains(y),` |

The step from one `y` to all `y` is the first half of W1.

## Part 4 · `age_and_cull`

Statement: one tick for the whole pool. A particle with a ttl of at most 1 leaves the pool, and its id is
in `dead` exactly once. Every other particle stays, with a ttl that is smaller by 1.

### The loop

**R5 · `decreases e`** on a loop adds to the **goal list**: every pass makes `e` smaller (and `>= 0`).
When the passes take different branches, `e` must get smaller in each of them, so it can be a
difference of two things that change in different passes. In the guide a pass moves one of two ends.
Placeholders: `lo hi: usize`, the measure `hi - lo`.

| Experiment | Verifier |
|---|---|
| off R5 `lo = lo + 1;` | ✗ termination `while lo < hi` |
| off R5 `hi = hi - 1;` | ✗ termination `while lo < hi` |

**R6 · two regions in the invariant** change the **goal list**: what is left of `i` is done, and what
lies from `i` on is still as it was at the start. The second region looks superfluous, but the pass
that reads place `i` needs it: without it, the value there could be anything. Placeholders:
`v: &mut Vec<u32>`, each entry is halved.

| Experiment | Verifier |
|---|---|
| off R6 `forall\|k: int\| 0 <= k < i ==> v[k] == old(v)[k] / 2,` | ✗ postcondition `forall\|k: int\| 0 <= k < final(v).len() ==> final(v)[k] == old(v)[k] / 2,` |
| off R6 `forall\|k: int\| i <= k < v.len() ==> v[k] == old(v)[k],` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> v[k] == old(v)[k] / 2,` |

In the guide an entry never moves, so "place `k` now" and "place `k` at the start" are the same entry.
In the exercise particles move. There the regions are about ids: which side an id is on depends on its
slot now, and its value is compared with the value of the same id at the start.

### The log of removed ids

**R7 · `v@.no_duplicates()` survives a push only if the new entry is not in `v` yet.** That often follows
from a known `forall` about the members of `v`. But the verifier uses a `forall` only for terms that
some line mentions, and no line mentions `v@.contains(x)` for this `x`. An `assert` that does changes
the **context**. Placeholders: every member of `v` is below 50, and `x >= 50`.

| Experiment | Verifier |
|---|---|
| off R7 `assert(!v@.contains(x));` | ✗ postcondition `final(v)@.no_duplicates(),` |

### Worked combinations

**W1 · R3 + R4:** one fact about all `y`, then its use at a change of a Vec. `front_all` turns R4's
lemma about one `y` into a `forall`, with `assert forall|y| … by { … }`. Its caller sees only that
`forall` (R3). There the winner of the race is written at the front of a list. The lemma speaks about
the list before the insert, so it is called there. The two probes stand after the insert.

| Experiment | Verifier |
|---|---|
| off W1 `r4_front(s, x, y);` | ✗ assertion `assert forall\|y: u32\| #[trigger] s.insert(0, x).contains(y) <==> y == x \|\| s.contains(y) by {` |
| off W1 `front_all(news@, winner);` | ✗ postcondition `forall\|y: u32\| #[trigger] final(news)@.contains(y) <==> old(news)@.contains(y) \|\| y == winner,` |
| probe `assert(news@ == old(news)@.insert(0, winner));` | ✓ known |
| probe `assert(news@.contains(winner));` | ✓ known |

**W2 · R5 + R6:** a Vec that gets shorter while a loop goes through it. While `v` is longer than `cap`,
a pass drops the last entry and `i` stays. Otherwise the pass adds 1 to entry `i`, and `i` moves on.
`v.len() - i` gets smaller both ways.

| Experiment | Verifier |
|---|---|
| off W2 `i > 0 ==> v.len() <= cap,` | ✗ postcondition `final(v).len() <= cap,` |
| off W2 `forall\|k: int\| 0 <= k < i ==> v[k] == old(v)[k] + 1,` | ✗ postcondition `forall\|k: int\| 0 <= k < final(v).len() ==> final(v)[k] == old(v)[k] + 1,` |
| off W2 `forall\|k: int\| i <= k < v.len() ==> v[k] == old(v)[k],` | ✗ overflow `v.set(i, x + 1);` · ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> v[k] == old(v)[k] + 1,` |
| off W2 `v.pop();` | ✗ termination `while i < v.len()` |
| off W2 `i = i + 1;` | ✗ invariant maintained `forall\|k: int\| i <= k < v.len() ==> v[k] == old(v)[k],` · ✗ termination `while i < v.len()` |

W2 drops an entry that the loop has not reached, so the entry in place `i` stays the same. The exercise
removes the particle in place `i` itself, and another one comes to stand there. It also keeps an account
of what it removed: work out what `dead` and the pool together say about the particles of the start.

## Traps

- **After a removal, place `i` holds another particle.** Do not move `i` on in that pass. With the bug
  the done region fails at the end of the loop body.
- **The last place.** When `i` is the last place, `swap_remove` moves nothing and `ids[i]` is out of
  range afterwards (R1). Test `i < p.ids.len()` before the repair.
- **Read the id before the removal.** After `remove_at(p, i)`, `p.ids[i]` is another particle's id, or
  not a place at all.
- **A ttl of 0 is allowed.** Such a particle dies too, so the test is `<= 1`. With `== 1` the pool
  would compute `0 - 1`.
- **State the regions by id, not by place** (R6). The contracts of the milestones speak about ids. An
  invariant about `p.ids[k]` and `p.ttl[k]` is true, but you cannot rely on the verifier to translate
  between the two.
- **Call `age_at` instead of writing to `p.ttl` in the loop.** The direct write is right too, but
  whether it verifies depends on details such as the wording of the invariants. The contract of
  `age_at` states the effect by id, so the verifier need not work it out for all ids (R3).
- **`dead` needs two invariants with different jobs:** one that says where every particle of the start
  is now, and one that says what is known about an id in `dead`. Without "it is not live any more" the
  next push could add a duplicate.
- **Call the lemma before the push.** `lemma_push_contains(dead@, id)` speaks about `dead@.push(id)`;
  after the push `dead@` is already the longer sequence.
- **`old(p)` in an invariant is the pool at the start of the function**, not at the start of the pass.
- **Indices in spec code take `int`.** `slot[id as int]`, `ids[i as int]`; in exec code
  `slot.set(id as usize, i)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| remove entry `i` in O(1), order not kept | `v.swap_remove(i);` | R1 |
| touch place `i` after that | `if i < v.len() { … }` | R1 |
| keep an index map right after a move | `map.set(moved as usize, new_place);` | R2 |
| know something about `p` after `f(p, …)` | an `ensures` clause of `f` about `final(p)` | R3 |
| prove `s.contains(y)` | `assert(s[k] == y);` with the right `k` | R4 |
| use `s.contains(y)` | `let k = choose\|k: int\| 0 <= k < s.len() && s[k] == y;` | R4 |
| a loop that shrinks a Vec or moves on | `decreases v.len() - i,` | R5, W2 |
| rewrite in place | one invariant for what is done, one for what is untouched | R6 |
| keep `no_duplicates` over a push | `assert(!v@.contains(x));` before it | R7 |
| a fact about every `y` | `assert forall\|y: u32\| P(y) by { … }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
